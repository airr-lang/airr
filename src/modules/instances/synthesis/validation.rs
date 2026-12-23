//! Check the method and law assignments at their declaration site. A
//! successful search still supplies the theorem to the kernel at every use.
use super::super::{Algebra, Item, Project, law_type, operation_signature, part};
use super::{Carrier, comparison, goal::same, hashing, key_methods};
use crate::parser::{Function, ProofImpl};
use airr_proof_ir::{ClaimEvidence, ParameterSort, ProofPath, ProofSource};
use anyhow::{Context, Result, bail, ensure};

impl Project<'_> {
    pub(super) fn law_proof(
        &self,
        owner: usize,
        rule: &ProofImpl<'_>,
        path: &str,
    ) -> Result<(usize, usize)> {
        let item = self
            .resolve_item(owner, path, rule.pos, None)
            .map_err(|e| anyhow::anyhow!("{}", e.at(&self.modules[owner].source)))?;
        let Some(Item::Proof(m, i)) = item else {
            bail!("expected a proof declaration, got {path}");
        };
        Ok((m, i))
    }

    fn check_laws(
        &self,
        owner: usize,
        rule: &ProofImpl<'_>,
        shape: &Algebra<'_, '_>,
    ) -> Result<()> {
        if rule.laws.is_empty() {
            ensure!(
                shape.blocks.is_empty(),
                "a comparison operation cannot supply instance laws"
            );
            return Ok(());
        }
        // A derived comparison supplies its own laws. Search supplies
        // the inherited evidence for the very same comparison.
        let block = match shape.blocks.as_slice() {
            [(_, block)] => block,
            [(parent, _), (child, block)]
                if shape.distance.get(child) == Some(&0)
                    && comparison(&self.algebra(*parent)?) == Some(rule.method) =>
            {
                block
            }
            _ => bail!(
                "expected comparison laws and at most one inherited block for {}",
                rule.class
            ),
        };
        ensure!(
            block.laws.len() == rule.laws.len(),
            "expected {} law assignments for {}, got {}",
            block.laws.len(),
            rule.class,
            rule.laws.len()
        );
        for (law, (field, path)) in block.laws.iter().zip(&rule.laws) {
            ensure!(law.name == *field, "expected law {}, got {field}", law.name);
            self.check_law(owner, rule, shape, law, path)?;
        }
        Ok(())
    }

    fn check_law(
        &self,
        owner: usize,
        rule: &ProofImpl<'_>,
        shape: &Algebra<'_, '_>,
        law: &Function<'_>,
        path: &str,
    ) -> Result<()> {
        let field = law.name;
        let (m, i) = self.law_proof(owner, rule, path)?;
        let decl = &self.modules[m].file.proofs[i];
        let ProofSource::Claim(claim) = &decl.proof else {
            bail!("expected a checked proof of {field}");
        };
        ensure!(
            !matches!(claim.evidence, ClaimEvidence::Axiom)
                && claim.param_sort == ParameterSort::Fixed
                && claim.implicit.is_empty(),
            "expected a checked proof with explicit arguments for {field}"
        );

        // Parameters may be renamed and traits may be imported through
        // aliases. Check each constraint by declaration identity and position.
        let n = rule.parameters.len();
        let count = n + usize::from(rule.companion.is_some());
        ensure!(
            claim.generics.len() == n && claim.binders.len() >= count,
            "expected {n} type parameters and prerequisites in {path}"
        );
        let (constraints, args) = claim.binders.split_at(count);
        let bounds = rule
            .parameters
            .iter()
            .map(|(_, b)| b)
            .zip(&claim.generics)
            .chain(
                rule.companion
                    .iter()
                    .map(|c| (&c.bound, &claim.generics[0])),
            );
        for ((bound, ty), (_, constraint)) in bounds.zip(constraints) {
            let [class, t] = constraint.as_slice() else {
                bail!("expected a {bound} prerequisite in {path}")
            };
            let name = class
                .instance_trait()
                .context("expected an instance parameter")?;
            ensure!(
                t.text == *ty
                    && self.proof_trait(m, name, decl.positions[class.token])?
                        == self.proof_trait(owner, bound, rule.pos)?,
                "wrong prerequisite in {path}, expected {bound}"
            );
        }
        let (carrier, method) = if matches!(&rule.parameters[..], [(param, _)] if rule.carrier == *param)
        {
            let (_, method) = rule
                .operation
                .split_once("::")
                .context("expected a prerequisite projection")?;
            let ty = claim.generics[0];
            (
                Carrier::simple(ty, true),
                vec![part(&format!("{}::{method}", constraints[0].0), 2, 0)],
            )
        } else {
            let children = claim
                .generics
                .iter()
                .map(|ty| Carrier::simple(ty, true))
                .collect();
            let mut method = vec![part(&rule.operation, 2 + n, 0)];
            for (ty, input) in claim.generics.iter().zip(&rule.inputs) {
                method.push(part(&format!("{ty}::{input}"), 0, 0));
            }
            (Carrier::applied(rule.carrier, children), method)
        };

        // Compare the entire telescope, including each premise in order.
        let mut domain = vec![];
        carrier.emit(0, &mut domain);
        let mut methods = std::collections::HashMap::new();
        for m in &shape.methods {
            methods.insert(m.name, operation_signature(m)?);
        }
        let template = law_type(law, &methods, &shape.forwards, "#self", &domain, None, 0)?;
        let mut actual = vec![];
        ensure!(
            args.len() == law.parameters.len() + law.contract.requires.len(),
            "wrong number of arguments or premises for {field} in {path}"
        );
        for (i, (arg, ty)) in args.iter().enumerate() {
            if i < law.parameters.len() {
                actual.push(ProofPath::forall(0));
                actual.push(part(arg, 0, 0));
            } else {
                actual.push(part(ProofPath::IMPLIES, 2, 0));
            }
            actual.extend_from_slice(ty);
        }
        actual.extend_from_slice(&claim.conclusion);
        let op = format!("#self::{}", rule.method);
        let second = rule
            .companion
            .as_ref()
            .and_then(|c| c.assignment.as_ref())
            .map(|(method, _)| {
                (
                    format!("#self::{method}"),
                    part(&format!("{}::{method}", constraints[1].0), 1, 0),
                )
            });
        let prefix = format!("#self::{field}::");
        let mut expected = vec![];
        for mut p in template {
            if p.text == op {
                expected.extend_from_slice(&method);
            } else if let Some((name, input)) = &second
                && p.text == *name
            {
                expected.push(input.clone());
            } else {
                if let Some(var) = p.text.strip_prefix(&prefix)
                    && let Some(i) = law.parameters.iter().position(|v| v.name == var)
                {
                    p.text = args[i].0.into();
                }
                expected.push(p);
            }
        }
        ensure!(
            same(&actual, &expected),
            "{path} does not prove {field} for {} on {}",
            rule.operation,
            carrier.name()
        );
        Ok(())
    }

    pub(in crate::modules) fn validate_proof_impl(
        &self,
        owner: usize,
        rule: &ProofImpl<'_>,
    ) -> Result<()> {
        let class = self.proof_trait(owner, &rule.class, rule.pos)?;
        let shape = self.algebra(class)?;
        for (param, _) in &rule.parameters {
            ensure!(
                !matches!(
                    *param,
                    "Nat" | "Bool" | "UInt64" | "Option" | "List" | "Prod"
                ),
                "expected a type parameter"
            );
        }
        if let Some(second) = &rule.companion {
            let [(param, first)] = &rule.parameters[..] else {
                bail!("expected a shared type parameter")
            };
            let left = self.proof_trait(owner, first, rule.pos)?;
            let right = self.proof_trait(owner, &second.bound, rule.pos)?;
            let test = self.algebra(left)?;
            let other = self.algebra(right)?;
            let Some((method, operation)) = &second.assignment else {
                // Both parents must contribute precisely their own block of
                // laws for the same inherited operation, in telescope order.
                ensure!(
                    comparison(&shape) == Some(rule.method)
                        && matches!(&shape.blocks[..], [(a, _), (b, _)] if (*a, *b) == (left, right))
                        && shape.distance.get(&left) == Some(&1)
                        && shape.distance.get(&right) == Some(&1)
                        && [&test, &other].iter().all(|p| p.blocks.len() == 1
                            && comparison(p) == Some(rule.method)
                            && std::ptr::eq(p.methods[0], shape.methods[0]))
                        && rule.carrier == *param
                        && rule.inputs.is_empty()
                        && rule.laws.is_empty()
                        && rule.operation == format!("{param}::{}", rule.method),
                    "expected two parent traits sharing the same comparison in declaration order"
                );
                return Ok(());
            };
            ensure!(
                key_methods(&shape) == Some((rule.method, *method))
                    && matches!(&shape.blocks[..], [(id, _)] if *id == class)
                    && !rule.laws.is_empty(),
                "expected a comparison, a hash and a compatibility law"
            );
            ensure!(
                comparison(&test).is_some()
                    && hashing(&other)
                    && std::ptr::eq(shape.methods[0], test.methods[0])
                    && std::ptr::eq(shape.methods[1], other.methods[0]),
                "prerequisites must supply the inherited comparison and hash"
            );
            ensure!(
                rule.carrier == *param
                    && rule.inputs.is_empty()
                    && rule.operation == format!("{param}::{}", rule.method)
                    && *operation == format!("{param}::{method}"),
                "expected comparison and hash projections from {param}"
            );
            return self.check_laws(owner, rule, &shape);
        }
        let hash = hashing(&shape);
        if hash {
            let valid = match (rule.carrier, rule.parameters.len()) {
                ("Nat", 0) => rule.operation == "UInt64::ofNat",
                ("Bool" | "UInt64", 0) | ("List" | "Option", 1) | ("Prod", 2) => {
                    rule.operation == format!("{}::hash", rule.carrier)
                }
                _ => false,
            };
            ensure!(
                valid
                    && shape.methods[0].name == rule.method
                    && rule.inputs.len() == rule.parameters.len(),
                "expected a checked hash operation for {}",
                rule.carrier
            );
            for ((param, prerequisite), input) in rule.parameters.iter().zip(&rule.inputs) {
                let id = self.proof_trait(owner, prerequisite, rule.pos)?;
                let element = self.algebra(id)?;
                ensure!(
                    hashing(&element) && element.methods[0].name == *input,
                    "expected a hash method in the prerequisite for {param}::{input}"
                );
            }
        } else {
            ensure!(
                comparison(&shape) == Some(rule.method),
                "expected one static {}(Self, Self) -> bool in {}",
                rule.method,
                rule.class
            );
            for (i, (param, prerequisite)) in rule.parameters.iter().enumerate() {
                let id = self.proof_trait(owner, prerequisite, rule.pos)?;
                let method = comparison(&self.algebra(id)?)
                    .context("expected a comparison method in the prerequisite")?;
                if *param == rule.carrier {
                    ensure!(
                        rule.operation == format!("{param}::{method}") && rule.inputs.is_empty(),
                        "expected projection {param}::{method}"
                    );
                    return self.check_laws(owner, rule, &shape);
                }
                ensure!(
                    matches!(
                        (rule.carrier, rule.parameters.len()),
                        ("Option" | "List", 1) | ("Prod", 2)
                    ) && rule.operation == format!("{}::beq", rule.carrier)
                        && rule.inputs.get(i) == Some(&method),
                    "expected a checked container comparison using {param}::{method}"
                );
            }
            if rule.parameters.is_empty() {
                ensure!(
                    matches!(rule.carrier, "Nat" | "Bool" | "UInt64")
                        && rule.operation == format!("{}::beq", rule.carrier),
                    "expected a checked scalar comparison for {}",
                    rule.carrier
                );
            }
        }
        self.check_laws(owner, rule, &shape)?;
        let item = self
            .resolve_item(owner, rule.carrier, rule.pos, None)
            .map_err(|e| anyhow::anyhow!("{}", e.message))?;
        let standard = match item {
            None => true,
            Some(Item::Module(_)) => matches!(rule.carrier, "List" | "Option" | "Prod"),
            Some(Item::Enum(m, i)) => self.is_std_enum(m, i, rule.carrier),
            _ => false,
        };
        ensure!(
            standard,
            "{} requires the standard {} family",
            if hash { "hash" } else { "comparison" },
            rule.carrier
        );
        Ok(())
    }
}
