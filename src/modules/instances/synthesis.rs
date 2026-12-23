//! Each branch builds its own operations, proof and dependencies.
//! A failed candidate cannot change the caller's proof.
mod carrier;
mod goal;
mod theorems;
mod validation;
use super::{
    Algebra, Domain, Instances, Project, TraitId, operation_signature, parameter_types, part,
};
use airr_proof_ir::ProofPath;
use anyhow::{Context, Result, bail, ensure};

use crate::parser::ProofImpl;
pub(super) use carrier::Carrier;

pub(super) fn comparison<'p>(shape: &Algebra<'_, 'p>) -> Option<&'p str> {
    let [method] = &shape.methods[..] else {
        return None;
    };
    let signature = operation_signature(method).ok()?;
    (signature.inputs == [Domain::Carrier; 2] && signature.output == Domain::Bool)
        .then_some(method.name)
}

fn hash_method(method: &crate::parser::Function<'_>) -> bool {
    operation_signature(method)
        .is_ok_and(|s| s.inputs == [Domain::Carrier] && s.output == Domain::UInt64)
}

pub(super) fn hashing(shape: &Algebra<'_, '_>) -> bool {
    matches!(&shape.methods[..], [method] if hash_method(method)) && shape.blocks.is_empty()
}

// Keep the comparison and hash in the same order as the instance telescope.
// Type checking the law ties each projection to its exact prerequisite.
pub(super) fn key_methods<'a>(shape: &Algebra<'_, 'a>) -> Option<(&'a str, &'a str)> {
    let [test, hash] = &shape.methods[..] else {
        return None;
    };
    let signature = operation_signature(test).ok()?;
    (signature.inputs == [Domain::Carrier; 2]
        && signature.output == Domain::Bool
        && hash_method(hash))
    .then_some((test.name, hash.name))
}

pub(super) fn supported(shape: &Algebra<'_, '_>) -> bool {
    comparison(shape).is_some() || hashing(shape) || key_methods(shape).is_some()
}

pub(in crate::modules) struct ResolvedField {
    pub term: Vec<ProofPath>,
    pub evidence: Vec<(usize, usize)>,
}

impl Instances<'_> {
    // A write stores a hash. A query also compares the stored key. Use
    // the table's key type even when the query is an empty constructor.
    pub(in crate::modules) fn table_arguments(
        &self,
        project: &Project<'_>,
        caller: usize,
        pos: crate::diagnostic::Position,
        head: &ProofPath,
        args: &[ProofPath],
        hidden: impl Fn(&str) -> bool,
    ) -> Result<Option<(usize, Vec<ProofPath>)>> {
        let query = match (head.text.as_str(), head.arity) {
            ("HashMap::get" | "HashSet::contains", 2) => true,
            ("HashMap::insert", 3)
            | ("HashMap::erase" | "HashSet::insert" | "HashSet::erase", 2) => false,
            _ => return Ok(None),
        };
        let (family, _) = head
            .text
            .split_once("::")
            .context("expected a table operation")?;
        let (table, rest) = args.split_at(ProofPath::term_len(args)?);
        let key = &rest[..ProofPath::term_len(rest)?];
        let infer = |xs: &[ProofPath]| {
            if xs.iter().any(|p| hidden(&p.text)) {
                None
            } else {
                self.operand_type(xs, 0)
            }
        };
        let carrier = infer(table)
            .filter(|t| t.head == family)
            .and_then(|t| t.children.into_iter().next())
            .or_else(|| infer(key))
            .with_context(|| format!("cannot infer the key type of {}", head.text))?;
        // A public HashMap or HashSet module can supply the operation
        // traits even if the caller did not import those names separately.
        let module = match project
            .resolve_item(caller, family, pos, None)
            .map_err(|e| anyhow::anyhow!("{}", e.at(&project.modules[caller].source)))?
        {
            Some(super::Item::Module(m)) => Some(&project.modules[m]),
            _ => None,
        };
        let mut terms = vec![];
        let classes: &[&str] = if query {
            &["BEq", "Hashable"]
        } else {
            &["Hashable"]
        };
        for &class in classes {
            let id = match module.and_then(|m| m.exports.get(class)) {
                Some(super::Item::Trait(id)) => *id,
                Some(_) => bail!("expected a proof trait in {family}::{class}"),
                None => project.proof_trait(caller, class, pos)?,
            };
            let shape = project.algebra(id)?;
            ensure!(
                if class == "BEq" {
                    comparison(&shape).is_some() && shape.blocks.is_empty()
                } else {
                    hashing(&shape)
                },
                "expected the standard {class} signature in {}",
                head.text
            );
            let selected = self.synthesize(project, caller, id, &carrier, head.token)?;
            terms.extend(selected.operation);
        }
        Ok(Some((classes.len(), terms)))
    }

    // Match each prerequisite to its declared type parameter. A map
    // constrains its key, while its value can be any type.
    pub(super) fn infer_instances<'p>(
        &self,
        project: &Project<'_>,
        caller: usize,
        (owner, index): (usize, usize),
        token: usize,
        argument: impl Fn(usize) -> Option<&'p [ProofPath]>,
    ) -> Result<Option<super::Selection>> {
        use airr_proof_ir::{ParameterSort, ProofSource};
        let decl = &project.modules[owner].file.proofs[index];
        let ProofSource::Claim(target) = &decl.proof else {
            return Ok(None);
        };
        let n = target.generics.len();
        if n == 0
            || target.param_sort != ParameterSort::Fixed
            || !target.implicit.is_empty()
            || argument(0).is_none_or(|arg| self.explicit_type(arg))
        {
            return Ok(None);
        }
        let count = target
            .binders
            .iter()
            .take_while(|(_, ty)| ty.first().and_then(ProofPath::instance_trait).is_some())
            .count();
        if count == 0 || count == target.binders.len() {
            return Ok(None);
        }
        let (constraints, inputs) = target.binders.split_at(count);
        let mut classes = Vec::with_capacity(count);
        for (_, constraint) in constraints {
            let [class, t] = &constraint[..] else {
                return Ok(None);
            };
            let Some(name) = class.instance_trait() else {
                return Ok(None);
            };
            let Some(slot) = target.generics.iter().position(|&name| name == t.text) else {
                return Ok(None);
            };
            let id = project.proof_trait(owner, name, decl.positions[class.token])?;
            let shape = project.algebra(id)?;
            if !supported(&shape) {
                return Ok(None);
            }
            classes.push((id, slot, shape.methods.len()));
        }

        let mut slots = vec![None; n];
        for (i, (_, domain)) in inputs.iter().enumerate() {
            let Some(data) = argument(i) else { break };
            if let Some(pattern) = Carrier::from_domain(domain, &target.generics)
                && pattern.generic
                && let Some(actual) = self.operand_type(data, 0)
                && !pattern.infer_parameters(actual, &target.generics, &mut slots)
            {
                return Ok(None);
            }
            if slots.iter().all(Option::is_some) {
                break;
            }
        }
        let Some(carriers) = slots.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        let mut args = vec![];
        let mut evidence = vec![];
        let mut arity = n;
        for child in &carriers {
            child.emit(token, &mut args);
        }
        for (id, slot, operations) in classes {
            let selected = self.synthesize(project, caller, id, &carriers[slot], token)?;
            arity += operations + usize::from(!selected.law.is_empty());
            args.extend(selected.operation);
            args.extend(selected.law);
            evidence.extend(selected.evidence);
        }
        Ok(Some(super::Selection {
            target: index,
            evidence,
            arity,
            args,
            after_type: false,
        }))
    }

    /// Resolve a qualified method or law, including through a trait alias.
    pub(in crate::modules) fn instance_call(
        &self,
        project: &Project<'_>,
        caller: usize,
        class: TraitId,
        head: &ProofPath,
        mut args: &[ProofPath],
        hidden: impl Fn(&str) -> bool,
    ) -> Result<Option<ResolvedField>> {
        let shape = project.algebra(class)?;
        if !supported(&shape) {
            return Ok(None);
        }
        let field = head
            .text
            .rsplit("::")
            .next()
            .context("missing comparison field")?;
        let mut projection = Vec::new();
        let method = shape.methods.iter().position(|m| m.name == field);
        let operands = if let Some(i) = method {
            if shape.methods[i].parameters.len() != head.arity {
                return Ok(None);
            }
            head.arity
        } else {
            let Some((block, tr, index)) =
                shape
                    .blocks
                    .iter()
                    .enumerate()
                    .find_map(|(block, (_, tr))| {
                        let index = tr.laws.iter().position(|m| m.name == field)?;
                        Some((block, tr, index))
                    })
            else {
                return Ok(None);
            };
            let member = &tr.laws[index];
            if member.parameters.len() + member.contract.requires.len() != head.arity
                || !parameter_types(member, false)?
                    .iter()
                    .all(|d| *d == Domain::Carrier)
            {
                return Ok(None);
            }
            super::project_field(&mut projection, index, tr.laws.len(), head.token);
            super::project_field(&mut projection, block, shape.blocks.len(), head.token);
            member.parameters.len()
        };
        let mut carrier = None;
        for _ in 0..operands {
            let (arg, rest) = args.split_at(ProofPath::term_len(args)?);
            args = rest;
            if !arg.iter().any(|p| hidden(&p.text)) {
                carrier = self.operand_type(arg, 0);
                if carrier.is_some() {
                    break;
                }
            }
        }
        let carrier =
            carrier.with_context(|| format!("cannot infer the operand type of {}", head.text))?;
        let solved = self.synthesize(project, caller, class, &carrier, head.token)?;
        Ok(Some(if let Some(i) = method {
            ResolvedField {
                term: solved.method(i)?.to_vec(),
                evidence: Vec::new(),
            }
        } else {
            // Project constructed evidence directly. In isolation And::right
            // cannot infer the signatures of two unapplied theorems.
            let mut proof = solved.law.as_slice();
            while let Some(p) = projection.last()
                && let [intro, args @ ..] = proof
                && intro.text == "And::intro"
                && intro.arity == 2
            {
                let (left, right) = args.split_at(ProofPath::term_len(args)?);
                proof = if p.text == "And::left" { left } else { right };
                projection.pop();
            }
            projection.extend_from_slice(proof);
            ResolvedField {
                term: projection,
                evidence: solved.evidence,
            }
        }))
    }

    pub(super) fn synthesize(
        &self,
        project: &Project<'_>,
        caller: usize,
        class: TraitId,
        carrier: &Carrier,
        token: usize,
    ) -> Result<Solution> {
        let mut search = Search {
            project,
            instances: self,
            caller,
            token,
            active: vec![],
            fuel: MAX_GOALS,
        };
        let solution = search.solve(class, carrier)?;
        if !solution.law.is_empty() {
            // A local comparison on the element or an intermediate container
            // can override the default operation without supplying a new law.
            // Check the whole method term before using a module's proof.
            let shape = project.algebra(class)?;
            for &parent in shape.distance.keys() {
                if parent == class || project.trait_decl(parent).methods.is_empty() {
                    continue;
                }
                let base = project.algebra(parent)?;
                if !base.blocks.is_empty() || comparison(&base).is_none() {
                    continue;
                }
                match search.solve(parent, carrier) {
                    Ok(selected) => ensure!(
                        goal::same(solution.method(0)?, &selected.operation),
                        "{}<{}> does not prove the law for the selected {} comparison",
                        project.trait_decl(class).name,
                        carrier.name(),
                        project.trait_decl(parent).name
                    ),
                    Err(e) if e.is::<Unavailable>() => (),
                    Err(e) => return Err(e),
                }
            }
        }
        Ok(solution)
    }
}

#[derive(Default)]
pub(super) struct Solution {
    pub operation: Vec<ProofPath>,
    pub law: Vec<ProofPath>,
    pub evidence: Vec<(usize, usize)>,
}

impl Solution {
    // Operations were compared by the caller. Keep one copy and preserve
    // dependency order as in explicit And::intro(first, second).
    fn combine(mut self, second: Self, token: usize) -> Self {
        self.law.insert(0, part("And::intro", 2, token));
        self.law.extend(second.law);
        self.evidence.extend(second.evidence);
        self
    }

    // Operations are stored as consecutive prefix terms, in declaration order.
    fn method(&self, index: usize) -> Result<&[ProofPath]> {
        let mut terms = self.operation.as_slice();
        for _ in 0..index {
            terms = &terms[ProofPath::term_len(terms)?..];
        }
        Ok(&terms[..ProofPath::term_len(terms)?])
    }
}

const MAX_DEPTH: usize = 32;
const MAX_GOALS: usize = 128;
const MAX_EVIDENCE_TERMS: usize = 65_536;

struct Search<'p, 'a, 'i> {
    project: &'p Project<'a>,
    instances: &'p Instances<'i>,
    caller: usize,
    token: usize,
    active: Vec<(TraitId, String)>,
    fuel: usize,
}

// Missing prerequisites and cycles reject only the current candidate.
// Ambiguity and exhausted budgets must never be treated as absence.
#[derive(Debug)]
pub(super) struct Unavailable(String);

impl std::fmt::Display for Unavailable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Unavailable {}

impl Search<'_, '_, '_> {
    fn path(&self, goal: &str) -> String {
        self.active
            .iter()
            .map(|(id, ty)| format!("{}<{ty}>", self.project.trait_decl(*id).name))
            .chain([goal.to_owned()])
            .collect::<Vec<_>>()
            .join(" -> ")
    }

    fn solve(&mut self, class: TraitId, ty: &Carrier) -> Result<Solution> {
        let tr = self.project.trait_decl(class);
        let name = ty.name();
        let goal = format!("{}<{}>", tr.name, name);
        ensure!(
            self.fuel > 0 && self.active.len() < MAX_DEPTH,
            "instance search limit exceeded: {}",
            self.path(&goal)
        );
        self.fuel -= 1;
        if self.active.iter().any(|(id, t)| *id == class && *t == name) {
            bail!(Unavailable(format!(
                "cyclic instance search: {}",
                self.path(&goal)
            )));
        }
        if let Some(local) = self.instances.select(self.project, class, tr.name, &name)? {
            let shape = self.project.algebra(class)?;
            let mut solved = Solution {
                operation: shape
                    .methods
                    .iter()
                    .map(|m| part(&format!("{}::{}", local.name, m.name), 0, self.token))
                    .collect(),
                ..Solution::default()
            };
            local.project(&mut solved.law, &shape, self.token)?;
            return Ok(solved);
        }
        let mut failure = None;
        let scopes =
            std::iter::once(self.caller).chain((self.caller != class.owner).then_some(class.owner));
        for owner in scopes {
            let mut selected = None;
            for rule in self.project.modules[owner].proof_impls() {
                if self.project.proof_trait(owner, &rule.class, rule.pos)? != class {
                    continue;
                }
                let delegate =
                    matches!(&rule.parameters[..], [(param, _)] if rule.carrier == *param);
                let children = if delegate {
                    std::slice::from_ref(ty)
                } else if ty.head == rule.carrier
                    && rule.parameters.len() == ty.children.len()
                    && !(ty.scalar() && ty.generic)
                {
                    &ty.children[..]
                } else {
                    continue;
                };
                self.active.push((class, name.clone()));
                let result = self.candidate(owner, rule, class, ty, children, delegate);
                self.active.pop();
                let candidate = match result {
                    Ok(candidate) => candidate,
                    Err(e) if e.is::<Unavailable>() => {
                        failure.get_or_insert(e);
                        continue;
                    }
                    Err(e) => return Err(e),
                };
                if let Some((line, _)) = selected {
                    bail!(
                        "ambiguous instance {goal} at lines {line} and {}",
                        rule.pos.line
                    )
                }
                selected = Some((rule.pos.line, candidate));
            }
            if let Some((_, term)) = selected {
                return Ok(term);
            }
        }
        Err(failure.unwrap_or_else(|| {
            let scope = if tr.laws.is_empty() {
                ""
            } else if ty.generic {
                "local "
            } else {
                "module "
            };
            Unavailable(format!(
                "missing {scope}instance {goal}: {}",
                self.path(&goal)
            ))
            .into()
        }))
    }

    fn candidate(
        &mut self,
        owner: usize,
        rule: &ProofImpl<'_>,
        class: TraitId,
        ty: &Carrier,
        children: &[Carrier],
        delegate: bool,
    ) -> Result<Solution> {
        let mut inputs = Vec::with_capacity(children.len());
        for ((_, bound), child) in rule.parameters.iter().zip(children) {
            let dependency = self.project.proof_trait(owner, bound, rule.pos)?;
            inputs.push(self.solve(dependency, child)?);
        }
        if let Some(second) = &rule.companion {
            let dependency = self.project.proof_trait(owner, &second.bound, rule.pos)?;
            inputs.push(self.solve(dependency, ty)?);
        }
        if let Some(second) = &rule.companion
            && second.assignment.is_none()
        {
            let [left, right] = <[Solution; 2]>::try_from(inputs)
                .map_err(|_| anyhow::anyhow!("expected two comparison parents"))?;
            ensure!(
                goal::same(&left.operation, &right.operation),
                "{}<{}> requires both parents to use the same comparison",
                self.project.trait_decl(class).name,
                ty.name()
            );
            return Ok(left.combine(right, self.token));
        }
        let mut candidate = Solution::default();
        if !delegate {
            candidate
                .operation
                .push(part(&rule.operation, inputs.len(), self.token));
        }
        if !rule.laws.is_empty() {
            // Fields form a right-associated conjunction. Each proof takes
            // the same type parameters and fully selected prerequisites.
            let arity =
                children.len() + inputs.len() + inputs.iter().filter(|s| !s.law.is_empty()).count();
            let mut args = Vec::new();
            for child in children {
                child.emit(self.token, &mut args);
            }
            for input in &inputs {
                args.extend_from_slice(&input.operation);
                args.extend_from_slice(&input.law);
            }
            // Nested rules can duplicate prerequisite proofs at each level
            // even while the number of distinct search goals stays small.
            ensure!(
                (args.len() + 2).saturating_mul(rule.laws.len()) <= MAX_EVIDENCE_TERMS,
                "instance evidence limit exceeded for {}<{}>",
                self.project.trait_decl(class).name,
                ty.name()
            );
            for (i, (_, path)) in rule.laws.iter().enumerate() {
                let proof = self.project.law_proof(owner, rule, path)?;
                if i + 1 < rule.laws.len() {
                    candidate.law.push(part("And::intro", 2, self.token));
                }
                candidate.law.push(part(
                    &self.project.claim_name(proof.0, proof.1)?,
                    arity,
                    self.token,
                ));
                candidate.evidence.push(proof);
                candidate.law.extend_from_slice(&args);
            }
        }
        for input in inputs {
            if !rule.laws.is_empty() {
                candidate.evidence.extend(input.evidence);
            }
            candidate.operation.extend(input.operation);
        }
        if !rule.laws.is_empty()
            && let [(parent, _), _] = self.project.algebra(class)?.blocks.as_slice()
        {
            let inherited = self.solve(*parent, ty)?;
            ensure!(
                goal::same(&candidate.operation, &inherited.operation),
                "{}<{}> does not prove the law for the selected {} comparison",
                self.project.trait_decl(class).name,
                ty.name(),
                self.project.trait_decl(*parent).name
            );
            return Ok(inherited.combine(candidate, self.token));
        }
        Ok(candidate)
    }
}
