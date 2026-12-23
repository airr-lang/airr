//! An impl can forward its laws to existing theorems. Inherit the static
//! operation from the parent instance, then use the same signature checks
//! and evidence construction as an explicit proof impl.
use super::{Project, TraitId, comparison, parameter_types};
use crate::diagnostic::Diagnostic;
use crate::parser::{ExactArg, Expr, Function, ProofImpl, TraitImpl, TraitRef, TypeName};
use anyhow::{Context, Result, bail, ensure};

fn plain(bound: &TraitRef) -> bool {
    bound.arguments.is_empty() && bound.equalities.is_empty() && !bound.call_signature
}

fn forwarded_law<'a>(law: &Function<'a>, expected: &Function<'_>) -> Result<(&'a str, String)> {
    let exact = law
        .contract
        .exact
        .as_ref()
        .context("expected exact(...) for each law")?;
    ensure!(
        law.name == expected.name
            && law.returns.is_none()
            && parameter_types(law, false)? == parameter_types(expected, false)?,
        "invalid proof signature for {}",
        expected.name
    );
    // The existing theorem stands for the entire law. Dropping, reordering
    // or evaluating arguments here would require a separate proof term.
    ensure!(
        expected.contract.requires.is_empty()
            && exact.arguments.len() == law.parameters.len()
            && exact.arguments.iter().zip(&law.parameters).all(|(arg, p)| {
                matches!(arg, ExactArg::Value(v)
                    if matches!(v.as_slice(), [(Expr::Name(n), _)] if n == p.name))
            }),
        "exact must forward each parameter of {} in order without premises",
        law.name
    );
    Ok((law.name, exact.name.clone()))
}

impl<'a> Project<'a> {
    pub(in crate::modules) fn collect_theorem_impls(&mut self) -> Result<(), Diagnostic> {
        for owner in 0..self.modules.len() {
            let module = &self.modules[owner];
            let mut rules = Vec::new();
            for decl in &module.file.theorem_impls {
                rules.push(self.theorem_impl(owner, decl).map_err(|e| {
                    Diagnostic::new("ProofError", decl.pos, format!("invalid law impl: {e:#}"))
                        .in_file(&module.source)
                })?);
            }
            self.modules[owner].theorem_impls = rules;
        }
        Ok(())
    }

    fn theorem_impl(&self, owner: usize, decl: &TraitImpl<'a>) -> Result<ProofImpl<'a>> {
        ensure!(
            decl.methods.is_empty() && decl.associated.is_empty() && plain(&decl.trait_name),
            "exact in an impl requires only laws for an inherited static comparison"
        );
        let id = self.proof_trait(owner, &decl.trait_name.name, decl.pos)?;
        let tr = self.trait_decl(id);
        let [path] = tr.parents.as_slice() else {
            bail!("expected a single parent providing the static comparison");
        };
        let parent = self.proof_trait(id.owner, path, tr.pos)?;
        let shape = self.algebra(parent)?;
        ensure!(
            tr.methods.is_empty()
                && shape.blocks.is_empty()
                && super::super::static_operations(self.trait_decl(parent))
                && comparison(&shape).is_some(),
            "expected a parent providing only a static comparison"
        );
        ensure!(
            decl.laws.len() == tr.laws.len(),
            "expected all laws of {}",
            tr.name
        );
        let laws = decl
            .laws
            .iter()
            .zip(&tr.laws)
            .map(|(law, expected)| forwarded_law(law, expected))
            .collect::<Result<_>>()?;
        let (head, args): (&str, &[_]) = match &decl.receiver {
            TypeName::Named(name) => (name, &[]),
            TypeName::Applied {
                constructor,
                arguments,
            } => (constructor, arguments),
            TypeName::Tuple(args) => ("Prod", args),
            _ => bail!("expected a logical comparison type"),
        };
        ensure!(
            decl.generics.len() == args.len()
                && decl.generics.len() == decl.bounds.len()
                && decl.generics.iter().zip(args).zip(&decl.bounds).all(
                    |((&t, arg), &(p, ref bound))| p == t
                        && plain(bound)
                        && matches!(arg, TypeName::Named(n) if n == t)
                ),
            "expected one bound per element type in declaration order"
        );
        let base = self.inherited_comparison(owner, parent, head, decl)?;
        Ok(ProofImpl {
            pos: decl.pos,
            class: decl.trait_name.name.clone(),
            parameters: decl
                .bounds
                .iter()
                .map(|(name, bound)| (*name, bound.name.clone()))
                .collect(),
            carrier: base.carrier,
            method: base.method,
            operation: base.operation.clone(),
            inputs: base.inputs.clone(),
            companion: None,
            laws,
        })
    }

    fn inherited_comparison(
        &self,
        owner: usize,
        parent: TraitId,
        head: &str,
        decl: &TraitImpl<'_>,
    ) -> Result<&ProofImpl<'a>> {
        // Respect local instances before looking in the parent's module.
        // Compare prerequisites by declaration identity, including aliases.
        let scopes = std::iter::once(owner).chain((owner != parent.owner).then_some(parent.owner));
        for scope in scopes {
            let mut selected = None;
            'candidate: for rule in &self.modules[scope].file.proof_impls {
                if rule.carrier != head
                    || rule.parameters.len() != decl.generics.len()
                    || rule.companion.is_some()
                    || self.proof_trait(scope, &rule.class, rule.pos)? != parent
                {
                    continue;
                }
                for ((_, bound), (_, required)) in decl.bounds.iter().zip(&rule.parameters) {
                    let given = self.proof_trait(owner, &bound.name, decl.pos)?;
                    let need = self.proof_trait(scope, required, rule.pos)?;
                    if !self.algebra(given)?.distance.contains_key(&need) {
                        continue 'candidate;
                    }
                }
                ensure!(
                    selected.is_none(),
                    "ambiguous inherited comparison for {head}"
                );
                selected = Some(rule);
            }
            if let Some(rule) = selected {
                return Ok(rule);
            }
        }
        bail!(
            "missing inherited {} comparison for {head}",
            self.trait_decl(parent).name
        )
    }
}
