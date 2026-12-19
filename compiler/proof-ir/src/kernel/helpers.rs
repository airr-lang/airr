//! Replay explicitly paired helper proofs without extending the target environment.
use super::*;

impl Pending {
    /// Each pair identifies an upstream theorem and its candidate helper, in
    /// dependency order. A polymorphic helper must receive its own universe
    /// parameters unchanged. Substituting other levels requires specialization.
    /// The candidate is consumed so no rewritten input or cached verdict escapes.
    pub fn verify_as_with_helpers(
        &self,
        target: &str,
        candidate: Pending,
        proof: &str,
        helpers: &[(&str, &str)],
        options: impl Into<ProofOptions>,
    ) -> Result<Checked<'_>> {
        let support = helpers
            .iter()
            .map(|&(goal, name)| (Some(goal), name))
            .collect::<Vec<_>>();
        self.verify_as_with_support(target, candidate, proof, &support, options)
    }

    /// Replay a proof with an ordered list of auxiliary theorems. A local
    /// lemma with no independent target is checked as a let expression
    /// inside its caller. It cannot introduce a new global declaration.
    pub fn verify_as_with_support(
        &self,
        target: &str,
        mut candidate: Pending,
        proof: &str,
        helpers: &[(Option<&str>, &str)],
        options: impl Into<ProofOptions>,
    ) -> Result<Checked<'_>> {
        let options = options.into();
        if helpers.is_empty() {
            return self.verify_as_with_policy(target, &candidate, proof, options);
        }

        // Check the original graph first, including its depth and dependency
        // cycles. Inlining must never repair a malformed candidate.
        self.theorem(target)?;
        candidate.check_proposal(target, proof, &options)?;
        candidate.dependency_index = None;
        let mut bindings = HashMap::new();
        let mut used = HashSet::new();
        for &(goal, helper) in helpers {
            ensure!(
                goal != Some(target) && helper != proof,
                "helper cannot replace the root"
            );
            ensure!(
                self.find(helper).is_none(),
                "helper shadows target declaration {helper}"
            );
            let d = candidate.theorem(helper)?;
            if let Some(goal) = goal {
                ensure!(
                    d.level_params.len() == self.theorem(goal)?.level_params.len(),
                    "universe arity mismatch for polymorphic helper {helper} against {goal}"
                );
            }
            let name = d.name;
            ensure!(!bindings.contains_key(&name), "duplicate helper {helper}");
            candidate.inline_helpers(name, &bindings, &mut used)?;
            if let Some(goal) = goal {
                self.verify_as_with_policy(goal, &candidate, helper, options.clone())
                    .map_err(|e| AxiomReport::via(target, e))
                    .with_context(|| format!("checking {helper} against {goal}"))?;
            }

            // Retain the type as well as the body. Even a dependency found
            // only in the helper's type must be checked with the root excluded.
            let d = &candidate.declarations[&name];
            let ty = d.ty;
            let value = d.value().unwrap();
            let body = ExprId(candidate.exprs.len());
            candidate.exprs.push(Expr::BVar(0));
            let id = ExprId(candidate.exprs.len());
            candidate.exprs.push(Expr::Let {
                name,
                ty,
                value,
                body,
            });
            bindings.insert(name, id);
        }

        candidate.inline_helpers(candidate.theorem(proof)?.name, &bindings, &mut used)?;
        let checked = self.verify_as_with_policy(target, &candidate, proof, options)?;
        for &(_, helper) in helpers {
            ensure!(
                used.contains(&candidate.theorem(helper)?.name),
                "unused helper {helper}"
            );
        }
        Ok(checked)
    }

    fn inline_helpers(
        &mut self,
        name: NameId,
        bindings: &HashMap<NameId, ExprId>,
        used: &mut HashSet<NameId>,
    ) -> Result<()> {
        if bindings.is_empty() {
            return Ok(());
        }
        // IDs follow their children. Copy only changed ancestors, once per
        // shared expression. Leave other declarations and the original DAG intact.
        let mut ids: Vec<_> = self.declarations[&name]
            .roots()
            .flat_map(|root| self.walk(root).map(|(id, _)| id))
            .collect();
        ids.sort_unstable_by_key(|id| id.0);
        ids.dedup();
        let mut changed = HashMap::new();
        for id in ids {
            let expr = self.expr(id);
            if let Expr::Const(n, levels) = expr
                && let Some(&replacement) = bindings.get(n)
            {
                // The inlined type and value are closed over exactly these
                // named parameters in this candidate arena. Check each use,
                // including calls in a helper's type, before sharing either.
                let params = &self.declarations[n].level_params;
                ensure!(
                    levels.len() == params.len()
                        && levels
                            .iter()
                            .zip(params)
                            .all(|(&u, &p)| self.level(u) == &Level::Param(p)),
                    "expected unchanged universe arguments for helper {}",
                    self.display_name(*n)
                );
                used.insert(*n);
                changed.insert(id, replacement);
            } else if expr.children().any(|child| changed.contains_key(&child)) {
                let mut copy = expr.clone();
                copy.remap_children(|child| {
                    if let Some(&new) = changed.get(child) {
                        *child = new;
                    }
                });
                changed.insert(id, ExprId(self.exprs.len()));
                self.exprs.push(copy);
            }
        }
        let d = self.declarations.get_mut(&name).unwrap();
        let Kind::Theorem { value, .. } = &mut d.kind else {
            unreachable!()
        };
        for root in [&mut d.ty, value] {
            if let Some(&new) = changed.get(root) {
                *root = new;
            }
        }
        Ok(())
    }
}
