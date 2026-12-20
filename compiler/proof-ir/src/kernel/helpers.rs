//! Replay explicitly paired helper proofs without extending the target environment.
use super::*;

struct Binding {
    template: ExprId,
    // These are syntax nodes in the consumed candidate, never checked facts.
    instances: HashMap<Box<[LevelId]>, ExprId>,
}

impl Pending {
    /// Each pair identifies an upstream theorem and its candidate helper, in
    /// dependency order. Each helper is checked at its declared universes
    /// before its type and proof are specialized together at each call.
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
        let limit = options.budget.map_or(TERM_LIMIT, |b| b.local_terms);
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
            candidate
                .inline_helpers(name, &mut bindings, &mut used, limit)
                .map_err(|e| AxiomReport::via(target, e))?;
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
            bindings.insert(
                name,
                Binding {
                    template: id,
                    instances: HashMap::new(),
                },
            );
        }

        candidate
            .inline_helpers(
                candidate.theorem(proof)?.name,
                &mut bindings,
                &mut used,
                limit,
            )
            .map_err(|e| {
                if proof == target {
                    e
                } else {
                    AxiomReport::via(target, e)
                }
            })?;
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
        bindings: &mut HashMap<NameId, Binding>,
        used: &mut HashSet<NameId>,
        limit: usize,
    ) -> Result<()> {
        if bindings.is_empty() {
            return Ok(());
        }
        let d = &self.declarations[&name];
        let mut roots = [d.ty, d.value().unwrap()];
        let mut terms_left = limit;
        let mut levels_left = TERM_LIMIT;
        self.rewrite_helper_terms(&mut roots, |env, id| {
            let Expr::Const(n, levels) = env.expr(id) else {
                return Ok(None);
            };
            let Some(binding) = bindings.get_mut(n) else {
                return Ok(None);
            };
            used.insert(*n);
            let params = &env.declarations[n].level_params;
            ensure!(
                levels.len() == params.len(),
                "universe arity mismatch for helper {}",
                env.display_name(*n)
            );
            if levels
                .iter()
                .zip(params)
                .all(|(&u, &p)| env.level(u) == &Level::Param(p))
            {
                return Ok(Some(binding.template));
            }
            if let Some(&known) = binding.instances.get(levels) {
                return Ok(Some(known));
            }
            let mut substitution = Substitution {
                arguments: params.iter().copied().zip(levels.iter().copied()).collect(),
                resolved: HashMap::new(),
                levels_left: &mut levels_left,
            };
            let helper = *n;
            let levels = levels.clone();
            let mut instance = [binding.template];
            // Bound work before the specialized proof reaches the ordinary
            // checker. Sharing a large DAG across many calls must not amplify
            // the amount of syntax we can copy without a limit.
            env.rewrite_helper_terms(&mut instance, |env, id| {
                terms_left = terms_left
                    .checked_sub(1)
                    .context("proof term limit exceeded")?;
                substitution.leaf(env, id)
            })
            .map_err(|error| {
                let (resource, limit) = match error.root_cause().to_string().as_str() {
                    "proof term limit exceeded" => ("terms", limit),
                    "universe node limit exceeded" => ("universe_nodes", TERM_LIMIT),
                    _ => return error,
                };
                env.refusal(
                    &[name, helper],
                    0,
                    Some(Limit {
                        resource,
                        limit,
                        used: limit + 1,
                    }),
                    error,
                )
            })?;
            binding.instances.insert(levels, instance[0]);
            Ok(Some(instance[0]))
        })?;
        let d = self.declarations.get_mut(&name).unwrap();
        let Kind::Theorem { value, .. } = &mut d.kind else {
            unreachable!()
        };
        [d.ty, *value] = roots;
        Ok(())
    }

    // IDs follow their children. Copy only changed ancestors, once per
    // shared expression. Neither rewriting pass mutates the original DAG.
    fn rewrite_helper_terms(
        &mut self,
        roots: &mut [ExprId],
        mut replace: impl FnMut(&mut Pending, ExprId) -> Result<Option<ExprId>>,
    ) -> Result<()> {
        let mut ids: Vec<_> = roots
            .iter()
            .flat_map(|&root| self.walk(root).map(|(id, _)| id))
            .collect();
        ids.sort_unstable_by_key(|id| id.0);
        ids.dedup();
        let mut changed = HashMap::new();
        for id in ids {
            if let Some(replacement) = replace(self, id)? {
                changed.insert(id, replacement);
            } else if self
                .expr(id)
                .children()
                .any(|child| changed.contains_key(&child))
            {
                let mut copy = self.expr(id).clone();
                copy.remap_children(|child| {
                    if let Some(&new) = changed.get(child) {
                        *child = new;
                    }
                });
                changed.insert(id, ExprId(self.exprs.len()));
                self.exprs.push(copy);
            }
        }
        for root in roots {
            if let Some(&new) = changed.get(root) {
                *root = new;
            }
        }
        Ok(())
    }
}

struct Substitution<'a> {
    arguments: HashMap<NameId, LevelId>,
    resolved: HashMap<LevelId, LevelId>,
    levels_left: &'a mut usize,
}

impl Substitution<'_> {
    fn leaf(&mut self, env: &mut Pending, id: ExprId) -> Result<Option<ExprId>> {
        let expr = match &env.exprs[id.0] {
            Expr::Sort(u) => Expr::Sort(self.level(&mut env.levels, *u)?),
            Expr::Const(n, levels) if !levels.is_empty() => {
                let (name, mut levels) = (*n, levels.clone());
                for u in &mut levels {
                    *u = self.level(&mut env.levels, *u)?;
                }
                Expr::Const(name, levels)
            }
            _ => return Ok(None),
        };
        if &expr == env.expr(id) {
            return Ok(None);
        }
        let new = ExprId(env.exprs.len());
        env.exprs.push(expr);
        Ok(Some(new))
    }

    // Substitution is simultaneous. A caller's level may contain a name
    // also bound by the helper, for example when exchanging u and v.
    fn level(&mut self, levels: &mut Vec<Level>, root: LevelId) -> Result<LevelId> {
        if let Some(&known) = self.resolved.get(&root) {
            return Ok(known);
        }
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if self.resolved.contains_key(&id) {
                continue;
            }
            let level = match levels[id.0] {
                Level::Zero => Level::Zero,
                Level::Param(p) => {
                    let &arg = self
                        .arguments
                        .get(&p)
                        .context("undeclared helper universe")?;
                    self.record(id, arg)?;
                    continue;
                }
                Level::Succ(u) => {
                    let Some(&new) = self.resolved.get(&u) else {
                        stack.extend([id, u]);
                        continue;
                    };
                    Level::Succ(new)
                }
                Level::Max(u, v) | Level::IMax(u, v) => {
                    let (Some(&a), Some(&b)) = (self.resolved.get(&u), self.resolved.get(&v))
                    else {
                        stack.extend([id, u, v]);
                        continue;
                    };
                    if matches!(levels[id.0], Level::Max(..)) {
                        Level::Max(a, b)
                    } else {
                        Level::IMax(a, b)
                    }
                }
            };
            let new = if level == levels[id.0] {
                id
            } else {
                levels.push(level);
                LevelId(levels.len() - 1)
            };
            self.record(id, new)?;
        }
        Ok(self.resolved[&root])
    }

    fn record(&mut self, id: LevelId, new: LevelId) -> Result<()> {
        *self.levels_left = self
            .levels_left
            .checked_sub(1)
            .context("universe node limit exceeded")?;
        self.resolved.insert(id, new);
        Ok(())
    }
}
