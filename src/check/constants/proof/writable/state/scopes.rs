//! A callback runs on the same proof and consumes the same budget as its
//! caller. Only recoverable tactic failures reach the rollback logic here.
use super::*;
use ProofOp::*;

pub(super) struct Scope {
    pub(super) op: ProofOp,
    pub(super) mark: usize,
    retries: usize,
    pub(super) failure: Option<hints::Failure>,
}

impl Writable {
    pub(super) fn steps(&mut self) -> Checked<&mut Refinement> {
        let Backend::Steps(steps) = &mut self.backend else {
            bail!("proof callback requires a refinement step")
        };
        Ok(steps)
    }

    pub(super) fn begin_scope(&mut self, op: ProofOp) -> Checked<bool> {
        let mark = self.snapshot()?;
        let ready = matches!(op, OrElse | WithoutModifyingState) || self.steps()?.begin_focus();
        if ready && matches!(op, IntrosAndDone | SearchTree) {
            self.steps()?.introduce_all()?;
        }
        self.scopes.push(Scope {
            op,
            mark,
            retries: if op == TrySolvers {
                self.options.solvers.len().saturating_sub(1)
            } else {
                usize::from(op == OrElse)
            },
            failure: (!ready && op != AllGoals)
                .then(|| hints::Failure::plain("no remaining proof goal")),
        });
        Ok(ready)
    }

    fn goal_id(&self, value: &Value) -> Checked<usize> {
        let Handle::Goal(id) = self.handle(value)? else {
            bail!("invalid goal handle")
        };
        Ok(id)
    }

    fn callback_outcome(
        &mut self,
        op: ProofOp,
        result: &Value,
    ) -> Checked<Result<(), hints::Failure>> {
        let Value::Variant(ty, tag, payload) = result else {
            bail!("invalid proof callback result")
        };
        match (ty.0.variants[*tag].name.as_str(), &payload.0[..]) {
            ("Err", [Value::Struct(_, fields)]) => Ok(Err(
                hints::Failure::from_fields(fields).context("invalid proof callback error")?
            )),
            ("Ok", [Value::Vector(_, ids)]) if op == LiftMetaTactic => {
                let order = ids
                    .0
                    .iter()
                    .map(|g| self.goal_id(g))
                    .collect::<Checked<Vec<_>>>()?;
                Ok(self
                    .steps()?
                    .replace_goals(&order)?
                    .map_err(hints::Failure::plain))
            }
            ("Ok", [Value::Null]) if op != LiftMetaTactic => {
                if matches!(op, FocusAndDone | IntrosAndDone | TrySolvers)
                    && self.steps()?.unsolved_goals().next().is_some()
                {
                    return Ok(Err(hints::Failure::plain(if op == IntrosAndDone {
                        "unsolved proof goal in intros_and_done"
                    } else {
                        "unsolved proof goal in focus_and_done"
                    })));
                }
                Ok(Ok(()))
            }
            _ => bail!("invalid proof callback result"),
        }
    }

    pub(super) fn accept_callback(&mut self, result: &Value) -> Checked<bool> {
        let op = self.scopes.last().context("missing proof callback")?.op;
        let mut outcome = self.callback_outcome(op, result)?;
        if op == SearchTree {
            self.steps()?.clear_frontier();
            if let Some(why) = self.tree.as_ref().and_then(|t| t.exhausted) {
                outcome = Err(hints::Failure::plain(why));
            }
        }
        let scope = self.scopes.last_mut().unwrap();
        if op == TrySolvers && self.tracing && self.report.len() < 32768 {
            let index = self.solver_names.len() - scope.retries - 1;
            let result = outcome
                .as_ref()
                .map_or_else(|e| e.message.as_str(), |_| "closed");
            self.report.push_str(&format!(
                "  solver {} -> {result}\n",
                self.solver_names[index]
            ));
        }
        if let Err(mut why) = outcome {
            if scope.retries > 0 {
                scope.retries -= 1;
                let mark = scope.mark;
                if op == TrySolvers {
                    self.steps()?.end_focus();
                }
                self.restore(mark)?;
                if op == TrySolvers {
                    ensure!(self.steps()?.begin_focus(), "missing solver goal");
                }
                return Ok(true);
            }
            if op == AllGoals
                && let Backend::Steps(steps) = &mut self.backend
                && let Some(goal) = steps.describe_target()?
            {
                why.message.push_str(&format!("\n  all_goals: ⊢ {goal}"));
            }
            scope.failure = Some(why);
            return Ok(false);
        }
        let mark = scope.mark;
        self.discard_local_state(mark, true)?;
        if op == SearchTree {
            return self.advance_search();
        }
        Ok(op == AllGoals && self.steps()?.next_focus())
    }

    fn discard_local_state(&mut self, mark: usize, keep_mark: bool) -> Checked<()> {
        let (index, _, state) = self
            .states
            .get_full(&mark)
            .context("missing callback checkpoint")?;
        let cut = state.cut;
        let saved = state.state.context("missing callback refinement")?;
        self.states.truncate(index + usize::from(keep_mark));
        self.steps()?
            .discard_snapshots_from(saved + usize::from(keep_mark));
        self.forget_handles(cut);
        Ok(())
    }

    pub(in super::super) fn callback_hint(&self) -> Option<WorkerHint> {
        self.scopes.last()?.failure.as_ref()?.hint.clone()
    }

    pub(super) fn end_scope(&mut self) -> Checked<Result<(), String>> {
        let mut scope = self.scopes.pop().context("missing proof callback")?;
        if scope.op == SearchTree {
            let tree = self.tree.take().context("missing search tree")?;
            // The final callback can finish several cached siblings without
            // calling back into the interpreter for another rule.
            if scope.failure.is_none()
                && let Some(reason) = tree.exhausted
            {
                scope.failure = Some(hints::Failure::plain(reason));
            }
            let timing = self
                .options
                .config
                .iter()
                .any(|(k, v)| k == "timing" && *v == 1);
            let depth = tree.depth;
            let mut search = self.search.take().unwrap_or_default();
            tree.stats(&mut search);
            if timing || self.tracing {
                self.report.push_str(&format!(
                    "  nodes={} attempts={} cache_hits={} peak_bytes={}\n",
                    search.nodes, search.attempts, search.cache_hits, search.peak_bytes
                ));
            }
            if timing {
                let ns = tree.start.elapsed().as_nanos() as u64;
                self.report.push_str(&format!("  search_ns={ns}\n"));
                search.search_ns = Some(ns);
            }
            if let Some(why) = &mut scope.failure {
                tree.failure(&mut search, &why.message);
                self.steps()?.search_goals(depth, &mut search)?;
                why.message.push_str(&search.to_string());
                if self.tracing {
                    self.report
                        .push_str(&format!("  failed: {}\n", why.message));
                }
            }
            self.search = Some(search);
            for _ in 0..depth {
                self.steps()?.end_focus();
            }
        }
        if !matches!(scope.op, OrElse | WithoutModifyingState) {
            self.steps()?.end_focus();
        }
        if scope.failure.is_some() || scope.op == WithoutModifyingState {
            self.restore(scope.mark)?;
        }
        self.discard_local_state(scope.mark, false)?;
        Ok(scope.failure.map_or(Ok(()), |failure| Err(failure.message)))
    }

    pub(super) fn meta_operation(
        &mut self,
        op: ProofOp,
        args: &[&Value],
    ) -> Checked<Result<Value, String>> {
        ensure!(
            self.scopes.last().is_some_and(|s| s.op == LiftMetaTactic),
            "missing meta tactic"
        );
        if op == MkMVar {
            let id = self.goal_id(args[1])?;
            ensure!(
                self.steps()?.goal_target(id).is_some(),
                "goal outside the current split"
            );
            return Ok(Ok(self.register(Handle::Part(id))));
        }
        let term = match self.resolve(args.last().context("missing expression")?)? {
            Ok(term) => term,
            Err(why) => return Ok(Err(why)),
        };
        if matches!(op, NewGoal | MkFreshExprMVar) {
            return Ok(self.steps()?.new_goal(term)?.map(|g| {
                self.register(if op == NewGoal {
                    Handle::Goal(g)
                } else {
                    Handle::Part(g)
                })
            }));
        }
        let goal = if op == Finish {
            self.steps()?
                .goals()
                .last()
                .context("missing parent goal")?
        } else {
            self.goal_id(args[1])?
        };
        if let Err(why) = self.steps()?.checked_assign(goal, term)? {
            return Ok(Err(why));
        }
        if op == CheckedAssign {
            return Ok(Ok(Value::Null));
        }
        let mut ids = self.steps()?.unsolved_goals().collect::<Vec<_>>();
        ids.reverse();
        let values = ids
            .into_iter()
            .map(|g| self.register(Handle::Goal(g)))
            .collect();
        Ok(Ok(Value::Vector(Element::Struct(mvar()), Values(values))))
    }
}
