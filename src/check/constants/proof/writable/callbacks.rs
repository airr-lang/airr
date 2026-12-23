//! Lower named callbacks as ordinary const calls. The small surrounding
//! branch/loop shares the caller's interpreter, budget and error handling.
use super::*;
use crate::check::Terminator;
use crate::value::Code;

impl Project<'_> {
    pub(crate) fn is_meta_tactic(
        &self,
        owner: usize,
        f: &Function<'_>,
    ) -> Result<bool, Diagnostic> {
        if !f.const_only
            || f.generics.contains(&"ProofMeta")
            || !matches!(f.parameters.first().and_then(|p| p.ty.as_ref()), Some(TypeName::Named(n)) if n == "ProofMeta")
            || self
                .resolve_item(owner, "ProofMeta", f.pos, None)?
                .is_some()
        {
            return Ok(false);
        }
        let valid_result = match &f.returns {
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) if matches!(&arguments[..],
                    [TypeName::Applied { constructor, arguments }, TypeName::Named(e)]
                    if constructor == "Vec" && e == "ProofError" &&
                        matches!(&arguments[..], [TypeName::Named(g)] if g == "MVarId")) =>
            {
                self.resolve_item(owner, constructor, f.pos, None)?
                    == Some(self.std_item(&["result", "Result"], f.pos)?)
            }
            _ => false,
        };
        if !valid_result
            || f.is_generic()
            || f.raises.is_some()
            || f.infer_raises
            || f.return_origins.is_reference()
            || f.parameters.len() < 2
            || f.parameters.iter().enumerate().any(|(i, p)| {
                p.mutable != (i == 0)
                    || p.reference
                    || p.default.is_some()
                    || i != 0
                        && !matches!(&p.ty, Some(TypeName::Named(n))
                        if n == if i == 1 { "MVarId" } else { "Expr" })
            })
        {
            return Err(Diagnostic::new(
                "TypeError",
                f.pos,
                "expected const fn name(mut meta: ProofMeta, goal: MVarId, ...) -> Result<Vec<MVarId>, ProofError> with Expr arguments",
            ));
        }
        Ok(true)
    }
}

impl Compiler<'_, '_> {
    /// Begin and CallbackResult are internal operations. Their boolean says
    /// whether to enter the next callback. EndScope returns the AirR Result.
    fn callback_branch(
        &mut self,
        module: usize,
        flag: usize,
        yes: usize,
        no: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let condition = self.push(
            module,
            Instruction::Apply(Operator::Payload(0, 0), vec![flag]),
            pos,
        )?;
        self.blocks[self.current].end = Some(Terminator::Branch { condition, yes, no });
        Ok(())
    }

    pub(super) fn proof_callbacks(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        args: &[usize],
    ) -> Result<usize, Diagnostic> {
        use ProofOp::*;
        let op = match call.name {
            "focus" => Focus,
            "focus_and_done" => FocusAndDone,
            "intros_and_done" => IntrosAndDone,
            "search_tree" => SearchTree,
            "try_solvers" => TrySolvers,
            "all_goals" => AllGoals,
            "or_else" => OrElse,
            "lift_meta_tactic" => LiftMetaTactic,
            "without_modifying_state" => WithoutModifyingState,
            _ => unreachable!(),
        };
        let pos = call.pos;
        if !matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.0.name == "ProofContext") {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("{} requires ProofContext", call.name),
            ));
        }
        let invalid = || {
            Diagnostic::new(
                "TypeError",
                pos,
                match op {
                    LiftMetaTactic => "lift_meta_tactic expects a named ProofMeta callback",
                    OrElse => "or_else expects two named ProofContext strategies",
                    _ => "expected a named ProofContext strategy",
                },
            )
        };
        let (names, extra) = args
            .split_at_checked(match op {
                OrElse => 2,
                TrySolvers => 0,
                _ => 1,
            })
            .ok_or_else(invalid)?;
        let mut callbacks = vec![];
        if op == TrySolvers {
            if !args.is_empty() {
                return Err(invalid());
            }
            if let Some(ctx) = self.const_progress.budget().and_then(|b| b.writable) {
                callbacks.clone_from(&ctx.borrow().options.solvers);
            }
            if callbacks.is_empty() {
                // The default search never needs to checkpoint the graph
                // just to discover there is no user-supplied solver.
                let why = self.push(
                    module,
                    Instruction::Literal(Value::String("no search strategies configured".into())),
                    pos,
                )?;
                return self.push_proof_op(module, receiver, Fail, Ty::Null, &[why], pos);
            }
        }
        for &id in names {
            let Ty::Closure(closure) = &self.steps[id].ty else {
                return Err(invalid());
            };
            let Code::Named(name) = &closure.0.code else {
                return Err(invalid());
            };
            let owner = self
                .project
                .modules
                .iter()
                .position(|m| m.identity == closure.0.module)
                .ok_or_else(invalid)?;
            let Some(Item::Function(m, index)) =
                self.project.resolve_item(owner, name, pos, None)?
            else {
                return Err(invalid());
            };
            callbacks.push((m, index));
        }
        let (limits, extra) = extra
            .split_at_checked(if op == SearchTree { 4 } else { 0 })
            .ok_or_else(invalid)?;
        let ready = self.push_proof_op(module, receiver, op, Ty::Bool, limits, pos)?;
        let body = self.new_block();
        let exit = self.new_block();
        let entry = if matches!(op, AllGoals | SearchTree) {
            // Partial const evaluation stops at the jump to an unfinished
            // loop. A branch straight into the body would run its first trip.
            self.const_progress.open_loop.get_or_insert(body);
            let entry = self.new_block();
            self.blocks[entry].end = Some(Terminator::Jump {
                to: body,
                args: vec![],
            });
            entry
        } else {
            body
        };
        self.callback_branch(module, ready, entry, exit, pos)?;
        self.current = body;
        for (i, &(m, index)) in callbacks.iter().enumerate() {
            let f = &self.project.modules[m].file.functions[index];
            let mut ids = if op == LiftMetaTactic {
                if !self.project.is_meta_tactic(m, f)? {
                    return Err(invalid());
                }
                let goal =
                    self.push_proof_op(module, receiver, MainGoal, Ty::Struct(mvar()), &[], pos)?;
                let goal = self.push(
                    module,
                    Instruction::Apply(Operator::Payload(0, 0), vec![goal]),
                    pos,
                )?;
                let meta = self.push(
                    module,
                    Instruction::Literal(Value::Struct(meta(), Values(vec![Value::Null]))),
                    pos,
                )?;
                vec![meta, goal]
            } else {
                if !self.project.is_context_helper(m, f)? {
                    return Err(invalid());
                }
                vec![receiver]
            };
            ids.extend_from_slice(extra);
            let mut labels = vec![Argument::default(); ids.len()];
            labels[0].access = Access::Receiver;
            let places = vec![None; ids.len()];
            let callback = Call {
                name: f.name,
                pos,
                arguments: &labels,
                places: &places,
                types: &[],
            };
            let result = self.call_function(
                module,
                FunctionId::Free(m, index),
                None,
                callback,
                ids,
                &mut crate::check::Locals::default(),
            )?;
            let more =
                self.push_proof_op(module, receiver, CallbackResult, Ty::Bool, &[result], pos)?;
            if matches!(op, AllGoals | SearchTree) {
                self.callback_branch(module, more, body, exit, pos)?;
            } else if i + 1 < callbacks.len() {
                let second = self.new_block();
                self.callback_branch(module, more, second, exit, pos)?;
                self.current = second;
            } else {
                self.blocks[self.current].end = Some(Terminator::Jump {
                    to: exit,
                    args: vec![],
                });
            }
        }
        if self.const_progress.open_loop == Some(body) {
            self.const_progress.open_loop = None;
        }
        self.current = exit;
        self.push_proof_op(module, receiver, EndScope, Ty::Null, &[], pos)
    }
}
