use super::{
    Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Terminator, Ty, Value,
};
use crate::{
    modules::Item,
    parser::{MatchArm, Statement, TypeName},
};
use std::collections::{BTreeSet, HashMap};

pub(super) struct CatchScope {
    pub call_depth: usize,
    owner_depth: usize,
    exits: Vec<CallExit>,
}

#[derive(PartialEq, Eq)]
pub(super) struct CallExit {
    block: usize,
    value: usize,
    place: Option<super::LocalReference>,
    values: HashMap<String, usize>,
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn is_std_result(&self, ty: &Ty, pos: Position) -> bool {
        self.project.result_items(ty, pos).is_some()
    }

    // Check after all back edges have been added. A loop's initial Some is
    // insufficient if a later iteration can receive None.
    pub(super) fn verify_unwraps(&self) -> Result<(), Diagnostic> {
        if self.checked_unwraps.is_empty() {
            return Ok(());
        }
        let (reachable, preds) = self.reachable_predecessors();
        for &id in &self.checked_unwraps {
            let step = &self.steps[id];
            let Instruction::Apply(Operator::Unwrap, args) = &step.instruction else {
                unreachable!()
            };
            let input = self.original_id(args[0]);
            if !reachable[step.block]
                || self.always_success(input, &preds)
                || self.guarded_success(input, step.block)
            {
                continue;
            }
            return Err(Diagnostic::new(
                "EffectError",
                step.pos,
                "no_panic cannot prove unwrap() succeeds. Use match or propagate with '?'",
            )
            .in_file(&step.source));
        }
        Ok(())
    }

    fn always_success(&self, input: usize, preds: &[Vec<&[usize]>]) -> bool {
        let mut pending = vec![input];
        let mut seen = std::collections::HashSet::new();
        while let Some(value) = pending.pop() {
            let id = self.original_id(value);
            if !seen.insert(id) {
                continue;
            }
            let step = &self.steps[id];
            if self.safe_options.contains(&id)
                || self
                    .project
                    .result_items(&step.ty, step.pos)
                    .is_some_and(|(_, err)| matches!(err, Ty::Enum(e) if e.0.variants.is_empty()))
            {
                continue;
            }
            match &step.instruction {
                Instruction::Apply(Operator::Variant(_, 0), _)
                | Instruction::Literal(Value::Variant(_, 0, _)) => {}
                Instruction::BlockArgument(slot) if !preds[step.block].is_empty() => {
                    pending.extend(preds[step.block].iter().map(|args| args[*slot]));
                }
                _ => return false,
            }
        }
        true
    }

    // If removing the success edge makes the unwrap unreachable, every
    // incoming path tested this very SSA value (including early exits).
    fn guarded_success(&self, input: usize, target: usize) -> bool {
        let mut seen = vec![false; self.blocks.len()];
        let mut pending = vec![0];
        while let Some(block) = pending.pop() {
            if block == target {
                return false;
            }
            if std::mem::replace(&mut seen[block], true) {
                continue;
            }
            match &self.blocks[block].end {
                Some(Terminator::Jump { to, .. }) => pending.push(*to),
                Some(Terminator::Branch { condition, yes, no }) => {
                    match self.success_tests.get(&self.original_id(*condition)) {
                        Some((value, success)) if *value == input => {
                            pending.push(if *success { *no } else { *yes });
                        }
                        _ => pending.extend([*yes, *no]),
                    }
                }
                _ => {}
            }
        }
        true
    }

    // Only the entry boundary turns Err into a process or test failure. A
    // Result stored by the script or passed to another function stays a value.
    pub(super) fn entry_result(
        &mut self,
        module: usize,
        value: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if self.panic_exit() || !self.is_std_result(&self.steps[value].ty, pos) {
            return Ok(value);
        }
        self.check_entry_result(module, value, pos)
    }

    // A bare Err has no success payload. Wait until after type checking so
    // that a binding such as x: i64 := Err("bad")? can still constrain it.
    pub(super) fn infer_entry_results(&mut self) -> Result<(), Diagnostic> {
        for id in 0..self.steps.len() {
            let step = &self.steps[id];
            let Instruction::Apply(Operator::CheckResult { .. }, args) = &step.instruction else {
                continue;
            };
            let value = args[0];
            let pos = step.pos;
            let (ok, error) = self
                .project
                .result_items(&self.steps[value].ty, pos)
                .unwrap();
            if matches!(ok, Ty::Infer(_)) || matches!(error, Ty::Infer(_)) {
                let fallback = |ty: &Ty| match ty {
                    Ty::Infer(_) => Ty::Null,
                    ty => ty.clone(),
                };
                let ty = self
                    .project
                    .result_type(fallback(ok), fallback(error), pos)?;
                self.require_type(Some(ty), value, pos, "entry result")?;
            }
        }
        Ok(())
    }

    fn check_entry_result(
        &mut self,
        module: usize,
        value: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let (_, error) = self
            .project
            .result_items(&self.steps[value].ty, pos)
            .unwrap();
        use crate::value::ResultDiagnostic;
        let diagnostic = if self.project.is_overflow_error(error) {
            ResultDiagnostic::Overflow
        } else if self.project.is_index_error(error) {
            ResultDiagnostic::Index
        } else {
            ResultDiagnostic::Generic
        };
        self.push(
            module,
            Instruction::Apply(Operator::CheckResult { diagnostic }, vec![value]),
            pos,
        )
    }

    fn result_layout(
        &self,
        id: usize,
        pos: Position,
    ) -> Result<crate::value::EnumType, Diagnostic> {
        if let Ty::Enum(layout) = &self.steps[id].ty
            && self.is_std_result(&self.steps[id].ty, pos)
        {
            return Ok(layout.clone());
        }
        Err(Diagnostic::new(
            "TypeError",
            pos,
            format!("? requires Result<T, E>, received {:?}", self.steps[id].ty),
        ))
    }

    pub(super) fn propagate_result(
        &mut self,
        module: usize,
        value: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let option = if let Ty::Enum(layout) = &self.steps[value].ty
            && let Some(item) = layout.0.arguments.first()
            && self.option_of(item.clone(), pos)? == *layout
        {
            true
        } else {
            self.result_layout(value, pos)?;
            false
        };
        self.require_owner(value, pos, module);
        if !option
            && self.catches.is_empty()
            && self
                .calls
                .last()
                .is_none_or(|f| f.test_entry == Some(super::TestEntry::Inferred))
        {
            self.check_entry_result(module, value, pos)?;
            return self.success_payload(module, value, names, pos);
        }
        let tag = self.push(
            module,
            Instruction::Apply(Operator::Discriminant, vec![value]),
            pos,
        )?;
        let zero = self.push(module, Instruction::Literal(Value::I64(0)), pos)?;
        let ok = self.push(
            module,
            Instruction::Apply(Operator::Eq, vec![tag, zero]),
            pos,
        )?;
        let yes = self.new_block();
        let no = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Branch {
            condition: ok,
            yes,
            no,
        });
        self.current = no;
        if option {
            if self.calls.last().is_none_or(|frame| frame.can_raise) {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "? on Option requires a function or closure returning Option",
                ));
            }
            let item = self.type_variable();
            let none = self.option_of(item, pos)?;
            let empty = self.push(
                module,
                Instruction::Apply(Operator::Variant(none, 1), vec![]),
                pos,
            )?;
            self.early_return(module, empty, None, names, pos)?;
        } else {
            let error = self.push(
                module,
                Instruction::Apply(Operator::Payload(1, 0), vec![value]),
                pos,
            )?;
            if self.steps[error].ty.owns_resources() {
                self.own_capture(error);
            }
            self.record_error(module, error, names, pos)?;
        }
        self.current = yes;
        self.success_payload(module, value, names, pos)
    }

    fn success_payload(
        &mut self,
        module: usize,
        value: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let item = self.push(
            module,
            Instruction::Apply(Operator::Payload(0, 0), vec![value]),
            pos,
        )?;
        if self.steps[item].ty.owns_resources() {
            self.own_capture(item);
        }
        self.resolve_slice_payload(module, item, value, names, pos)
    }

    fn record_error(
        &mut self,
        module: usize,
        error: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let local = self
            .catches
            .last()
            .filter(|s| s.call_depth == self.calls.len());
        let depth = local.map(|s| s.owner_depth)
            .or_else(|| self.calls.last().map(|f| f.owner_depth + 1))
            .ok_or_else(|| Diagnostic::new("TypeError", pos, "? or raise requires a try block or an enclosing function or closure returning Result<T, E>"))?;
        let exit = self.capture_exit(module, error, names, pos, depth)?;
        if let Some(scope) = self
            .catches
            .last_mut()
            .filter(|s| s.call_depth == self.calls.len())
        {
            scope.exits.push(exit);
        } else {
            self.calls
                .last_mut()
                .expect("checked function")
                .result_exits
                .push(exit);
        }
        self.blocks[self.current].end = Some(Terminator::Return);
        Ok(())
    }

    fn capture_exit(
        &mut self,
        module: usize,
        value: usize,
        names: &Locals,
        pos: Position,
        depth: usize,
    ) -> Result<CallExit, Diagnostic> {
        if self.owner_depth() > depth {
            let keep = names
                .values
                .iter()
                .filter(|(k, _)| !k.starts_with("#live:"))
                .map(|(k, v)| (k.clone(), *v))
                .collect::<Vec<_>>();
            self.leave_scopes_from(depth, module, Some(value), &keep, names, pos)?;
        }
        Ok(CallExit {
            block: self.current,
            value,
            place: None,
            values: names.values.clone(),
        })
    }

    pub(super) fn early_return(
        &mut self,
        module: usize,
        value: usize,
        place: Option<super::LocalReference>,
        names: &Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let frame = self.calls.last().ok_or_else(|| {
            Diagnostic::new(
                "TypeError",
                pos,
                "return requires an enclosing function or closure",
            )
        })?;
        let depth = frame.owner_depth + 1;
        let function = frame.function.map(|id| self.project.function(id).1);
        if function.is_some_and(|f| f.return_origins.is_static()) {
            self.check_static_return(module, value, pos)?;
        } else if let Some(function) = function
            && function.return_origins.is_reference()
        {
            let origins = function.return_origins.parameters();
            let source = place.as_ref().filter(|place| {
                place.candidates().all(|path| {
                    origins.iter().any(|&i| function.parameters[i].name == path.root)
                })
            });
            let source = source.ok_or_else(|| Diagnostic::new(
                "BorrowError", pos,
                "reference return must originate from a declared parameter or its projections",
            ))?;
            self.validate_place(module, source, names, pos)?;
        } else {
            self.require_owner(value, pos, module);
        }
        let mut exit = self.capture_exit(module, value, names, pos, depth)?;
        exit.place = place;
        self.calls.last_mut().unwrap().returns.push(exit);
        self.blocks[self.current].end = Some(Terminator::Return);
        Ok(())
    }

    fn check_static_return(&mut self, module: usize, value: usize, pos: Position) -> Result<(), Diagnostic> {
        if !self.steps[value].static_text {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "ref[static] requires a string literal or a static borrow on every return path",
            ).in_file(&self.project.modules[module].source));
        }
        self.static_borrows.push((value, module, pos));
        Ok(())
    }

    pub(super) fn join_returns(
        &mut self,
        module: usize,
        tail: Option<usize>,
        names: &mut Locals,
        writes: &[(String, super::LocalReference, usize)],
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let mut exits = std::mem::take(&mut self.calls.last_mut().unwrap().returns);
        let function = self
            .calls
            .last()
            .unwrap()
            .function
            .map(|id| self.project.function(id).1);
        if let Some(f) = function.filter(|f| f.return_origins.is_static())
            && self.blocks[self.current].end.is_none()
            && let Some(id) = tail
        {
            let at = f.body.last().and_then(|s| s.position()).unwrap_or(f.pos);
            self.check_static_return(module, id, at)?;
        }
        if exits.is_empty() {
            return Ok(tail);
        }
        let reference_fn = function.filter(|f| !f.return_origins.parameters().is_empty());
        if self.blocks[self.current].end.is_none() {
            let value = match tail {
                Some(id) => id,
                None => self.push(module, Instruction::Literal(Value::Null), pos)?,
            };
            let place =
                reference_fn.and_then(|f| self.statement_place(f.body.last()?, value, names));
            exits.push(CallExit {
                block: self.current,
                value,
                place,
                values: names.values.clone(),
            });
        }
        self.join_boxes(
            module,
            exits.iter_mut().map(|e| (e.block, &mut e.value)),
            pos,
        )?;
        let first = exits[0].value;
        let mut keys: BTreeSet<_> = writes.iter().map(|(name, _, _)| name.clone()).collect();
        if let Some(region) = self.scopes.last().filter(|s| s.depth == self.calls.len()) {
            keys.extend(region.roots.iter().cloned());
        }
        let join = self.new_block();
        keys.retain(|name| {
            names.values.contains_key(name)
                && exits.iter().all(|exit| exit.values.contains_key(name))
        });
        let mut places = Vec::new();
        for exit in exits {
            if reference_fn.is_some() {
                if exit.place.is_none() {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "missing reference return origin",
                    ));
                }
                places.push((exit.block, exit.place));
            }
            self.unify_values(
                first,
                exit.value,
                self.steps[exit.value].pos,
                "return values",
            )?;
            self.blocks[exit.block].end = Some(Terminator::Jump {
                to: join,
                args: std::iter::once(exit.value)
                    .chain(keys.iter().map(|name| exit.values[name]))
                    .collect(),
            });
        }
        self.current = join;
        let value = self.parameter_like(module, first, pos);
        self.steps[value].static_text = function.is_some_and(|f| f.return_origins.is_static());
        for name in keys {
            let id = self.parameter_like(module, names.values[&name], pos);
            names.values.insert(name, id);
        }
        if reference_fn.is_some() {
            return self
                .merge_reference(module, value, &places, names, pos)
                .map(Some);
        }
        Ok(Some(value))
    }

    pub(super) fn normal_after_exit(
        &mut self,
        module: usize,
        expected: Option<&Ty>,
        pos: Position,
    ) -> usize {
        self.current = self.new_block();
        let ty = expected.cloned().unwrap_or_else(|| self.type_variable());
        self.parameter(module, ty, pos)
    }

    pub(super) fn wrap_success(
        &mut self,
        module: usize,
        value: Option<usize>,
        success: &Option<Ty>,
        declared: Option<Ty>,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let value = match value {
            Some(id) => id,
            None => self.push(module, Instruction::Literal(Value::Null), pos)?,
        };
        let diverges = self.panic_exit();
        if !diverges {
            self.require_type(success.clone(), value, pos, "success value")?;
        }
        let error = if let Some(ty) = declared {
            ty
        } else {
            let mut types = Vec::new();
            for exit in &self.calls.last().unwrap().result_exits {
                let ty = self.resolve_inference(&self.steps[exit.value].ty, pos)?;
                if !ty.has_inference() && !types.contains(&ty) {
                    types.push(ty);
                }
            }
            match types.as_slice() {
                [] => self.project.resolve_type(module, &TypeName::Named("std::convert::Infallible".into()), pos, None)?,
                [only] => only.clone(),
                multiple => self.project.infer_error_enum(multiple, pos)?.ok_or_else(|| Diagnostic::new("TypeError", pos, "cannot infer one error type for !; declare raises E and implement From for each error"))?,
            }
        };
        if diverges {
            let ty = self.project.result_type(success.clone().unwrap_or(Ty::Null), error, pos)?;
            return Ok(self.diverging_value(module, Some(ty), pos));
        }
        self.make_result(
            module,
            vec![self.steps[value].ty.clone(), error],
            0,
            value,
            pos,
        )
    }

    pub(super) fn make_result(
        &mut self,
        module: usize,
        types: Vec<Ty>,
        tag: usize,
        payload: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let Item::Enum(owner, i) = self.project.std_item(&["result", "Result"], pos)? else {
            return Err(Diagnostic::compiler("missing std::result::Result"));
        };
        let ty = self.project.enum_type(owner, i, types, &mut vec![])?;
        self.push(
            module,
            Instruction::Apply(Operator::Variant(ty, tag), vec![payload]),
            pos,
        )
    }

    pub(super) fn raise_result(
        &mut self,
        module: usize,
        error: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        self.require_owner(error, pos, module);
        self.record_error(module, error, names, pos)?;
        Ok(error)
    }

    pub(super) fn catch_result(
        &mut self,
        module: usize,
        body: &[Statement<'a>],
        hint: Option<&TypeName>,
        arms: &[MatchArm<'a>],
        names: &mut Locals,
        pos: Position,
        take: bool,
    ) -> Result<usize, Diagnostic> {
        let mut writes = BTreeSet::new();
        self.assigned_in(body, &mut writes);
        names.storage_roots(&mut writes);
        self.include_entry_writes(names, &mut writes);
        self.prepare_owner_flags(module, names, &writes, pos)?;
        let mut locals = names.clone();
        let annotated = hint
            .map(|ty| {
                self.project
                    .bound_type(module, ty, &self.type_arguments, self.imports(), pos)
            })
            .transpose()?;
        // Try-local guards must unlock before a catch arm can acquire the same mutex.
        self.push_scope(true);
        self.catches.push(CatchScope {
            call_depth: self.calls.len(),
            owner_depth: self.owner_depth(),
            exits: vec![],
        });
        let value = self.block(module, body.iter(), &mut locals);
        let scope = self.catches.pop().expect("active try block");
        let value = match value? {
            Some(id) => id,
            None => self.push(module, Instruction::Literal(Value::Null), pos)?,
        };
        if self.blocks[self.current].end.is_some() && scope.exits.is_empty() {
            self.pop_owner_scope();
            return Ok(value);
        }
        let value = if self.blocks[self.current].end.is_some() && !scope.exits.is_empty() {
            self.normal_after_exit(module, None, pos)
        } else {
            value
        };
        let value = if let Ok(result) = self.result_layout(value, pos) {
            if let Some(expected) = &annotated {
                let Item::Enum(m, i) = self.project.std_item(&["result", "Result"], pos)? else {
                    unreachable!()
                };
                let expected = self.project.enum_type(
                    m,
                    i,
                    vec![result.0.arguments[0].clone(), expected.clone()],
                    &mut vec![],
                )?;
                self.require_type(Some(Ty::Enum(expected)), value, pos, "catch error type")?;
            }
            value
        } else {
            let error = annotated
                .or_else(|| {
                    scope
                        .exits
                        .first()
                        .map(|exit| self.steps[exit.value].ty.clone())
                })
                .ok_or_else(|| {
                    Diagnostic::new(
                        "TypeError",
                        pos,
                        "try needs a Result, ?, or raise in its body",
                    )
                })?;
            self.make_result(
                module,
                vec![self.steps[value].ty.clone(), error],
                0,
                value,
                pos,
            )?
        };
        writes.retain(|name| names.values.contains_key(name));
        let result = self
            .merge_result_exits(
                module,
                scope.exits,
                Some(value),
                &mut locals,
                writes.clone(),
                None,
                pos,
            )?
            .unwrap();
        for name in writes {
            if let Some(id) = locals.values.get(&name) {
                names.values.insert(name, *id);
            }
        }
        self.leave_statement(module, Some(result), names, pos)?;
        self.pop_owner_scope();
        self.match_value(module, result, arms, names, pos, take)
    }

    // At an inlined call boundary, merge its normal result and every early Err.
    // Mutable arguments keep the value they had on the edge that actually ran.
    pub(super) fn join_result_exits(
        &mut self,
        module: usize,
        result: Option<usize>,
        names: &mut Locals,
        writes: &[(String, super::LocalReference, usize)],
        expected: Option<&Ty>,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let exits = std::mem::take(&mut self.calls.last_mut().unwrap().result_exits);
        let mut keys: BTreeSet<String> = writes.iter().map(|(n, _, _)| n.clone()).collect();
        if let Some(region) = self.scopes.last().filter(|r| r.depth == self.calls.len()) {
            keys.extend(region.roots.iter().cloned());
        }
        self.merge_result_exits(module, exits, result, names, keys, expected, pos)
    }

    fn merge_result_exits(
        &mut self,
        module: usize,
        exits: Vec<CallExit>,
        result: Option<usize>,
        names: &mut Locals,
        mut keys: BTreeSet<String>,
        expected: Option<&Ty>,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        if exits.is_empty() {
            return Ok(result);
        }
        let result = result.expect("postfix expression has a normal result");
        let at = self.steps[exits[0].value].pos;
        self.require_type(expected.cloned(), result, at, "return type for ?")?;
        let layout = self.result_layout(result, at)?;
        keys.retain(|n| {
            names.values.contains_key(n) && exits.iter().all(|e| e.values.contains_key(n))
        });
        let normal = self.current;
        let join = self.new_block();
        let args = |out, values: &HashMap<String, usize>| {
            std::iter::once(out)
                .chain(keys.iter().map(|k| values[k]))
                .collect()
        };
        self.blocks[normal].end = Some(Terminator::Jump {
            to: join,
            args: args(result, &names.values),
        });
        for exit in exits {
            self.current = exit.block;
            self.blocks[self.current].end = None;
            let pos = self.steps[exit.value].pos;
            let target = self.resolve_inference(&layout.0.arguments[1], pos)?;
            let actual = self.steps[exit.value].ty.clone();
            let error = if target == actual || target.has_inference() || actual.has_inference() {
                self.require_type(Some(target), exit.value, pos, "propagated error")?;
                exit.value
            } else {
                let Item::TraitMethod(tr, slot) =
                    self.project.std_item(&["convert", "From", "from"], pos)?
                else {
                    return Err(Diagnostic::compiler("missing std::convert::From::from"));
                };
                let candidates =
                    self.project
                        .matching(tr, &target, &[Some(actual.clone())], pos)?;
                let [index] = candidates.as_slice() else {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("? requires {target:?} to implement From<{actual:?}>"),
                    ));
                };
                let method = self.project.instance(*index).methods[slot];
                let call = Call {
                    name: "from",
                    places: &[],
                    arguments: &[super::Argument::default()],
                    types: &[],
                    pos,
                };
                self.call_function(
                    module,
                    method,
                    Some((*index, slot)),
                    call,
                    vec![exit.value],
                    &mut Locals::default(),
                )?
            };
            let layout = self.result_layout(result, pos)?;
            let err = self.push(
                module,
                Instruction::Apply(Operator::Variant(layout, 1), vec![error]),
                pos,
            )?;
            self.blocks[self.current].end = Some(Terminator::Jump {
                to: join,
                args: args(err, &exit.values),
            });
        }
        self.current = join;
        let result = self.parameter_like(module, result, pos);
        for key in keys {
            let value = self.parameter_like(module, names.values[&key], pos);
            names.values.insert(key, value);
        }
        Ok(Some(result))
    }
}
