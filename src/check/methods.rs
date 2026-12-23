use super::Locals;
use super::{ActiveCall, Call, Compiler, Instruction, Target, bind_arguments};
use crate::{
    diagnostic::{Diagnostic, Position},
    modules::{FunctionId, Item, TraitId, matches_type_hint},
    parser::{Access, Argument, TypeName},
    value::{IntOp, Operator, RecordType, Ty, Value},
};
use std::collections::HashMap;

pub(super) struct DotMethods {
    pub traits: Vec<(TraitId, usize)>,
    pub inherent: Option<FunctionId>,
    pub private: bool,
}

pub(super) fn receiver_rank(function: &crate::parser::Function<'_>) -> u8 {
    match function.parameters.first() {
        Some(p) if p.mutable => 2,
        Some(p) if p.reference => 1,
        _ => 0,
    }
}

fn callable_operands(call: Call<'_>, ids: &[usize]) -> Result<Vec<usize>, Diagnostic> {
    if ids.is_empty()
        || call
            .arguments
            .iter()
            .enumerate()
            .any(|(i, a)| a.label.is_some() && !(i == 0 && a.label == Some("self")))
    {
        return bind_arguments(call.name, &["self", "x"], call.arguments, ids, call.pos);
    }
    Ok(ids.to_vec())
}

impl Compiler<'_, '_> {
    fn method_hints(
        &mut self,
        parameters: &[&str],
        method: &crate::parser::Function<'_>,
        ordered: &[usize],
        pos: Position,
    ) -> Result<Vec<Option<Ty>>, Diagnostic> {
        let mut inferred = HashMap::new();
        for (p, &arg) in method.parameters.iter().zip(ordered) {
            let step = &self.steps[arg];
            if let Some(hint) = &p.ty
                && !step.ty.has_inference()
                && step.empty_group.is_none()
                && hint.any_name(&|n| parameters.contains(&n))
            {
                self.infer_parameter(hint, &step.ty.clone(), parameters, &mut inferred, pos)?;
            }
        }
        Ok(parameters.iter().map(|p| inferred.remove(*p)).collect())
    }

    pub(super) fn from_call(
        &mut self,
        module: usize,
        target: &Ty,
        call: Call<'_>,
        ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let Item::TraitMethod(id, slot) = self
            .project
            .std_item(&["convert", "From", "from"], call.pos)?
        else {
            return Err(Diagnostic::compiler("missing std::convert::From::from"));
        };
        let [arg] = ids.as_slice() else {
            return Err(Diagnostic::new(
                "ArgumentError",
                call.pos,
                "from expects one argument",
            ));
        };
        let source = &self.steps[*arg].ty;
        let candidates =
            self.project
                .candidates(id, target, Some(std::slice::from_ref(source)), call.pos)?;
        let [index] = candidates.as_slice() else {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                format!("{target:?} must implement From<{source:?}>"),
            ));
        };
        self.check_owner_arguments(module, &ids, call, names)?;
        self.call_function(
            module,
            self.project.instance(*index).methods[slot],
            Some((*index, slot)),
            call,
            ids,
            names,
        )
    }

    pub(super) fn read_referent(
        &mut self,
        module: usize,
        receiver: usize,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let Ty::Struct(view) = &self.steps[receiver].ty else {
            return Ok(None);
        };
        if !view.is_borrow() {
            return Ok(None);
        }
        let key = &view.0.arguments[0];
        let expanded = self.project.expand_box_key(key, pos)?;
        let op = if expanded == *key {
            Operator::Field("#value".into())
        } else {
            Operator::ReadReferent(expanded)
        };
        self.push(module, Instruction::Apply(op, vec![receiver]), pos)
            .map(Some)
    }

    pub(super) fn mutex_lock(
        &mut self,
        module: usize,
        receiver: usize,
        place: Option<&super::BorrowInput>,
        item: Ty,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if !matches!(
            item,
            Ty::I64 | Ty::U8 | Ty::Usize | Ty::Bool | Ty::Char | Ty::F64 | Ty::RustNumber(_)
        ) {
            return Err(Diagnostic::new(
                "AbiError",
                pos,
                "mutex guards currently require a scalar payload",
            ));
        }
        let guard = Ty::Struct(crate::value::NativeGeneric::MutexGuard.layout(item));
        let Item::Struct(m, i) = self.project.std_item(&["sync", "PoisonError"], pos)? else {
            return Err(Diagnostic::compiler("missing PoisonError"));
        };
        let poison =
            Ty::Struct(
                self.project
                    .record_type(m, i, vec![guard.clone()], &mut vec![])?,
            );
        let result = self.project.result_type(guard, poison, pos)?;
        let id = self.push(
            module,
            Instruction::Apply(Operator::MutexLock(result), vec![receiver]),
            pos,
        )?;
        self.track_native_loans(module, id, &[(receiver, place, true)], names, pos)?;
        self.track_temporary(module, id, pos)?;
        Ok(id)
    }

    pub(super) fn method_call(
        &mut self,
        module: usize,
        receiver: (usize, Option<super::BorrowInput>, bool),
        expected: Option<&TypeName>,
        call: Call<'_>,
        mut ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let (receiver, place, field_first) = receiver;
        if let Some(p) = &place {
            self.scope_access(&p.place, false, names, call.pos)?;
        }
        self.check_owner_argument(module, receiver, place.as_ref(), names, call.pos)?;
        self.check_owner_arguments(module, &ids, call, names)?;
        self.note_map_use(module, receiver, names, call.pos);
        let ty = self.steps[receiver].ty.clone();
        if let Ty::Hash(_) = &ty
            && matches!(
                call.name,
                "get" | "contains" | "contains_key" | "remove" | "entry" | "insert"
            )
        {
            let index = call
                .arguments
                .iter()
                .position(|a| a.label == Some("key"))
                .or_else(|| call.arguments.iter().position(|a| a.label.is_none()));
            if let Some(index) = index
                && let Some(key) = ids.get_mut(index)
            {
                let query = !matches!(call.name, "entry" | "insert");
                let temporary = call.places.get(index).is_none_or(Option::is_none);
                *key = self.hash_operand(module, receiver, *key, query, temporary, call.pos)?;
            }
        }
        // Keep the existing std trait identity for parallel callbacks and
        // checked i64 range analysis. Verified bodies use primitive methods.
        let standard_arithmetic = !self.project.cfg.is_ts()
            && matches!(&ids[..], [id] if self.steps[*id].ty == ty)
            && (matches!(ty, Ty::I64 | Ty::Usize)
                && matches!(call.name, "wrapping_add" | "wrapping_sub" | "wrapping_mul")
                || ty == Ty::I64
                    && (IntOp::checked(call.name).is_some() || call.name == "saturating_add"))
            && !self
                .calls
                .last()
                .and_then(|frame| frame.function)
                .is_some_and(|id| self.project.function(id).1.contract.active());
        #[cfg(feature = "cpp-codegen")]
        let standard_arithmetic = standard_arithmetic && !(self.project.cfg.cpp && ty == Ty::I64);
        if !field_first
            && !standard_arithmetic
            && ty.integer_bits().is_some()
            && call.types.is_empty()
            && call.arguments.iter().all(|arg| arg.label.is_none())
            && let Some(op) = match (call.name, ids.len()) {
                ("leading_zeros", 0) => Some(Operator::LeadingZeros),
                ("trailing_zeros", 0) => Some(Operator::TrailingZeros),
                ("wrapping_add", 1) => Some(Operator::WrappingAdd),
                ("wrapping_sub", 1) => Some(Operator::WrappingSub),
                ("wrapping_mul", 1) => Some(Operator::WrappingMul),
                (name, 1) if let Some(op) = IntOp::checked(name) => Some(Operator::CheckedInteger(
                    op,
                    self.option_of(ty.clone(), call.pos)?,
                )),
                (name, 1) if let Some(op) = IntOp::saturating(name) => {
                    Some(Operator::SaturatingInteger(op))
                }
                _ => None,
            }
        {
            call.check_read_arguments()?;
            if let [id] = &mut ids[..]
                && ty.unsigned_bits().is_some()
                && let Instruction::Literal(Value::I64(n)) = self.steps[*id].instruction
            {
                let literal = super::unsigned_literal(&ty, &n.to_string(), call.pos)?;
                *id = self.push(module, Instruction::Literal(literal), call.pos)?;
            }
            ids.insert(0, receiver);
            let id = self.push(module, Instruction::Apply(op, ids), call.pos)?;
            self.source_site(module, call.pos, id, None);
            return Ok(id);
        }
        if call.name == "le" && self.abstract_order(&self.steps[receiver].ty) {
            call.check_read_arguments()?;
            if !call.types.is_empty()
                || call.arguments.iter().any(|a| a.label.is_some())
                || !matches!(&ids[..], [id] if self.steps[*id].ty == self.steps[receiver].ty)
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    call.pos,
                    "TotalPreorder::le needs one borrowed operand of the same type",
                ));
            }
            // Symbolic module bodies have no executable instance. Keep
            // both operands and the resolved trait method for Rust emission.
            let method = self
                .project
                .std_item(&["cmp", "TotalPreorder", "le"], call.pos)?;
            let id = self.step(
                module,
                Instruction::Apply(Operator::Le, vec![receiver, ids[0]]),
                Ty::Bool,
                call.pos,
            );
            self.source_site(module, call.pos, id, Some(Target::Item(method)));
            return Ok(id);
        }
        #[cfg(feature = "compiler")]
        if self.steps[receiver].ty.cute_kind().is_some() {
            return self.cute_method(module, receiver, call, ids);
        }
        #[cfg(feature = "compiler")]
        if self.steps[receiver].ty.is_mbarrier() {
            return self.mbarrier_method(module, receiver, call, ids);
        }
        if call.name == "swap" && matches!(self.steps[receiver].ty, Ty::Vector(_)) {
            let pos = call.pos;
            call.check_read_arguments()?;
            let [i, j] = ids[..] else {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    pos,
                    "swap expects two indices",
                ));
            };
            if !call.types.is_empty() || call.arguments.iter().any(|a| a.label.is_some()) {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    pos,
                    "swap expects positional indices",
                ));
            }
            let input = place
                .as_ref()
                .filter(|input| self.current_argument(input, names))
                .ok_or_else(|| {
                    Diagnostic::new("BorrowError", pos, "swap requires a live writable place")
                })?;
            self.check_place_writable(&input.place, pos)?;
            self.require_type(Some(Ty::I64), i, pos, "swap index")?;
            self.require_type(Some(Ty::I64), j, pos, "swap index")?;
            // Read both original slots before publishing either write.
            let a = self.push(
                module,
                Instruction::Apply(Operator::Index, vec![receiver, i]),
                pos,
            )?;
            let b = self.push(
                module,
                Instruction::Apply(Operator::Index, vec![receiver, j]),
                pos,
            )?;
            let first = self.push(
                module,
                Instruction::Apply(Operator::SetElement, vec![receiver, i, b]),
                pos,
            )?;
            let next = self.push(
                module,
                Instruction::Apply(Operator::SetElement, vec![first, j, a]),
                pos,
            )?;
            self.write_reference(module, &input.place, next, names, pos)?;
            let unit = self.push(module, Instruction::Literal(Value::Null), pos)?;
            // Direct Rust swap can panic. Keep the two checked loads and
            // their IndexError diagnostics unless both bounds are known.
            if [a, b].into_iter().all(|id| {
                let step = &self.steps[id];
                step.refined_index() || step.proven_safe
            }) {
                self.steps[unit].refinement = Some(super::RefinementFact::VerifiedSwap);
            }
            self.source_site(module, pos, unit, None);
            return Ok(unit);
        }
        if call.name == "add_mod"
            && call.types.is_empty()
            && matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.nat_bound().is_some())
        {
            return self.add_mod(module, receiver, call, &ids);
        }
        if matches!(call.name, "binary_search" | "binary_search_by_key")
            && matches!(
                self.project.refinement(&self.steps[receiver].ty),
                Some(crate::parser::Refinement::Sorted { .. })
            )
        {
            let result = self.sorted_search(module, receiver, call, &ids)?;
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        #[cfg(feature = "compiler")]
        if self.steps[receiver].ty.tensor_parts().is_some()
            && ids.is_empty() && call.types.is_empty()
            && let Some(op) = match call.name {
                "clone" => Some(crate::value::TensorOp::Clone),
                "spec" => Some(crate::value::TensorOp::Signature),
                "contiguous" => return self.pack_view(module,receiver,call.pos),
                name => crate::value::TensorOp::query(name),
            }
        {
            return self.push(module, Instruction::Apply(Operator::Tensor(op), vec![receiver]), call.pos);
        }
        if self.const_eval
            && let Some(id) = self.proof_method(module, receiver, call, &ids)?
        {
            return Ok(id);
        }
        if call.name == "len"
            && call.types.is_empty()
            && ids.is_empty()
            && let Some((_, n)) = self.steps[receiver].ty.array_parts()
        {
            return self.push(module, Instruction::Literal(Value::Usize(n)), call.pos);
        }
        for &id in &ids {
            self.note_map_use(module, id, names, call.pos);
        }
        // An erased receiver exposes the interface even when its concrete
        // payload also has a built-in method with the same name.
        if let Some(method) = self.object_method(receiver, call.name, call.pos)? {
            let call = Call {
                    places: &[place],
                    arguments: &[Argument {
                        label: Some("self"),
                        access: Access::Receiver,
                    }],
                    ..call
            };
            if let Instruction::Apply(Operator::BoxTag, args) = &self.original(receiver).instruction {
                return self.dispatch_object(module, receiver, args[0], method, call, names);
            }
            return self.dispatch(module, call, vec![receiver], Some(method), expected, names);
        }
        if call.name == "borrow"
            && call.types.is_empty()
            && ids.is_empty()
            && matches!(&self.steps[receiver].ty, Ty::Struct(a) if a.arena_element().is_some())
        {
            let result = self.push(
                module,
                Instruction::Apply(Operator::ArenaBorrow, vec![receiver]),
                call.pos,
            )?;
            self.track_native_loans(
                module,
                result,
                &[(receiver, place.as_ref(), true)],
                names,
                call.pos,
            )?;
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        if call.name == "alloc"
            && call.types.is_empty()
            && call.arguments.len() == 1
            && call.arguments[0].label.is_none()
            && let Ty::Struct(view) = &self.steps[receiver].ty
            && view.is_borrow()
            && matches!(&view.0.arguments[0], Ty::Struct(a) if a.arena_element().is_some())
        {
            let result = self.push(
                module,
                Instruction::Apply(Operator::ArenaAlloc, vec![receiver, ids[0]]),
                call.pos,
            )?;
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        if call.name == "lock"
            && let Ty::Struct(s) = &self.steps[receiver].ty
            && let Some(item) = s.mutex_item().cloned()
        {
            if !ids.is_empty() || !call.types.is_empty() {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    call.pos,
                    "lock takes no arguments",
                ));
            }
            let id = self.mutex_lock(module, receiver, place.as_ref(), item, names, call.pos)?;
            self.source_site(module, call.pos, id, None);
            return Ok(id);
        }
        if call.name == "windows_mut" && matches!(self.steps[receiver].ty, Ty::Vector(_)) {
            return self.windows_mut(module, receiver, place.as_ref(), call, &ids, names);
        }
        if call.name == "next"
            && self
                .cursor_source(&self.steps[receiver].ty, "WindowsMut", call.pos)
                .is_some()
        {
            return self.lending_next(module, receiver, place, call, names);
        }
        if matches!(call.name, "get" | "get_mut" | "first" | "first_mut" | "last" | "last_mut")
            && matches!(self.steps[receiver].ty, Ty::Vector(_))
        {
            return self.slice_lookup(module, receiver, place.as_ref(), call, &ids, names);
        }
        if call.name == "iter_mut" && matches!(self.steps[receiver].ty, Ty::Vector(_)) {
            return self.mutable_cursor(module, receiver, place.as_ref(), call, names);
        }
        let cursor = if call.name == "next"
            && self
                .cursor_source(&self.steps[receiver].ty, "IterMut", call.pos)
                .is_some()
            && ids.is_empty()
        {
            Some((
                self.field_origin(receiver, &["index".to_owned()]),
                place.clone(),
            ))
        } else {
            None
        };
        if call.name == "split_at_mut" && matches!(self.steps[receiver].ty, Ty::Vector(_)) {
            return self.split_at_mut(module, receiver, place.as_ref(), call, &ids, names);
        }
        if call.name == "parse"
            && self.steps[receiver].ty == Ty::String
            && let [ty] = call.types
            && ids.is_empty()
        {
            let ty = self.project.bound_type(
                module,
                ty,
                &self.type_arguments,
                self.imports(),
                call.pos,
            )?;
            let target = match ty {
                Ty::I64 => "i64",
                Ty::Usize => "usize",
                _ => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        call.pos,
                        format!("unsupported parse target {ty:?}"),
                    ));
                }
            };
            let item = self.project.std_item(&[target, "from_str"], call.pos)?;
            let result = self.call(
                module,
                Some(Target::Item(item)),
                Call {
                    name: "from_str",
                    types: &[],
                    places: &[place],
                    arguments: &[Argument::default()],
                    ..call
                },
                vec![receiver],
                names,
            )?;
            self.source_site(module, call.pos, result, Some(Target::Item(item)));
            return Ok(result);
        }
        if self.steps[receiver].ty == Ty::String
            && call.name == "len"
            && ids.is_empty()
            && call.types.is_empty()
            && matches!(expected, Some(TypeName::Named(name)) if name == "usize")
        {
            let result = self.push(
                module,
                Instruction::Apply(Operator::StringLen, vec![receiver]),
                call.pos,
            )?;
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        if self.steps[receiver].ty == Ty::F64 && call.name == "sqrt" {
            if !ids.is_empty() || !call.types.is_empty() {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    call.pos,
                    "sqrt takes no arguments",
                ));
            }
            let value = self.push(
                module,
                Instruction::Apply(Operator::Sqrt, vec![receiver]),
                call.pos,
            )?;
            self.source_site(module, call.pos, value, None);
            return Ok(value);
        }
        if call.name == "unwrap"
            && let Ty::Enum(ty) = &self.steps[receiver].ty
            && (self.is_std_result(&self.steps[receiver].ty, call.pos)
                || matches!(&ty.0.arguments[..], [item] if ty.0.name == "Option" && self.option_of(item.clone(), call.pos)? == *ty))
        {
            if !ids.is_empty() || !call.types.is_empty() {
                return Err(Diagnostic::new(
                    "ArgumentError",
                    call.pos,
                    "unwrap takes no arguments",
                ));
            }
            self.require_owner(receiver, call.pos, module);
            let result = self.push(
                module,
                Instruction::Apply(Operator::Unwrap, vec![receiver]),
                call.pos,
            )?;
            if !self.panic_allowed() {
                self.checked_unwraps.push(result);
            }
            let result = self.resolve_slice_payload(module, result, receiver, names, call.pos)?;
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        if call.name == "spawn"
            && matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.is_thread_scope())
        {
            return self.scoped_spawn(module, receiver, call, &ids, names);
        }
        if call.name == "join"
            && matches!(&self.steps[receiver].ty, Ty::Struct(s) if s.is_join_handle() || s.is_scoped_handle())
        {
            return self.join_thread(module, receiver, place.as_ref(), call, names);
        }
        if let Some(result) = self.box_method(module, receiver, place.as_ref(), call, names)? {
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        if let Some(result) =
            self.hash_method(module, receiver, place.as_ref(), call, &ids, names)?
        {
            self.source_site(module, call.pos, result, None);
            return Ok(result);
        }
        if let Some(value) = self.read_referent(module, receiver, call.pos)? {
            return self.method_call(
                module,
                (value, None, field_first),
                expected,
                call,
                ids,
                names,
            );
        }
        if field_first
            && let Ty::Struct(record) = &self.steps[receiver].ty
            && record.0.fields.iter().any(|f| f.name == call.name)
        {
            self.project.check_field(module, &self.steps[receiver].ty, call.name, call.pos)?;
            let field = self.push(
                module,
                Instruction::Apply(Operator::Field(call.name.into()), vec![receiver]),
                call.pos,
            )?;
            return self.invoke(module, field, call, ids, names);
        }
        let vector = matches!(self.steps[receiver].ty, Ty::Vector(_));
        if vector
            && call.name == "into_iter"
            && let Some(input) = &place
            && let [path] = input.place.paths.as_slice()
            && path.path.is_empty()
        {
            self.move_binding(
                module,
                &path.root,
                receiver,
                names,
                self.steps[receiver].pos,
            )?;
        }
        ids.insert(0, receiver);
        let mut arguments = vec![Argument {
            label: Some("self"),
            access: Access::Receiver,
        }];
        let mut places = vec![place];
        places.extend_from_slice(call.places);
        arguments.extend_from_slice(call.arguments);
        // The verifier modeled these particular standard operations.
        // A user extension with the same spelling must not replace them.
        let standard = match call.name {
            "push" | "insert" | "pop" if self.vector_update(module, call.pos).is_some() => {
                Some(["vec", "VecExt"])
            }
            "push" if self.verified_operator(module, call.pos, &Operator::Append) => {
                Some(["vec", "VecExt"])
            }
            "to_vec" if self.verified_operator(module, call.pos, &Operator::Slice) => {
                Some(["slice", "ToVec"])
            }
            "is_ok" | "is_err"
                if self.verified_operator(module, call.pos, &Operator::Discriminant) =>
            {
                Some(["result", "ResultExt"])
            }
            _ if self.verified_operator(module, call.pos, &Operator::Discriminant) => {
                Some(["option", "OptionExt"])
            }
            _ => None,
        };
        let qualified = if let Some([m, t]) = standard {
            let Item::TraitMethod(id, slot) =
                self.project.std_item(&[m, t, call.name], call.pos)?
            else {
                return Err(Diagnostic::compiler("missing verified standard method"));
            };
            Some((id, slot))
        } else {
            None
        };
        let result = self.dispatch(
            module,
            Call {
                places: &places,
                arguments: &arguments,
                ..call
            },
            ids,
            qualified,
            expected,
            names,
        )?;
        if vector
            && call.name == "iter"
            && let Some(input) = &places[0]
        {
            self.track_native_loans(
                module,
                result,
                &[(receiver, Some(input), true)],
                names,
                call.pos,
            )?;
        }
        if let Some((before, Some(input))) = cursor {
            let after = self.read_reference(module, &input.place, names, call.pos)?;
            let after = self.field_origin(after, &["index".to_owned()]);
            self.cursors.advance(result, before, after);
        }
        Ok(result)
    }

    pub(super) fn named_methods(&self, module: usize, name: &str) -> Vec<(TraitId, usize)> {
        let project = self.project;
        let mut visible = project.visible_traits(module, self.imports());
        if let Some(frame) = self.calls.last() {
            visible.extend(
                frame
                    .type_bounds
                    .values()
                    .flatten()
                    .map(|&i| project.instance(i).trait_id),
            );
        }
        let mut candidates = Vec::new();
        for id in visible {
            if let Some(slot) = project
                .trait_decl(id)
                .methods
                .iter()
                .position(|m| m.function.name == name)
                && !candidates.contains(&(id, slot))
            {
                candidates.push((id, slot));
            }
        }
        candidates
    }

    // Both contextual argument typing and final dispatch must search the
    // same receiver kinds. Within a kind, a visible inherent method wins.
    pub(super) fn dot_methods(
        &self,
        module: usize,
        receiver: &Ty,
        name: &str,
        pos: Position,
    ) -> Result<DotMethods, Diagnostic> {
        let project = self.project;
        let found = project.inherent_method(name, receiver, pos)?;
        let inherent =
            found.filter(|&id| project.method_visible(module, id, self.imports().is_some()));
        let rank = inherent.map(|id| receiver_rank(project.function(id).1));
        let mut traits = self.named_methods(module, name);
        traits.retain(|&(id, slot)| {
            let f = &project.trait_decl(id).methods[slot].function;
            f.parameters.first().is_some_and(|p| p.name == "self")
                && rank.is_none_or(|r| receiver_rank(f) < r)
        });
        traits.sort_by_key(|&(id, slot)| {
            receiver_rank(&project.trait_decl(id).methods[slot].function)
        });
        Ok(DotMethods {
            traits,
            inherent,
            private: found.is_some() && inherent.is_none(),
        })
    }

    pub(super) fn dispatch(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: Vec<usize>,
        qualified: Option<(TraitId, usize)>,
        expected: Option<&TypeName>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let project = self.project;
        // Only dot syntax searches inherent impls. A qualified trait call must
        // stay bound to that trait, and a bare function never searches a type.
        let dot = qualified.is_none()
            && call
                .arguments
                .first()
                .is_some_and(|a| a.access == Access::Receiver);
        let DotMethods {
            traits: methods,
            inherent,
            private,
        } = if dot {
            self.dot_methods(module, &self.steps[ids[0]].ty, call.name, call.pos)?
        } else {
            DotMethods {
                traits: qualified
                    .map(|m| vec![m])
                    .unwrap_or_else(|| self.named_methods(module, call.name)),
                inherent: None,
                private: false,
            }
        };
        let callable = project.callable;
        let mut selected = None;
        let mut selected_rank = None;
        let mut mismatch = None;
        for &(id, slot) in &methods {
            let declaration = project.trait_decl(id);
            let method = &declaration.methods[slot].function;
            if !method.parameters.first().is_some_and(|p| p.name == "self") {
                continue;
            }
            let rank = receiver_rank(method);
            if dot && selected_rank.is_some_and(|r| r < rank) {
                break;
            }
            let parameters: Vec<_> = method.parameters.iter().map(|p| p.name).collect();
            let is_callable = callable == Some(id);
            let ordered = match if is_callable {
                callable_operands(call, &ids)
            } else {
                bind_arguments(call.name, &parameters, call.arguments, &ids, call.pos)
            } {
                Ok(ordered) => ordered,
                Err(e) => {
                    mismatch = Some(e);
                    continue;
                }
            };
            let signature = if is_callable {
                let inputs = ordered[1..]
                    .iter()
                    .zip(&call.arguments[1..])
                    .map(|(&i, arg)| {
                        let ty = self.argument_type(i, call.pos)?;
                        Ok::<_, Diagnostic>(if arg.access == Access::Mut {
                            Ty::Struct(RecordType::mutable_parameter(ty, false))
                        } else {
                            ty
                        })
                    })
                    .collect::<Result<_, _>>()?;
                Some(Ty::Struct(RecordType::tuple(inputs)))
            } else {
                None
            };
            let mut hints = if let Some(input) = &signature {
                vec![(!input.has_inference()).then(|| input.clone()), None]
            } else {
                match self.method_hints(&declaration.parameters, method, &ordered, call.pos) {
                    Ok(hints) => hints,
                    Err(error) => {
                        mismatch = Some(error);
                        continue;
                    }
                }
            };
            if let (Some(expected), Some(TypeName::Named(result))) = (expected, &method.returns)
                && let Some(i) = declaration.parameters.iter().position(|&p| p == result)
                && hints[i].is_none()
            {
                hints[i] = Some(project.bound_type(
                    module,
                    expected,
                    &self.type_arguments,
                    self.imports(),
                    call.pos,
                )?);
            }
            let receiver = &self.steps[ordered[0]].ty;
            let empty = self.steps[ordered[0]].empty_group.is_some();
            let infer_vector =
                empty || (receiver.has_inference() && receiver.vector_element().is_some());
            let evidence = self
                .calls
                .last()
                .and_then(|frame| frame.receivers.get(&ordered[0]))
                .and_then(|paths| paths.get(&[][..]));
            let candidates = match evidence {
                Some(indices) => indices.clone(),
                None if infer_vector && hints.iter().any(Option::is_some) => project
                    .inferred_vector_methods(id, (!empty).then_some(receiver), &hints, call.pos)?,
                None => project.matching(id, receiver, &hints, call.pos)?,
            };
            for index in candidates {
                let item = project.instance(index);
                let matches_receiver = if empty {
                    item.receiver.vector_element().is_some()
                } else {
                    matches_type_hint(receiver, &item.receiver)
                };
                if item.trait_id != id
                    || !matches_receiver
                    || (!is_callable
                        && hints.iter().zip(&item.arguments).any(|(hint, arg)| {
                            hint.as_ref().is_some_and(|t| !matches_type_hint(t, arg))
                        }))
                {
                    continue;
                }
                // A trait parameter can distinguish impls for the same receiver.
                if let Some(input) = &signature {
                    let actual = input.tuple_fields().expect("call signature");
                    let Some(formals) = item.arguments[0].tuple_fields() else {
                        continue;
                    };
                    if actual.len() != formals.len()
                        || !actual.iter().zip(formals).all(|(a, b)| {
                            match (RecordType::mutable_input(a), RecordType::mutable_input(b)) {
                                (Some((a, _)), Some((b, _))) => matches_type_hint(a, b),
                                (None, None) => matches_type_hint(a, b),
                                _ => false,
                            }
                        })
                    {
                        continue;
                    }
                } else if !declaration.parameters.is_empty() {
                    let types = project.trait_bindings(&item);
                    let matches = method
                        .parameters
                        .iter()
                        .zip(&ordered)
                        .all(|(p, &argument)| {
                            p.ty.as_ref()
                                .and_then(|t| {
                                    project.bound_type(id.owner, t, &types, None, call.pos).ok()
                                })
                                .is_none_or(|t| {
                                    self.steps[argument].empty_group.is_some()
                                        || matches_type_hint(&self.steps[argument].ty, &t)
                                })
                        });
                    if !matches {
                        continue;
                    }
                }
                if let Some((prior, _, _)) = selected {
                    let describe = |index: usize| {
                        let implementation = project.instance(index);
                        let tr = project.trait_decl(implementation.trait_id);
                        let name = tr.name;
                        if implementation.arguments.is_empty() {
                            format!("{name}::{}", method.name)
                        } else {
                            let args = implementation
                                .arguments
                                .iter()
                                .map(|ty| format!("{ty:?}"))
                                .collect::<Vec<_>>()
                                .join(", ");
                            format!("{name}<{args}>::{}", method.name)
                        }
                    };
                    return Err(Diagnostic::new(
                        "TypeError",
                        call.pos,
                        format!(
                            "ambiguous method {} for {receiver:?} ({} and {})",
                            method.name,
                            describe(prior),
                            describe(index)
                        ),
                    ));
                }
                selected = Some((index, slot, ordered[0]));
                selected_rank = Some(rank);
            }
        }
        let observed = self
            .calls
            .last()
            .and_then(|frame| frame.function)
            .and_then(|caller| {
                project
                    .contracts
                    .borrow()
                    .observed_calls
                    .get(&(caller, call.pos))
                    .copied()
            });
        if let Some(expected) = observed
            && selected
                .map(|(i, slot, _)| project.instance(i).methods[slot])
                .or(inherent)
                != Some(expected)
        {
            return Err(Diagnostic::new(
                "VerificationError",
                call.pos,
                "read-only method target changed after verification",
            ));
        }
        let promised = self.verified_call(module, call.pos);
        if let Some(FunctionId::Default(id, slot)) = promised
            && !selected
                .is_some_and(|(i, actual, _)| project.instance(i).trait_id == id && actual == slot)
        {
            return Err(Diagnostic::new(
                "VerificationError",
                call.pos,
                "trait method target changed after verification",
            ));
        }
        // A same-named inherent method cannot stand in for the relation
        // used by the generic proof.
        let verified_call = observed.is_none()
            && promised.is_none()
            && matches!(call.name, "le" | "beq" | "len" | "is_empty")
            && self
                .calls
                .last()
                .and_then(|frame| frame.function)
                .is_some_and(|id| {
                    let (owner, f) = project.function(id);
                    let session = project.contracts.borrow();
                    f.contract.active()
                        || session.verified(owner, f).is_some()
                        || session.observations.contains(&(owner, f.pos))
                });
        let comparison = match call.name {
            "le" => Some("TotalPreorder"),
            "beq" => Some("LawfulEq"),
            _ => None,
        };
        if verified_call
            && let Some(relation) = comparison
            && !selected.is_some_and(|(index, slot, _)| {
                let implementation = project.instance(index);
                implementation.source.is_some()
                    && project
                        .std_item(&["cmp", relation, call.name], call.pos)
                        .ok()
                        == Some(Item::TraitMethod(implementation.trait_id, slot))
            })
        {
            return Err(Diagnostic::new(
                "VerificationError",
                call.pos,
                format!(
                    "expected the verified std::cmp::{relation}::{} implementation",
                    call.name
                ),
            ));
        }
        // The sequence model uses the standard length operation. A method
        // with the same spelling cannot supply its proof.
        if verified_call
            && matches!(call.name, "len" | "is_empty")
            && !selected.is_some_and(|(index, slot, _)| {
                let id = project.instance(index).trait_id;
                project
                    .std_item(&["vec", "VecExt", call.name], call.pos)
                    .ok()
                    == Some(Item::TraitMethod(id, slot))
                    && project
                        .is_standard(project.function(project.instance(index).methods[slot]).0)
            })
        {
            return Err(Diagnostic::new(
                "VerificationError",
                call.pos,
                if call.name == "len" {
                    "expected standard vector length"
                } else {
                    "expected standard vector emptiness check"
                },
            ));
        }
        if selected.is_none() && private {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                format!("private method {}", call.name),
            ));
        }
        if selected.is_none()
            && let Some(id) = inherent
        {
            let result = self.call_function(module, id, None, call, ids, names)?;
            self.source_site(
                module,
                call.pos,
                result,
                Some(Target::Item(Item::Inherent(id))),
            );
            return Ok(result);
        }
        if let Some((index, slot, receiver)) = selected {
            let implementation = project.instance(index);
            if self.steps[receiver].empty_group.is_some() || self.steps[receiver].ty.has_inference()
            {
                self.require_type(
                    Some(implementation.receiver.clone()),
                    receiver,
                    call.pos,
                    call.name,
                )?;
            }
            if call.name == "take"
                && self.steps[receiver].ty.owns_resources()
                && project
                    .std_item(&["option", "OptionExt", "take"], call.pos)
                    .ok()
                    == Some(Item::TraitMethod(implementation.trait_id, slot))
            {
                return self.take_owned_option(module, receiver, call, names);
            }
            if callable == Some(implementation.trait_id) {
                if !call.types.is_empty()
                    || (implementation.source.is_some()
                        && call.arguments.iter().any(|a| a.access == Access::Mut))
                {
                    return Err(Diagnostic::new(
                        "TypeError",
                        call.pos,
                        "a callable signature takes value arguments",
                    ));
                }
                let ordered = callable_operands(call, &ids)?;
                let receiver = ordered[0];
                let signature = &implementation.arguments[0];
                for (&id, ty) in ordered[1..]
                    .iter()
                    .zip(signature.tuple_fields().expect("call signature"))
                {
                    self.require_type(
                        Some(RecordType::mutable_input(ty).map_or(ty, |(t, _)| t).clone()),
                        id,
                        call.pos,
                        call.name,
                    )?;
                }
                if implementation.source.is_none() {
                    // The compiler supplies Callable for closures and named functions.
                    // Their native entry point already takes the individual arguments.
                    let Ty::Errors(errors) = &implementation.types["Self::Error"] else {
                        unreachable!("closure error set")
                    };
                    self.check_call_effects(call.name, Some(errors), call.pos)?;
                    let args = &ordered[1..];
                    let mut places: Vec<_> = call.places.iter().skip(1).cloned().collect();
                    for (i, ty) in signature
                        .tuple_fields()
                        .expect("call signature")
                        .iter()
                        .enumerate()
                    {
                        if matches!(RecordType::mutable_input(ty), Some((_, true)))
                            && let Some(Some(input)) = places.get_mut(i)
                        {
                            let zero =
                                self.push(module, Instruction::Literal(Value::I64(0)), call.pos)?;
                            let len = self.push(
                                module,
                                Instruction::Apply(Operator::Length, vec![args[i]]),
                                call.pos,
                            )?;
                            for path in &mut input.place.paths {
                                self.project_region(
                                    module,
                                    path,
                                    zero,
                                    Some(len),
                                    args[i],
                                    call.pos,
                                )?;
                            }
                        }
                    }
                    let call = Call { places: &places, arguments: &call.arguments[1..], ..call };
                    let result = if let Some(callback) = self.bound_callback(receiver, names, call.pos)? {
                        self.call_borrowing_closure(module, &callback, call, args.to_vec(), names)?
                    } else { self.invoke_closure(module, receiver, call, args.to_vec(), names)? };
                    self.require_type(
                        Some(implementation.arguments[1].clone()),
                        result,
                        call.pos,
                        call.name,
                    )?;
                    return Ok(result);
                }
                let input = match &ordered[1..] {
                    [one] => *one,
                    args => {
                        let Ty::Struct(tuple) = &implementation.arguments[0] else {
                            unreachable!("call signature")
                        };
                        self.push(
                            module,
                            Instruction::Apply(Operator::Construct(tuple.clone()), args.to_vec()),
                            call.pos,
                        )?
                    }
                };
                return self.call_function(
                    module,
                    implementation.methods[slot],
                    Some((index, slot)),
                    Call {
                        places: &[],
                        arguments: &[Argument::default(), Argument::default()],
                        ..call
                    },
                    vec![receiver, input],
                    names,
                );
            }
            let result = self.call_function(
                module,
                project.instance(index).methods[slot],
                Some((index, slot)),
                call,
                ids,
                names,
            )?;
            if call.name == "next"
                && project.std_item(&["slice", "LendingIterator", "next"], call.pos).ok()
                    == Some(Item::TraitMethod(implementation.trait_id, slot))
            {
                self.forward_window(module, result, call, names)?;
            }
            self.source_site(
                module,
                call.pos,
                result,
                Some(Target::Item(Item::TraitMethod(
                    implementation.trait_id,
                    slot,
                ))),
            );
            return Ok(result);
        }
        if let Some(e) = mismatch
            && methods.len() == 1
        {
            return Err(e);
        }
        let name = call.name;
        if !call
            .arguments
            .first()
            .is_some_and(|a| a.access == Access::Receiver)
            && methods.is_empty()
            && qualified.is_none()
        {
            return Err(Diagnostic::new(
                "NameError",
                call.pos,
                format!("unknown function {name}"),
            ));
        }
        let traits = methods
            .iter()
            .map(|(id, _)| project.trait_decl(*id).name)
            .collect::<Vec<_>>()
            .join(", ");
        let receiver = ids
            .first()
            .map(|&i| format!("{:?}", self.steps[i].ty))
            .unwrap_or_default();
        if qualified.is_some_and(|(id, _)| Some(id) == callable) {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                format!("{receiver} is not callable with these arguments"),
            ));
        }
        Err(Diagnostic::new(
            "TypeError",
            call.pos,
            format!("{receiver} has no method {name} matching {traits}"),
        ))
    }

    pub(super) fn call_function(
        &mut self,
        module: usize,
        definition: FunctionId,
        method: Option<(usize, usize)>,
        call: Call<'_>,
        mut ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let (owner, f) = self.project.function(definition);
        #[cfg(feature = "compiler")]
        if module == 0 && owner == 0 && call.pos != f.pos && self.project.cfg.preview.active {
            self.project.cfg.preview.record(call.pos, f.name);
        }
        #[cfg(all(feature = "compiler", feature = "ts"))]
        if self.project.ts_exports.has_constraints()
            && (self.checking_body != Some(definition) || !self.calls.is_empty())
        {
            crate::ts::policy::validate(
                self.project, definition, module, call.pos,
                self.calls.iter().rev().map(|frame| frame.function), self.current,
                |name| names.values.contains_key(name) || names.aliases.contains_key(name),
            ).map_err(|e| crate::ts::callback::at_caller(
                self.project, self.inline_site.as_deref(), e,
            ))?;
        }
        let defaults = f.omitted_defaults(call.arguments.iter().map(|a| a.label), false);
        let mut filled;
        let mut places;
        let mut call = call;
        if !defaults.is_empty() {
            use crate::parser::DefaultArgument;
            filled = call.arguments.to_vec();
            places = call.places.to_vec();
            places.resize(ids.len(), None);
            for (i, name, default) in defaults {
                let value = match default {
                    DefaultArgument::VectorLength { vector, offset } => {
                        let source = f.length_source(*vector, call.arguments, &ids, call.pos)?;
                        let Some((_, len)) = self.steps[source].ty.array_parts() else {
                            return Err(Diagnostic::new(
                                "ShapeError",
                                call.pos,
                                "cannot infer the implicit length without a vector",
                            ));
                        };
                        let length = i64::try_from(len).map_err(|_| {
                            Diagnostic::new("ShapeError", call.pos, "length index overflow")
                        })?;
                        if length < *offset {
                            return Err(Diagnostic::new(
                                "ShapeError",
                                call.pos,
                                format!(
                                    "cannot infer {name}: vector length {length} is less than {offset}"
                                ),
                            ));
                        }
                        Value::I64(length - offset)
                    }
                    DefaultArgument::Integer(n) => Value::I64(*n),
                    DefaultArgument::Float(n) => Value::F64(n.to_bits()),
                    DefaultArgument::Bool(b) => Value::Bool(*b),
                    DefaultArgument::Text(s) => Value::String(s.clone().into()),
                    DefaultArgument::EmptyVector(item) => Value::Vector(item.clone(), crate::value::Values(vec![])),
                };
                let id = self.push(module, Instruction::Literal(value), call.pos)?;
                let at = i.min(ids.len());
                ids.insert(at, id);
                places.insert(at, None);
                filled.insert(
                    at,
                    Argument {
                        label: Some(name),
                        ..Argument::default()
                    },
                );
            }
            call.arguments = &filled;
            call.places = &places;
        }
        if f.const_only && !self.const_eval {
            return Err(Diagnostic::new(
                "TypeError",
                call.pos,
                format!("const fn {} requires a const context", f.name),
            ));
        }
        let reference_target = f.return_origins.is_reference().then_some(definition);
        // Rust module exports need the resolved borrow contract even when
        // they do not request the full call trace used by parallel programs.
        let trace = if self.project.modules[owner].owned
            && (self.project.record_native_calls
                || self.project.cfg.collect_hints()
                || reference_target.is_some() && self.project.cfg.is_build())
        {
            let params = f.parameters.iter().map(|p| p.name).collect::<Vec<_>>();
            super::bind_arguments(call.name, &params, call.arguments, &ids, call.pos).ok()
        } else {
            None
        };
        let parent = self.inline_site.take();
        self.inline_site = Some(std::rc::Rc::new(super::InlineSite {
            file: self.project.modules[module].source.clone(),
            artifact_file: self.project.modules[module].artifact_source.clone(),
            pos: call.pos,
            #[cfg(feature = "compiler")]
            device_function: self.on_device().then(|| f.name.into()),
            parent: parent.clone(),
        }));
        let diagnostic_inputs = (self.project.cfg.jsonl && (module != owner || call.pos != f.pos))
            .then(|| ids.clone());
        let start = self.steps.len();
        // Inline calls can nest just as deeply during ordinary checking as
        // during constant evaluation, including on a test worker's stack.
        let result = super::constants::with_stack(|| {
            self.function_body(module, definition, method, call, ids, names)
        });
        self.inline_site = parent;
        let output = result.map_err(|error| {
            let Some(ids) = diagnostic_inputs else { return error };
            let args = ids.iter().map(|&id| format!("{:?}", self.steps[id].ty)).collect::<Vec<_>>().join(", ");
            error.related(&self.project.modules[owner].source, f.pos, format!("Definition of {}", f.name))
                .related(&self.project.modules[module].source, call.pos, format!("Call to {}({args})", f.name))
        })?;
        if !self.const_eval && let Some(outlines) = &mut self.outlines {
            outlines.observe(definition, f, start, self.steps.len());
        }
        #[cfg(feature = "analysis")]
        if module == 0 && owner != 0 && !self.project.is_standard(owner)
            && let Some(hints) = &self.project.hints
        {
            // Different instantiations can select different implementations.
            // Never jump to an arbitrary one of several targets.
            let target = (owner, f.pos, f.name.to_owned());
            hints.borrow_mut().imported.entry(call.pos)
                .and_modify(|previous| {
                    if previous.as_ref() != Some(&target) { *previous = None; }
                })
                .or_insert(Some(target));
        }
        if let Some(inputs) = trace {
            #[cfg(feature = "analysis")]
            if owner == 0 && let Some(hints) = &self.project.hints {
                let args = inputs.iter().map(|&id| &self.steps[id].ty);
                hints.borrow_mut().function(f, (module == 0).then_some(call.pos), args, &self.steps[output].ty);
            }
            self.native_calls.push(super::NativeCall {
                caller: (module, call.pos),
                module: owner,
                definition: f.pos,
                reference_target,
                inputs,
                output,
            });
        }
        Ok(output)
    }

    fn function_body(
        &mut self,
        module: usize,
        definition: FunctionId,
        method: Option<(usize, usize)>,
        call: Call<'_>,
        ids: Vec<usize>,
        names: &mut Locals,
    ) -> Result<usize, Diagnostic> {
        let project = self.project;
        let pos = call.pos;
        let (owner, function) = project.function(definition);
        #[cfg(feature = "ts")]
        if project.cfg.is_ts() && function.is_async
            && (function.return_origins.is_reference()
                || function.parameters.iter().any(|p| p.reference))
        {
            return Err(Diagnostic::new(
                "BackendError", pos, "TypeScript async functions require by-value inputs and results",
            ));
        }
        if function.is_async
            && (function.is_generic()
                || function
                    .parameters
                    .iter()
                    .any(|p| p.ty.is_none() || p.mutable))
        {
            return Err(Diagnostic::new(
                "TypeError",
                function.pos,
                "async fn requires concrete parameters and does not support mutable borrows",
            ));
        }
        if function.name == "clone"
            && let [value] = ids[..]
            && method.is_some_and(|(index, slot)| {
                project.std_item(&["clone", "Clone", "clone"], pos).ok()
                    == Some(Item::TraitMethod(project.instance(index).trait_id, slot))
            })
            && call.types.is_empty()
            && call.arguments.iter().all(|arg| arg.access != Access::Mut)
        {
            // These IR containers are persistent values. A snapshot of standard
            // scalar elements has no observable per-element Clone calls. Native
            // storage copies only if both versions remain live across a write.
            let scalar = |t: &Ty| {
                matches!(
                    t,
                    Ty::I64
                        | Ty::U8
                        | Ty::Bool
                        | Ty::F64
                        | Ty::Char
                        | Ty::String
                        | Ty::ByteView
                        | Ty::Null
                )
            };
            let builtin_impl =
                |path: &[&str]| project.std_item(path, pos).ok() == Some(Item::Module(owner));
            if self.steps[value].receiver_view
                && matches!(self.steps[value].ty, Ty::String | Ty::Vector(_))
                && !self.steps[value].borrowed_slice
            {
                let copy = self.push(module, Instruction::Alias(value), pos)?;
                self.steps[copy].receiver_view = false;
                return Ok(copy);
            }
            let snapshot = match &self.steps[value].ty {
                Ty::Vector(e) => scalar(&e.ty()) && builtin_impl(&["clone"]),
                Ty::Hash(t) => {
                    t.0.iter().all(scalar)
                        && (builtin_impl(&["collections", "hash_map"])
                            || builtin_impl(&["collections", "hash_set"]))
                }
                _ => false,
            };
            if snapshot {
                return Ok(value);
            }
        }
        if function.name == "clone"
            && ids.len() == 1
            && matches!(&self.steps[ids[0]].ty, Ty::Struct(s) if s.is_box())
            && project.std_item(&["boxed"], pos)? == crate::modules::Item::Module(owner)
            && let Some(result) = self.clone_recursive_box(module, ids[0], names, pos)?
        {
            return Ok(result);
        }
        #[cfg(feature = "compiler")]
        let tile_entry = self.tile.is_some() && self.calls.is_empty();
        #[cfg(not(feature = "compiler"))]
        let tile_entry = false;
        if function.tile && !tile_entry {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("#[tile] function {} requires a Tile launch", call.name),
            ));
        }
        let contract =
            method.map(|(i, slot)| FunctionId::Default(project.instance(i).trait_id, slot));
        let declaration = contract
            .map(|id| project.function(id).1)
            .unwrap_or(function);
        let params: Vec<_> = declaration.parameters.iter().map(|p| p.name).collect();
        let mut ids = bind_arguments(call.name, &params, call.arguments, &ids, pos)?;
        let has_contract = function.contract.active() || declaration.contract.active();
        if has_contract {
            super::contracts::verify(project, owner, function)
                .map_err(|e| e.in_file(&project.modules[owner].source))?;
        }
        for (p, &id) in function.parameters.iter().zip(&ids) {
            if !p.reference && !p.mutable {
                self.require_owned_slice(module, id, pos)?;
            }
        }
        let scope_body = self.scope_body(&ids);
        let mut writes =
            self.mutable_arguments(module, call, &params, &function.parameters, &ids, names)?;
        let places = if function.parameters.iter().any(|p| p.reference || p.mutable)
            || ids.iter().any(|&id| self.steps[id].ty.tensor_parts().is_some())
        {
            self.argument_locations(call, &params)?
        } else {
            Vec::new()
        };
        // Tensor operands in an operator are loans. An ordinary value
        // parameter, including a generic one, takes ownership instead.
        for (i, (p, place)) in function.parameters.iter().zip(&places).enumerate() {
            if !p.reference && !p.mutable && self.steps[ids[i]].ty.tensor_parts().is_some()
                && let Some(input) = place
            {
                self.require_exclusive(&places, i, pos)?;
                let [path] = input.place.paths.as_slice() else {
                    return Err(Diagnostic::new("BorrowError", pos, "cannot move a borrowed tensor"));
                };
                if !path.path.is_empty() || !self.current_argument(input, names) {
                    return Err(Diagnostic::new("BorrowError", pos, "tensor move requires a live owning binding"));
                }
                self.check_projection_owner(module, &path.root, names, pos);
                self.move_binding(module, &path.root, ids[i], names, pos)?;
            }
        }
        if !names.callback_sources.is_empty() && !places.is_empty() {
            for (&id, parameter) in ids.iter().zip(&function.parameters) {
                let mut loans = Vec::new();
                self.steps[id].ty.callback_loans(&mut loans);
                for loan in loans {
                    let Some(capture) = names.callback_sources.get(&loan.name) else {
                        continue;
                    };
                    if function.parameters.iter().zip(&places).any(|(p, input)| {
                        p.name != parameter.name
                            && (p.reference || p.mutable)
                            && input
                                .as_ref()
                                .is_some_and(|input| self.locations_overlap(capture, &input.place))
                    }) {
                        return Err(Diagnostic::new(
                            "BorrowError",
                            pos,
                            format!("overlapping borrow of {}", capture.paths[0].root),
                        ));
                    }
                }
            }
        }
        let mut sources = HashMap::new();
        if !function.return_origins.parameters().is_empty() {
            for &i in function.return_origins.parameters() {
                let parameter = &function.parameters[i];
                let mut source = places[i].as_ref().map(|a| a.place.clone());
                // Every declared origin constrains the result, even if this
                // particular call only takes a branch returning a mut input.
                if parameter.reference
                    && let Some(place) = &mut source
                {
                    for path in place.paths.iter_mut().chain(&mut place.guards) {
                        path.readonly = true;
                    }
                }
                sources.insert(parameter.name, source);
            }
        }
        let (explicit, const_args) =
            self.generic_arguments(module, function, call.types, &ids, names, pos)?;
        let block = project.inherent_block(definition);
        let mut bindings = self.infer_types(owner, function, block, &ids, explicit, pos)?;
        if function.is_indexed() {
            // Only a statically checked length may use the machine-sized
            // representation of a fixed vector's index inside this body.
            for (p, id) in function.parameters.iter().zip(&mut ids) {
                if p.ty.as_ref().is_some_and(TypeName::is_nat) && self.steps[*id].ty == Ty::Nat {
                    let length = self.nat_index(*id, pos)?;
                    *id = self.push(module, Instruction::Literal(Value::I64(length)), pos)?;
                }
            }
            bindings.insert("Nat".into(), Ty::I64);
        }
        if function.const_only
            && let Some(&first) = ids.first()
        {
            project.bind_proof_types(
                owner,
                function,
                Some(&self.steps[first].ty),
                &mut bindings,
            )?;
        }
        let mut generics = function.generics.clone();
        let mut bounds = function.bounds.clone();
        if let Some(block) = block {
            let ty = project.bound_type(owner, &block.receiver, &bindings, None, pos)?;
            bindings.insert("Self".into(), ty);
            generics.extend(&block.generics);
            bounds.extend_from_slice(&block.bounds);
        }
        let mut associated = Default::default();
        if let Some((index, _)) = method {
            let item = project.instance(index);
            associated = project.associated_types(&item, "Self", pos)?;
            if matches!(definition, FunctionId::Default(..)) {
                bindings.extend(project.trait_bindings(&item));
            } else {
                bindings.extend(item.types.clone());
            }
            bindings.extend(associated.types.clone());
        }
        // A public, abstract type parameter gets its bound from the Rust
        // signature. A helper can only inherit a bound its caller has.
        if let [(parameter, _)] = bounds.as_slice()
            && matches!(definition, FunctionId::Free(..))
            && let Some(ty) = bindings.get(*parameter)
            && let Some(symbol) = ty.parameter_name()
            && super::ordered_parameter(project, owner, function, parameter)
        {
            let entry = self.calls.is_empty()
                && self.checking_body == Some(definition)
                && symbol == *parameter;
            let forwarded =
                self.abstract_order(ty) && self.verified_call(module, pos) == Some(definition);
            if entry || forwarded {
                // This one constraint is provided by the symbolic parameter.
                // There is no concrete impl to put in the instance table.
                bounds.pop();
            }
        }
        let mut type_bounds = project.apply_bounds(
            owner,
            &generics,
            &bounds,
            &mut bindings,
            pos,
            &mut |parameter, args, bindings| {
                // Forward only the signatures promised for this argument in the
                // caller. Other parameters may instantiate to the same closure type.
                let declared = function
                    .parameters
                    .iter()
                    .zip(&ids)
                    .filter_map(|(p, id)| {
                        if !matches!(&p.ty, Some(TypeName::Named(n)) if n == parameter) {
                            return None;
                        }
                        self.calls.last()?.receivers.get(id)?.get(&[][..]).cloned()
                    })
                    .reduce(|mut shared, bounds| {
                        shared.retain(|i| bounds.contains(i));
                        shared
                    });
                self.refine_callable(
                    owner,
                    &bindings[parameter].clone(),
                    args,
                    bindings,
                    declared.as_deref(),
                    pos,
                )
            },
        )?;
        if let Some((index, _)) = method
            && let FunctionId::Override(m, i, _) = definition
        {
            let item = project.instance(index);
            let decl = &project.modules[m].file.implementations[i];
            generics.extend(&decl.generics);
            bounds.extend_from_slice(&decl.bounds);
            type_bounds.extend(item.bounds.clone());
        }
        if let Some((index, _)) = method
            && let FunctionId::Default(trait_id, _) = definition
        {
            type_bounds.insert("Self".into(), vec![index]);
            let tr = project.trait_decl(trait_id);
            generics.push("Self");
            bounds.push((
                "Self",
                crate::parser::TraitRef {
                    name: tr.name.into(),
                    arguments: tr
                        .parameters
                        .iter()
                        .map(|p| TypeName::Named(p.to_string()))
                        .collect(),
                    equalities: vec![],
                    call_signature: false,
                },
            ));
        }
        project.add_implied_bounds(owner, &generics, &bounds, &bindings, &mut type_bounds, pos)?;
        type_bounds.extend(associated.bounds);
        // A precondition may inspect an operation whose impl depends on
        // the trait arguments. Use this call's resolved evidence.
        if has_contract
            && (self.checking_body != Some(definition) || !self.calls.is_empty())
            && !(contract.is_some() && self.verified_call(module, pos) == contract)
        {
            self.preconditions(
                owner,
                module,
                function,
                &ids,
                &type_bounds,
                &bindings,
                &const_args,
                pos,
            )?;
        }
        let mut scope = super::bound_scope(&type_bounds);
        let receiver = match definition {
            FunctionId::Override(m, i, _) => {
                Some(&project.modules[m].file.implementations[i].receiver)
            }
            _ => block.map(|b| &b.receiver),
        };
        if let Some(receiver) = receiver {
            scope.insert(
                "Self".into(),
                project.receiver_bounds(owner, receiver, &scope, pos)?,
            );
        }
        let mut receivers = HashMap::new();
        let mut inputs = std::collections::HashSet::new();
        for (p, id) in function.parameters.iter().zip(&mut ids) {
            if self.steps[*id].static_text
                && !p.reference
                && !p.mutable
                && let Some(hint) = &p.ty
                && project.bound_type(owner, hint, &bindings, None, pos)? == Ty::String
            {
                *id = self.own_text(module, *id, pos)?;
            }
            // Different parameter bounds can describe the same input SSA value.
            if !type_bounds.is_empty() && !inputs.insert(*id) {
                *id = self.push(owner, Instruction::Alias(*id), pos)?;
            }
            if let Some(ty) = &p.ty {
                let bounds = project.receiver_bounds(owner, ty, &scope, pos)?;
                if !bounds.is_empty() {
                    receivers.insert(*id, bounds);
                }
            }
        }
        let mut locals = Locals {
            maps: self.call_map_scope(names),
            marker_regions: self.marker_regions(&function.marker_lifetimes, &ids),
            ..Default::default()
        };
        self.bind_const_args(owner, &mut locals, const_args, pos)?;
        if let Some((name, source)) = function.contract.implicit
            && (project.contracts.borrow().verified(owner, function)
                .is_some_and(|v| v.needs_length)
                || function.returns.as_ref().is_some_and(|ty| ty.uses_bound(name)))
        {
            let vector = function
                .parameters
                .iter()
                .position(|p| p.name == source)
                .unwrap();
            let length = self.push(
                owner,
                Instruction::Apply(Operator::Length, vec![ids[vector]]),
                pos,
            )?;
            locals.values.insert(name.into(), length);
            locals.readonly.insert(name.into());
            if function.returns.as_ref().is_some_and(|ty| ty.uses_bound(name)) {
                let n = self.known_length(ids[vector]).and_then(|n| i64::try_from(n).ok())
                    .ok_or_else(|| Diagnostic::new("ShapeError", pos,
                        "bounded result requires a statically known slice length"))?;
                locals.indices.insert(name.into(), (length, n));
            }
            // A Fin argument carries a static Nat. The call obligation has
            // already established equality to this exact slice length.
            for (p, &id) in function.parameters.iter().zip(&ids) {
                if let Some((_, TypeName::Named(bound))) = p.ty.as_ref().and_then(TypeName::bounded_parts)
                    && bound == name
                    && let Ty::Struct(record) = &self.steps[id].ty
                    && let Some(n) = record.nat_bound().and_then(|n| n.parse::<i64>().ok())
                {
                    locals.indices.insert(name.into(), (length, n));
                }
            }
        }
        if function.is_indexed() {
            for (p, &id) in function.parameters.iter().zip(&ids) {
                if p.ty.as_ref().is_some_and(TypeName::is_nat) {
                    locals
                        .indices
                        .insert(p.name.into(), (self.original_id(id), self.nat_index(id, pos)?));
                    locals.readonly.insert(p.name.into());
                }
            }
        } else {
            // A standalone bounded Nat has no machine-sized vector layout.
            // Specialize only the parameter used as a bound, never its payload.
            for (p, &id) in function.parameters.iter().zip(&ids) {
                if function.is_nat_bound(p) {
                    if p.mutable || p.reference {
                        return Err(Diagnostic::new(
                            "ShapeError",
                            pos,
                            "expected a Nat bound by value",
                        ));
                    }
                    let bound = self.static_nat_bound(id, names, pos)?;
                    locals.const_args.insert(p.name.into(), bound);
                    locals.readonly.insert(p.name.into());
                }
            }
        }
        for ((p, &id), input) in function.parameters.iter().zip(&ids).zip(&places) {
            if p.reference || p.mutable {
                self.map_parameter(
                    &mut locals,
                    p.name,
                    id,
                    input.as_ref(),
                    names,
                    (module, pos),
                )?;
            }
        }
        let mut callbacks = Vec::new();
        writes.extend(self.entry_arguments(module, &ids, names, &mut locals, pos)?);
        let mut seen_inputs = std::collections::HashSet::new();
        for (index, (p, input)) in function.parameters.iter().zip(&mut ids).enumerate() {
            if let Ty::Closure(c) = &self.steps[*input].ty {
                callbacks.push(c.clone());
            }
            let expected =
                p.ty.as_ref()
                    .map(|t| {
                        let ty = locals.with_lengths(t, pos)?;
                        project.bound_type(owner, &ty, &bindings, None, pos)
                    })
                    .transpose()?;
            if let Some(ty) = &expected
                && !p.reference
                && !p.mutable
            {
                *input = self.coerce_refinement(module, ty, *input, names, pos)?;
            }
            let id = *input;
            self.require_type(expected, id, pos, p.name)?;
            // Facts about one formal parameter must not constrain another when the
            // caller happens to pass the same SSA value twice.
            // A literal at this call site does not give a formal parameter
            // a 'static lifetime in the exported Rust function.
            let local = if let Some(sources) = function.marker_lifetimes.inputs.get(&index) {
                self.marker_conversion(module, id, locals.marker_regions[sources], pos, true)?
            } else if !seen_inputs.insert(id) && self.steps[id].ty.tensor_parts().is_none()
                || self.steps[id].static_text {
                let local = self.push(owner, Instruction::Alias(id), pos)?;
                if let Some(bounds) = receivers.get(&id).cloned() {
                    receivers.insert(local, bounds);
                }
                local
            } else {
                id
            };
            if self.const_eval && !p.mutable && super::constants::is_proof_handle(&self.steps[local].ty) {
                locals.readonly.insert(p.name.into());
            }
            locals.values.insert(p.name.into(), local);
        }
        let mut expected = function
            .returns
            .as_ref()
            .filter(|t| t.boxed_trait().is_none())
            .map(|t| {
                let ty = locals.with_lengths(t, pos)?;
                project.bound_type(owner, &ty, &bindings, None, pos)
            })
            .transpose()?;
        if function.is_async
            && function.return_origins.is_reference()
            && (expected != Some(Ty::String) || function.raises.is_some() || function.infer_raises)
        {
            return Err(Diagnostic::new(
                "TypeError",
                function.pos,
                "async fn currently supports borrowed String results without raises",
            ));
        }
        // The trait signature can name a bounded associated type even when
        // the override spells its concrete return type.
        let result_bounds = match declaration.returns.as_ref() {
            Some(TypeName::Named(n)) if n.starts_with("Self::") => {
                scope.get(n).cloned().unwrap_or_default()
            }
            _ => function
                .returns
                .as_ref()
                .map(|t| project.receiver_bounds(owner, t, &scope, pos))
                .transpose()?
                .unwrap_or_default(),
        };
        let (declared_error, own) = project.raise_contract(
            owner,
            function.raises.as_deref().unwrap_or_default(),
            &bindings,
            pos,
        )?;
        let mut own = (!own.0.is_empty()).then_some(own);
        let public = if let Some((index, _)) = method
            && let Some(set) = &declaration.raises
        {
            let mut public_types = project.trait_bindings(&project.instance(index));
            public_types.extend(associated.types);
            for (formal, actual) in declaration.generics.iter().zip(&function.generics) {
                for (key, ty) in &bindings {
                    if key == actual {
                        public_types.insert((*formal).into(), ty.clone());
                    }
                    if let Some((head, tail)) = key.split_once("::")
                        && head == *actual
                    {
                        public_types.insert(format!("{formal}::{tail}"), ty.clone());
                    }
                }
            }
            let (_, diagnostics) = project.raise_contract(
                project.instance(index).trait_id.owner,
                set,
                &public_types,
                pos,
            )?;
            (!diagnostics.0.is_empty()).then_some(diagnostics)
        } else {
            own.clone()
        };
        // A narrower implementation of a diagnostic set has the same
        // return shape as its trait (notably Iterator::next).
        let declared_error = declared_error.and_then(|(name, ty)| {
            if method.is_some()
                && declaration.raises.is_some()
                && public.is_some()
                && project.runtime_effect(&ty)
            {
                own = Some(crate::value::ErrorSet(vec![name.into()]));
                None
            } else {
                Some(ty)
            }
        });
        let result_sugar = function.infer_raises || declared_error.is_some();
        if !function.is_async
            && function.allow_panic
            && !self.panic_allowed()
            && (self.defining != Some(definition) || !self.calls.is_empty())
        {
            return Err(Diagnostic::new(
                "EffectError",
                pos,
                format!(
                    "no_panic code cannot call #[panic] function {}",
                    function.name
                ),
            ));
        }
        if function.is_async && (self.defining != Some(definition) || !self.calls.is_empty()) {
            if self.defining == Some(definition) {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "recursive async fn requires indirection",
                ));
            }
            let inputs = ids.iter().map(|&id| self.steps[id].ty.clone()).collect();
            let mut target = self.functions.register_call(
                definition,
                self.test_body,
                inputs,
                expected.clone().unwrap_or(Ty::Null),
            );
            let mut errors = target.errors.clone();
            if let Some(contract) = public {
                errors.0.extend(contract.0);
                errors.0.sort();
                errors.0.dedup();
            }
            target.output = Ty::future(
                format!("{}::{}", project.modules[owner].identity, function.name),
                target.output,
                errors,
                function.allow_panic,
            );
            target.errors = Default::default();
            let loans = function.parameters.iter().enumerate()
                .filter(|(_, p)| p.reference)
                .map(|(i, _)| (ids[i], places[i].as_ref(), true))
                .collect::<Vec<_>>();
            let future = self.push(module, Instruction::Apply(Operator::Call(target), ids), pos)?;
            if !loans.is_empty() {
                self.track_native_loans(module, future, &loans, names, pos)?;
            }
            // The pending call needs every shared argument. Its output only
            // retains the sources named in the declared return contract.
            if function.return_origins.is_reference() {
                let paths = function.return_origins.parameters().iter()
                    .filter_map(|&i| sources[function.parameters[i].name].as_ref())
                    .flat_map(|place| place.candidates())
                    .cloned().collect();
                self.future_returns.calls.insert(future, paths);
            }
            return Ok(future);
        }
        self.check_call_effects(function.name, public.as_ref(), pos)?;
        // The standard blanket IntoIterator implementation for an iterator is
        // the identity. Forward its owner instead of reading a borrowed self.
        // A user-defined conversion still executes its own body.
        if function.name == "into_iter"
            && let [input] = ids[..]
            && self.steps[input].ty.owns_resources()
            && let Some((index, slot)) = method
            && project.std_item(&["iter"], pos)? == Item::Module(owner)
            && project.std_item(&["iter", "IntoIterator", "into_iter"], pos)?
                == Item::TraitMethod(project.instance(index).trait_id, slot)
        {
            self.require_owner(input, pos, module);
            return Ok(input);
        }
        if (self.defining != Some(definition) || !self.calls.is_empty())
            && let Some(mut target) = self.functions.call(definition, self.test_body)
        {
            if self.defining.is_some()
                && function.infer_raises
                && let Ty::Enum(e) = &target.output
                && matches!(&e.0.arguments[1], Ty::Enum(error) if error.0.variants.is_empty())
            {
                // In the first pass through a recursive group no error type may be known yet.
                let error = self.type_variable();
                target.output = project.result_type(e.0.arguments[0].clone(), error, pos)?;
            }
            self.check_call_effects(function.name, Some(&target.errors), pos)?;
            let result = self.push(module, Instruction::Apply(Operator::Call(target), ids), pos)?;
            self.track_temporary(module, result, pos)?;
            return Ok(result);
        }
        #[cfg(feature = "analysis")]
        if project.hints.is_some()
            && let Some(ty) = &expected
            && self.can_use_hint_signature(definition, function, &ids, ty)
        {
            // A mut argument keeps its type but not its pre-call value.
            for (name, _, input) in &writes {
                let value = self.analysis_value(module, self.steps[*input].ty.clone(), pos);
                locals.values.insert(name.clone(), value);
            }
            self.write_arguments(module, &writes, &locals, names, pos)?;
            let result = self.analysis_value(module, ty.clone(), pos);
            self.track_temporary(module, result, pos)?;
            return Ok(result);
        }
        #[cfg(feature = "analysis")]
        if owner == 0 && let Some(hints) = &project.hints {
            hints.borrow_mut().bodies.insert(function.pos);
        }
        let allowed = own.or(public);
        let active = ActiveCall {
            test_entry: None,
            catch_index: function.infer_raises
                || declared_error
                    .as_ref()
                    .is_some_and(|ty| project.is_index_error(ty))
                || expected
                    .as_ref()
                    .is_some_and(|ty| self.returns_index_error(ty, pos)),
            can_raise: result_sugar
                || expected
                    .as_ref()
                    .is_some_and(|ty| self.is_std_result(ty, pos)),
            first_step: self.steps.len(),
            first_bound: self.ranges.len(),
            result_exits: vec![],
            returns: vec![],
            owner_depth: self.owner_depth(),
            doc_scope: false,
            function: Some(definition),
            allowed: allowed.clone(),
            callbacks,
            type_bounds,
            receivers,
            readonly: function
                .parameters
                .iter()
                .filter(|p| !p.mutable)
                .map(|p| p.name.into())
                .collect(),
        };
        let cycle = self.calls.iter().position(|f| {
            f.function == active.function
                && f.callbacks == active.callbacks
                && f.type_bounds == active.type_bounds
        });
        if function.const_only && self.const_eval {
            self.check_const_depth(module, pos)?;
            if cycle.is_some() {
                return self.recursive_const(module, definition, &ids, expected.as_ref(), pos);
            }
        }
        if let Some(start) = cycle {
            self.functions
                .discover(project, &self.calls[start..], self.test_body)?;
            // Successful discovery restarts checking with the new definitions.
            if let [input] = ids.as_slice()
                && self.steps[*input].ty == Ty::Nat
                && function.returns.as_ref().is_some_and(|ty| ty.is_nat())
            {
                return Err(Diagnostic::new(
                    "CompileError", pos,
                    format!("recursive Nat function {} requires a pure match on Nat::zero and Nat::succ(k) with recursive calls on the direct predecessor k", call.name),
                ));
            }
            return Err(Diagnostic::new(
                "CompileError",
                pos,
                format!(
                    "recursive function {} needs ordinary functions with explicit by-value scalar, byte-view or tuple signatures throughout the cycle",
                    call.name
                ),
            ));
        }
        if self.calls.len() >= 64 && !function.const_only {
            return Err(Diagnostic::new(
                "CompileError",
                pos,
                format!("recursive or deeply nested function {}", call.name),
            ));
        }
        let outer = std::mem::replace(&mut self.type_arguments, bindings);
        self.calls.push(active);
        self.enter_owner_scope();
        // Make specialized bounds local premises for arithmetic and guards
        // such as n < n + 1. Ordinary Nat inputs keep their caller origin.
        for (name, value) in &locals.const_args {
            if matches!(value, Value::Nat(_)) {
                let id = self.push(owner, Instruction::Literal(value.clone()), pos)?;
                locals.values.insert(name.clone(), id);
            }
        }
        self.bind_owners(owner, locals.values.values().copied(), pos)?;
        let start = self.steps.len();
        let outer_place = std::mem::take(&mut self.want_place);
        let result = (|| {
            #[cfg(feature = "compiler")]
            if function.is_generic() && project.cfg.planned(owner, function) {
                let (tests, miss) = crate::plan::specialize(
                    project,
                    owner,
                    function,
                    &self.type_arguments,
                    &locals.const_args,
                )?;
                return self.block(owner, tests.into_iter().chain([&miss]), &mut locals);
            }
            if let Some((last, body)) = function.body.split_last()
                && !function.return_origins.parameters().is_empty()
            {
                let prior = self.block_with_tail(owner, body.iter(), &mut locals, false)?;
                self.want_place = true;
                Ok(self
                    .block(owner, std::iter::once(last), &mut locals)?
                    .or(prior))
            } else if let Some(tail) = super::inductive::measured(project, owner, function) {
                let body = super::inductive::tail_statements(project, function, tail);
                self.block(owner, body.iter(), &mut locals)
            } else if let [input] = ids.as_slice()
                && self.steps[*input].ty == Ty::Nat
                && let Some(rec) = super::inductive::recursion(project, definition)
            {
                self.block(owner, rec.statements(project).iter(), &mut locals)
            } else if self.defining.is_none() && function.is_generic()
                && let [input] = ids.as_slice()
                && let Some(body) = super::inductive::count_loop(project, definition, &self.steps[*input].ty)
            {
                self.block(owner, body.iter(), &mut locals)
            } else {
                self.block(owner, function.body.iter(), &mut locals)
            }
        })();
        self.want_place = outer_place;
        let joined_returns = !self.calls.last().unwrap().returns.is_empty();
        let result =
            result.and_then(|out| self.join_returns(owner, out, &mut locals, &writes, pos));
        let result = result.and_then(|out| {
            let has_errors = !self.calls.last().unwrap().result_exits.is_empty();
            if !result_sugar && has_errors
                && !expected.as_ref().is_some_and(|ty| self.is_std_result(ty, function.pos))
            {
                return Err(Diagnostic::new("TypeError", function.pos, "function propagates a recoverable error; declare -> Result<T, E>, raises E, or !"));
            }
            let out = if self.blocks[self.current].end.is_some() && has_errors {
                Some(self.normal_after_exit(owner, expected.as_ref(), pos))
            } else { out };
            if result_sugar {
                let value = self.wrap_success(owner, out, &expected, declared_error, function.pos)?;
                expected = Some(self.steps[value].ty.clone());
                Ok(Some(value))
            } else if self.panic_exit() {
                Ok(Some(self.diverging_value(owner, expected.clone(), pos)))
            } else { Ok(out) }
        });
        let result = result.and_then(|out| {
            self.join_result_exits(owner, out, &mut locals, &writes, expected.as_ref(), pos)
        });
        let result = result.and_then(|out| {
            if let (Some(ty), Some(id)) = (&expected, out)
                && !function.return_origins.is_reference()
                && !self.panic_exit()
            {
                return self
                    .coerce_refinement(owner, ty, id, &locals, function.pos)
                    .map(Some);
            }
            Ok(out)
        });
        if self.panic_exit() {
            self.calls.pop();
            self.type_arguments = outer;
            self.pop_owner_scope();
            if let Some(allowed) = allowed {
                self.check_effects(start, &allowed.0, function.name)?;
            }
            return Ok(result?.expect("panic has a type"));
        }
        let return_place = if sources.is_empty() {
            Ok(None)
        } else {
            let place = result.as_ref().ok().copied().flatten().and_then(|id| {
                if joined_returns { return self.returned_references.get(&id).cloned(); }
                function
                    .body
                    .last()
                    .and_then(|stmt| self.statement_place(stmt, id, &locals))
            });
            match place {
                Some(place)
                    if place
                        .candidates()
                        .all(|p| sources.contains_key(p.root.as_str())) =>
                {
                    self.validate_place(owner, &place, &locals, pos)
                        .map(|()| Some(place))
                }
                _ => Err(Diagnostic::new(
                    "BorrowError",
                    function
                        .body
                        .last()
                        .and_then(|s| s.expression.last())
                        .map_or(function.pos, |e| e.1),
                    "reference return must originate from a declared parameter or its projections",
                )
                .in_file(&project.modules[owner].source)),
            }
        };
        if scope_body && result.is_ok() {
            writes.extend(self.close_scope(owner, &mut locals, pos)?);
        }
        self.calls.pop();
        self.type_arguments = outer;
        let result = result?;
        if let Some(allowed) = allowed {
            self.check_effects(start, &allowed.0, function.name)?;
        }
        let id = match result {
            Some(id) => id,
            None => self.push(owner, Instruction::Literal(Value::Null), pos)?,
        };
        let id = if expected == Some(Ty::String) && !function.return_origins.is_reference() {
            self.own_text(module, id, pos)?
        } else {
            id
        };
        self.check_callback_escape(&self.steps[id].ty, names, pos)?;
        if function.is_async && matches!(self.steps[id].ty, Ty::Future(_)) {
            return Err(Diagnostic::new(
                "TypeError",
                function.pos,
                "async fn returned a pending Future; await its result",
            ));
        }
        let keep = writes
            .iter()
            .map(|(name, _, _)| (name.clone(), locals.values[name]))
            .collect::<Vec<_>>();
        self.leave_owner_scope(owner, Some(id), &keep, &locals, pos)?;
        self.pop_owner_scope();
        self.require_type(expected, id, pos, call.name)?;
        let id = self.boxed_return(owner, function, id, call, &ids, names)?;
        let id = if let Some(sources) = &function.marker_lifetimes.output {
            let at = function
                .body
                .last()
                .and_then(|s| s.position())
                .unwrap_or(function.pos);
            self.marker_conversion(owner, id, locals.marker_regions[sources], at, false)?
        } else {
            id
        };
        if !function.return_origins.is_reference() {
            if self.steps[id].ty.tensor_parts().is_some()
                && function.parameters.iter().zip(&ids).any(|(p, &input)| {
                    (p.reference || p.mutable) && self.original_id(input) == self.original_id(id)
                })
            {
                return Err(Diagnostic::new("BorrowError", function.pos,
                    "cannot return a borrowed tensor by value, use .clone() or return ref"));
            }
            self.require_owner(id, pos, module);
            self.track_temporary(module, id, pos)?;
        }
        // Track the length effect on this SSA version only. The method may
        // contain branches and loops, so the final value can be a join.
        for (p, &input) in function.parameters.iter().zip(&ids) {
            if p.mutable && matches!(self.steps[input].ty, Ty::Struct(_)) && p.name != "_" {
                let output = self.original_id(locals.values[p.name]);
                if output >= start {
                    self.track_field_lengths(owner, function, p.name, input, output);
                }
            }
            let change = if p.name == "self" && p.mutable && project.is_standard(owner) {
                self.vector_update(module, pos)
            } else if p.mutable && function.contract.slices.contains_key(p.name) {
                Some(super::contracts::LengthChange::Same)
            } else {
                None
            };
            if let Some(change) = change {
                let output = self.original_id(locals.values[p.name]);
                let input = self.original_id(input);
                if output > input {
                    self.vector_lengths.insert(output, (input, change));
                }
            }
        }
        self.write_arguments(module, &writes, &locals, names, pos)?;
        self.note_map_use(module, id, names, pos);
        // A test, like a script, sees the concrete result. It has no generic
        // return contract restricting which traits are visible to the caller.
        let has_bounds = self
            .calls
            .last()
            .is_some_and(|frame| frame.test_entry.is_none())
            && result_bounds.values().any(|ids| !ids.is_empty());
        let result = if self.steps[id].borrowed_slice
            && method.is_some_and(|(index, slot)| {
                project.std_item(&["slice", "ToVec", "to_vec"], pos).ok()
                    == Some(Item::TraitMethod(project.instance(index).trait_id, slot))
            }) {
            // Scalar Vec::clone may reuse the persistent backing storage.
            // A distinct value is still required for the ownership checker.
            let copy = self.push(module, Instruction::Alias(id), pos)?;
            self.steps[copy].borrowed_slice = false;
            copy
        } else if function.return_origins.is_static() {
            let value = self.push(module, Instruction::Alias(id), pos)?;
            self.static_reference(value, names)
        } else if let Some(returned) = return_place?
            && let Some(place) = self.rebase_return(module, returned, &sources, names, pos)?
        {
            self.reference_result(module, id, place, pos)?
        } else if has_bounds {
            self.push(module, Instruction::Alias(id), pos)?
        } else {
            self.value_result(module, id, pos)?
        };
        if let Some((index, slot)) = method
            && let Some(op) = match function.name {
                "checked_add" => Some(Operator::Add),
                "checked_sub" => Some(Operator::Sub),
                "checked_mul" => Some(Operator::Mul),
                _ => None,
            }
            && project
                .std_item(&["num", "I64Arithmetic", function.name], pos)
                .ok()
                == Some(Item::TraitMethod(project.instance(index).trait_id, slot))
        {
            // Use the caller's range facts, not just the constants known to
            // the standard library's generic checked arithmetic body.
            let args = vec![locals.values["self"], locals.values["rhs"]];
            if self.proven_in_range(&Instruction::Apply(op, args), &Ty::I64) {
                let value = self.original_id(result);
                self.safe_options.insert(value);
            }
        }
        if let Some((index, slot)) = method
            && let Some((namespace, extension, success)) = match function.name {
                "is_some" => Some(("option", "OptionExt", true)),
                "is_none" => Some(("option", "OptionExt", false)),
                "is_ok" => Some(("result", "ResultExt", true)),
                "is_err" => Some(("result", "ResultExt", false)),
                _ => None,
            }
            && project
                .std_item(&[namespace, extension, function.name], pos)
                .ok()
                == Some(Item::TraitMethod(project.instance(index).trait_id, slot))
        {
            self.success_tests.insert(
                self.original_id(result),
                (self.original_id(locals.values["self"]), success),
            );
        }
        if has_bounds {
            self.calls
                .last_mut()
                .unwrap()
                .receivers
                .insert(result, result_bounds);
        }
        if function.no_alloc && ids.iter().any(|&v| matches!(self.steps[v].ty, Ty::Vector(_))) {
            for step in &mut self.steps[start..] {
                step.allocation_bound = true;
            }
        }
        Ok(result)
    }
}
