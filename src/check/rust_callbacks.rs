//! Check closure arguments against the Rust method that invokes them.
use super::{Call, Compiler, Diagnostic, Instruction, Position, Ty, bind_arguments};
use crate::{
    rust_crates::{RustFunction, RustType, Signature},
    value::{ErrorSet, RecordType},
};
use std::{collections::HashSet, rc::Rc};

impl Compiler<'_, '_> {
    pub(super) fn is_callback_argument(tail: &[(super::Expr<'_>, Position)]) -> bool {
        use super::Expr;
        if !matches!(tail.get(1), Some((Expr::ArgumentValue(1), _))) {
            return false;
        }
        super::signature::enclosing_call(&tail[1..]).is_some()
    }

    pub(super) fn bound_callback(
        &self,
        value: usize,
        names: &super::Locals,
        pos: Position,
    ) -> Result<Option<super::references::BorrowingClosure>, Diagnostic> {
        let Ty::Closure(c) = &self.steps[value].ty else {
            return Ok(None);
        };
        if c.0.loans.is_empty() {
            return Ok(None);
        }
        let registry = self.project.closures.borrow();
        let (body, _) = &registry[&(c.0.module.clone(), c.0.code.clone())];
        let tail = &body.parameters[body.parameters.len() - c.0.loans.len()..];
        let mut captures = Vec::new();
        for (param, loan) in tail.iter().zip(&c.0.loans) {
            let place = names.callback_sources.get(&loan.name).ok_or_else(|| {
                Diagnostic::new("BorrowError", pos, "callback outlived its captured storage")
            })?;
            captures.push((param.name.to_owned(), place.clone(), loan.ty.clone()));
        }
        Ok(Some(super::references::BorrowingClosure {
            value,
            captures,
        }))
    }

    pub(super) fn check_callback_escape(
        &self,
        ty: &Ty,
        caller: &super::Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let mut loans = Vec::new();
        ty.callback_loans(&mut loans);
        if loans
            .iter()
            .any(|loan| !caller.callback_sources.contains_key(&loan.name))
        {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "callback would outlive its captured storage",
            ));
        }
        Ok(())
    }

    pub(super) fn forward_callback_sources(
        &mut self,
        module: usize,
        ids: &[usize],
        names: &super::Locals,
        locals: &mut super::Locals,
        pos: Position,
    ) -> Result<Vec<(String, super::LocalReference, usize)>, Diagnostic> {
        if names.callback_sources.is_empty() {
            return Ok(vec![]);
        }
        let mut loans = Vec::new();
        for &id in ids {
            self.steps[id].ty.callback_loans(&mut loans);
        }
        let mut writes = Vec::new();
        for loan in loans {
            if locals.callback_sources.contains_key(&loan.name) {
                continue;
            }
            let mut place = names
                .callback_sources
                .get(&loan.name)
                .cloned()
                .ok_or_else(|| {
                    Diagnostic::new("BorrowError", pos, "callback outlived its captured storage")
                })?;
            self.validate_place(module, &place, names, pos)?;
            for path in place.paths.iter_mut().chain(&mut place.guards) {
                let key = format!("#outer:{}", path.root);
                let root = *names.values.get(&path.root).ok_or_else(|| {
                    Diagnostic::new("BorrowError", pos, "callback source is out of scope")
                })?;
                if locals.values.insert(key.clone(), root).is_none() {
                    writes.push((
                        key.clone(),
                        super::LocalReference::binding(&path.root),
                        root,
                    ));
                }
                path.root = key;
            }
            locals.callback_sources.insert(loan.name, place);
        }
        Ok(writes)
    }

    pub(super) fn native_callable(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        mut function: Rc<RustFunction>,
        cb: crate::rust_crates::Callback,
        names: &mut super::Locals,
    ) -> Result<usize, Diagnostic> {
        use crate::parser::Access;
        let pos = call.pos;
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "the callable type is inferred",
            ));
        }
        let sig = function.signature.as_ref().unwrap();
        let labels: Vec<_> = sig.inputs.iter().map(|(name, _)| name.as_str()).collect();
        let mut ids = bind_arguments(call.name, &labels, call.arguments, ids, pos)?;
        let mut locations = self.argument_locations(call, &labels)?;
        let mut sig = sig.clone();
        let closure = self.steps[ids[cb.slot]].ty.clone();
        if !matches!(&closure, Ty::Closure(_)) {
            return Err(Diagnostic::new("TypeError", pos, format!("expected a callable argument, received {closure:?}")));
        }
        let borrowing = self.bound_callback(ids[cb.slot], names, pos)?;
        let captures = borrowing.map(|c| c.captures).unwrap_or_default();
        if cb.permission == crate::rust_crates::Permission::Fn && !captures.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "Fn cannot write a captured binding. This closure requires FnMut or FnOnce",
            ));
        }
        let once = cb.permission == crate::rust_crates::Permission::FnOnce;
        if let Ty::Closure(layout) = &closure {
            for field in &layout.0.captures {
                if field.ty.owns_resources() && !once {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "a callback that owns a resource requires FnOnce",
                    ));
                }
                if field.ty.owns_resources()
                    && !matches!(&field.ty, Ty::RustObject(_))
                    && !matches!(&field.ty, Ty::Struct(s) if s.is_native_handle())
                {
                    return Err(Diagnostic::new(
                        "AbiError",
                        pos,
                        "FnOnce resource captures require a native owned handle",
                    ));
                }
                if !field.ty.owns_resources()
                    && !matches!(
                        field.ty,
                        Ty::I64
                            | Ty::Usize
                            | Ty::U8
                            | Ty::Bool
                            | Ty::Char
                            | Ty::F64
                            | Ty::RustNumber(_)
                            | Ty::Null
                    )
                {
                    return Err(Diagnostic::new(
                        "AbiError",
                        pos,
                        "native callbacks require scalar or transferred resource captures",
                    ));
                }
            }
        }
        self.require_owner(ids[cb.slot], pos, module);
        for (i, ((name, ty), &id)) in sig.inputs.iter().zip(&ids).enumerate() {
            if i != cb.slot {
                self.require_type(Some(ty.airr(self.project, pos)?), id, pos, name)?;
            }
        }
        let mut params: Vec<_> = cb
            .inputs
            .iter()
            .cloned()
            .map(|ty| (ty, Access::Read))
            .collect();
        for (name, place, ty) in &captures {
            if !matches!(
                ty,
                Ty::I64 | Ty::Usize | Ty::U8 | Ty::Char | Ty::Bool | Ty::F64 | Ty::RustNumber(_)
            ) {
                return Err(Diagnostic::new(
                    "AbiError",
                    pos,
                    "native writable callback captures currently require a scalar",
                ));
            }
            self.scope_access(place, true, names, pos)?;
            let id = self.read_reference(module, place, names, pos)?;
            self.require_type(Some(ty.clone()), id, pos, name)?;
            locations.push(names.borrow_input(place.clone()));
            ids.push(id);
            params.push((ty.clone(), Access::Mut));
            sig.inputs.push((
                name.clone(),
                RustType::Mutable(Box::new(RustType::Scalar(ty.clone()))),
            ));
        }
        for i in locations.len() - captures.len()..locations.len() {
            self.require_exclusive(&locations, i, pos)?;
        }
        sig.inputs[cb.slot].1 = RustType::Scalar(closure.clone());
        let (worker, out, errors) = self.checked_callback(module, closure, &params, pos, false)?;
        if out != cb.output {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("callback returns {out:?}, expected {:?}", cb.output),
            ));
        }
        if !errors.0.is_empty() {
            return Err(Diagnostic::new(
                "EffectError",
                pos,
                format!("Rust callback has no error return for {:?}", errors.0),
            ));
        }
        if !captures.is_empty()
            && self.workers[worker].frames().any(|frame| {
                frame.has_panic()
                    || frame.steps.iter().any(|step| {
                        !step.analysis_only
                            && match &step.instruction {
                                Instruction::RustCall(f, _) => {
                                    f.call_effects().no_panic
                                        != crate::rust_crates::Guarantee::Verified
                                }
                                Instruction::Apply(super::Operator::Unwrap, _) => true,
                                _ => false,
                            }
                    })
            })
        {
            return Err(Diagnostic::new(
                "EffectError",
                pos,
                "a native callback writing captured state must be no_panic",
            ));
        }
        let f = Rc::make_mut(&mut function);
        f.callback = Some((worker, errors));
        f.signature = Ok(sig);
        let value = self.push(module, Instruction::RustCall(function, ids), pos)?;
        if captures.is_empty() {
            return Ok(value);
        }
        self.rust_writebacks(
            module,
            value,
            captures.iter().map(|(_, p, _)| p),
            names,
            pos,
        )
    }

    pub(super) fn native_map(
        &mut self,
        module: usize,
        call: super::Call<'_>,
        ids: &[usize],
        mut function: Rc<RustFunction>,
        mapping: crate::rust_crates::RustMap,
        names: &mut super::Locals,
    ) -> Result<usize, Diagnostic> {
        use crate::rust_crates::RustMap;
        let pos = call.pos;
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "the native map infers its output from the callback",
            ));
        }
        let label = if mapping == RustMap::Option {
            "f"
        } else {
            "op"
        };
        let ids = super::bind_arguments(call.name, &["self", label], call.arguments, ids, pos)?;
        let receiver = self.steps[ids[0]].ty.clone();
        let closure = self.steps[ids[1]].ty.clone();
        if !matches!(&closure, Ty::Closure(_)) {
            return Err(Diagnostic::new("TypeError", pos, format!("expected a callable argument, received {closure:?}")));
        }
        let wrong_receiver = || {
            Diagnostic::new(
                "TypeError",
                pos,
                format!("invalid {receiver:?} receiver for {}", function.display),
            )
        };
        let item = match mapping {
            RustMap::Option => {
                let Ty::Enum(e) = &receiver else {
                    return Err(wrong_receiver());
                };
                let [t] = e.0.arguments.as_slice() else {
                    return Err(wrong_receiver());
                };
                if self.option_of(t.clone(), pos)? != *e {
                    return Err(wrong_receiver());
                }
                t
            }
            RustMap::Result | RustMap::Error => {
                let (t, e) = self
                    .project
                    .result_items(&receiver, pos)
                    .ok_or_else(wrong_receiver)?;
                if mapping == RustMap::Error { e } else { t }
            }
        };
        if let Some(callback) = self.bound_callback(ids[1], names, pos)? {
            return self.map_borrowing_callback(module, ids[0], &callback, mapping, names, pos);
        }
        let params = [(item.clone(), crate::parser::Access::Read)];
        let (worker, out, errors) =
            self.checked_callback(module, closure.clone(), &params, pos, false)?;
        let output = match mapping {
            RustMap::Option => Ty::Enum(self.option_of(out, pos)?),
            RustMap::Result | RustMap::Error => {
                let (t, e) = self.project.result_items(&receiver, pos).unwrap();
                if mapping == RustMap::Error {
                    self.project.result_type(t.clone(), out, pos)?
                } else {
                    self.project.result_type(out, e.clone(), pos)?
                }
            }
        };
        for &id in &ids {
            self.require_owner(id, pos, module);
        }
        let f = Rc::make_mut(&mut function);
        f.callback = Some((worker, errors));
        f.signature = Ok(Signature::concrete(
            vec![
                ("self".into(), RustType::Scalar(receiver)),
                (label.into(), RustType::Scalar(closure)),
            ],
            RustType::Scalar(output),
        ));
        self.push(module, Instruction::RustCall(function, ids), pos)
    }
}

impl Compiler<'_, '_> {
    fn map_borrowing_callback(
        &mut self,
        module: usize,
        receiver: usize,
        closure: &super::references::BorrowingClosure,
        mapping: crate::rust_crates::RustMap,
        names: &mut super::Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        use super::{Operator, Terminator, Value};
        use crate::rust_crates::RustMap;
        self.require_owner(receiver, pos, module);
        let selected = usize::from(mapping == RustMap::Error);
        let tag = self.push(
            module,
            Instruction::Apply(Operator::Discriminant, vec![receiver]),
            pos,
        )?;
        let expected = self.push(
            module,
            Instruction::Literal(Value::I64(selected as i64)),
            pos,
        )?;
        let matches = self.push(
            module,
            Instruction::Apply(Operator::Eq, vec![tag, expected]),
            pos,
        )?;
        let yes = self.new_block();
        let no = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Branch {
            condition: matches,
            yes,
            no,
        });
        self.current = yes;
        let arg = self.push(
            module,
            Instruction::Apply(Operator::Payload(selected, 0), vec![receiver]),
            pos,
        )?;
        self.transfer_pattern_field(receiver, arg);
        let mut changed = names.clone();
        let result = self.call_borrowing_closure(
            module,
            closure,
            Call {
                name: "map",
                pos,
                arguments: &[crate::parser::Argument::default()],
                places: &[None],
                types: &[],
            },
            vec![arg],
            &mut changed,
        )?;
        let out = self.steps[result].ty.clone();
        let layout = match mapping {
            RustMap::Option => self.option_of(out, pos)?,
            RustMap::Result | RustMap::Error => {
                let (t, e) = self
                    .project
                    .result_items(&self.steps[receiver].ty, pos)
                    .unwrap();
                let ty = if selected == 0 {
                    self.project.result_type(out, e.clone(), pos)?
                } else {
                    self.project.result_type(t.clone(), out, pos)?
                };
                let Ty::Enum(layout) = ty else { unreachable!() };
                layout
            }
        };
        let success = self.push(
            module,
            Instruction::Apply(Operator::Variant(layout.clone(), selected), vec![result]),
            pos,
        )?;
        let yes_end = self.current;
        self.current = no;
        let other = 1 - selected;
        let mut fields = Vec::new();
        if mapping != RustMap::Option {
            let payload = self.push(
                module,
                Instruction::Apply(Operator::Payload(other, 0), vec![receiver]),
                pos,
            )?;
            self.transfer_pattern_field(receiver, payload);
            fields.push(payload);
        }
        let skipped = self.push(
            module,
            Instruction::Apply(Operator::Variant(layout, other), fields),
            pos,
        )?;
        if self.blocks[yes_end].end.is_some() {
            return Ok(skipped);
        }
        let join = self.new_block();
        self.current = join;
        let output = self.parameter_like(module, success, pos);
        let mut taken = vec![success];
        let mut absent = vec![skipped];
        let changed_roots: std::collections::BTreeMap<_, _> = changed
            .values
            .into_iter()
            .filter(|(k, id)| names.values.get(k).is_some_and(|old| old != id))
            .collect();
        for (k, id) in changed_roots {
            taken.push(id);
            let merged = self.parameter_like(module, id, pos);
            absent.push(names.values.insert(k, merged).unwrap());
        }
        self.blocks[yes_end].end = Some(Terminator::Jump {
            to: join,
            args: taken,
        });
        self.blocks[no].end = Some(Terminator::Jump {
            to: join,
            args: absent,
        });
        Ok(output)
    }

    pub(super) fn native_thread(
        &mut self,
        module: usize,
        call: Call<'_>,
        ids: &[usize],
        mut function: std::rc::Rc<crate::rust_crates::RustFunction>,
        op: crate::rust_crates::RustThread,
    ) -> Result<usize, Diagnostic> {
        use crate::rust_crates::RustThread;
        let pos = call.pos;
        call.check_read_arguments()?;
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "the native thread infers its result type",
            ));
        }
        let label = if op == RustThread::Spawn { "f" } else { "self" };
        let arg = bind_arguments(call.name, &[label], call.arguments, ids, pos)?[0];
        let input = self.steps[arg].ty.clone();
        let f = std::rc::Rc::make_mut(&mut function);
        let output = if op == RustThread::Spawn {
            self.check_send(&input, &mut HashSet::new(), pos)?;
            native_thread_value(&input, pos)?;
            let (index, output, errors) = self.worker_callback(module, input.clone(), &[], pos)?;
            native_thread_value(&output, pos)?;
            self.require_owner(arg, pos, module);
            f.callback = Some((index, ErrorSet::default()));
            Ty::Struct(RecordType::native_join_handle(output, errors))
        } else {
            let Ty::Struct(s) = &input else {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "expected a native Rust JoinHandle",
                ));
            };
            if !s.is_native_join_handle() {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "expected a native Rust JoinHandle",
                ));
            }
            match op {
                RustThread::Join => {
                    self.require_owner(arg, pos, module);
                    self.project.result_type(
                        s.0.arguments[0].clone(),
                        Ty::RustObject(crate::value::RustObject::PanicPayload),
                        pos,
                    )?
                }
                RustThread::IsFinished => Ty::Bool,
                RustThread::Thread => Ty::RustObject(crate::value::RustObject::Thread),
                RustThread::Spawn => unreachable!(),
            }
        };
        f.signature = Ok(Signature::concrete(
            vec![(label.into(), RustType::Scalar(input))],
            RustType::Scalar(output),
        ));
        self.push(module, Instruction::RustCall(function, vec![arg]), pos)
    }
}

/// Only independently owned values with a known wire representation can
/// cross the unscoped thread boundary.
fn native_thread_value(ty: &Ty, pos: Position) -> Result<(), Diagnostic> {
    match ty {
        Ty::U8
        | Ty::I64
        | Ty::Usize
        | Ty::RustNumber(_)
        | Ty::Char
        | Ty::Bool
        | Ty::F64
        | Ty::Null
        | Ty::String
        | Ty::ByteView => Ok(()),
        Ty::Vector(e) => native_thread_value(&e.ty(), pos),
        Ty::Closure(c) => {
            c.0.captures
                .iter()
                .try_for_each(|f| native_thread_value(&f.ty, pos))
        }
        Ty::Struct(s) if s.is_native_handle() => Ok(()),
        Ty::Struct(s) if s.is_tuple() => {
            s.0.fields
                .iter()
                .try_for_each(|f| native_thread_value(&f.ty, pos))
        }
        _ => Err(Diagnostic::new(
            "AbiError",
            pos,
            format!("cannot transfer {ty:?} to or from a native Rust thread"),
        )),
    }
}
