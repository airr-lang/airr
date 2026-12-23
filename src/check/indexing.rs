//! A single key dispatches through the standard traits. Vector indexing and
//! comma-separated table queries have their own lowering.
use super::{
    Argument, BorrowInput, Call, Compiler, Diagnostic, Expr, Instruction, Item, LocalReference,
    Locals, Operator, Position, Statement, TensorOp, Ty,
};
use crate::{modules::TraitId, parser::Access};

// Literal typing, loop write discovery and verification must agree on
// the vector being changed, including when the index itself has a read.
pub(super) struct ElementWrite<'a> {
    pub base: &'a str,
    pub field: Option<&'a str>,
    pub index: &'a [(Expr<'a>, Position)],
    pub site: Position,
}

impl Statement<'_> {
    pub(super) fn element_write(&self) -> Option<ElementWrite<'_>> {
        let [
            (Expr::Name(base), _),
            target @ ..,
            (Expr::Index { range: false }, site),
        ] = self.destination.as_slice()
        else {
            return None;
        };
        let (field, index) = match target {
            [(Expr::IndexBase(1), _), index @ ..] => (None, index),
            [(Expr::Field(field), _), (Expr::IndexBase(2), _), index @ ..] => (Some(*field), index),
            _ => return None,
        };
        Some(ElementWrite {
            base,
            field,
            index,
            site: *site,
        })
    }
}

impl ElementWrite<'_> {
    pub(super) fn element_type(&self, base: &Ty) -> Option<Ty> {
        let vector = match self.field {
            Some(name) => &base.fields()?.iter().find(|f| f.name == name)?.ty,
            None => base,
        };
        vector.vector_element()
    }
}

impl<'a> Compiler<'_, 'a> {
    // Keep projection and range checks off the recursive expression stack.
    pub(super) fn read_subscript(
        &mut self,
        module: usize,
        mut args: Vec<usize>,
        range: bool,
        (place, witnesses): (Option<LocalReference>, Vec<usize>),
        names: &mut Locals,
        pos: Position,
        read_place: bool,
    ) -> Result<usize, Diagnostic> {
        if self.on_device() && !range && self.steps[args[0]].ty.tensor_parts().is_some() {
            return self.push(
                module,
                Instruction::Apply(Operator::Tensor(TensorOp::SimtLoad), args),
                pos,
            );
        }
        let array = self.steps[args[0]].ty.array_parts().map(|(_, n)| n);
        if !range
            && matches!(self.steps[args[0]].ty, Ty::Vector(_))
            && self.steps[args[1]].ty == Ty::Usize
        {
            // Vector storage uses signed indices. Valid indices fit in
            // i64, and the upper half of usize maps to negative indices
            // which fail the same bounds check.
            args[1] = self.push(
                module,
                Instruction::Apply(Operator::ScalarCast(Ty::I64), vec![args[1]]),
                pos,
            )?;
        }
        if !range
            && array.is_none()
            && matches!(self.steps[args[0]].ty, Ty::Struct(_) | Ty::Enum(_))
        {
            let input = place.and_then(|p| names.borrow_input(p));
            return self.index_call(module, args, input, names, pos);
        }
        if !range
            && let Ty::Struct(record) = &self.steps[args[1]].ty
            && record.0.name == "Range"
            && let Item::Struct(owner, _) = self.project.std_item(&["ops", "Range"], pos)?
            && record.0.module == self.project.modules[owner].identity
        {
            let range = args.pop().unwrap();
            for field in ["start", "end"] {
                let (source, path) = self.field_origin(range, &[field.into()]);
                let value = if path.is_empty() {
                    source
                } else {
                    self.push(
                        module,
                        Instruction::Apply(Operator::Field(field.into()), vec![range]),
                        pos,
                    )?
                };
                args.push(value);
            }
        }
        let finite = if array.is_none()
            && !range
            && args.len() == 2
            && matches!(self.steps[args[0]].ty, Ty::Vector(_))
            && self.contract_proves(
                module,
                &Instruction::Apply(Operator::Index, args.clone()),
                pos,
            )
            && let Some(record) = match &self.steps[args[1]].ty {
                Ty::Struct(r) => Some(r),
                Ty::Nat => self.bounded_projection(args[1]),
                _ => None,
            }
            && let Some(len) = record.nat_bound().and_then(|n| n.parse::<i64>().ok())
            && let Some(index) = self.finite_subscript(module, args[1], len as usize, pos)?
        {
            let index = self.push(
                module,
                Instruction::Apply(Operator::CheckedI64, vec![index]),
                pos,
            )?;
            self.steps[index].refinement = Some(super::RefinementFact::FiniteConversion);
            args[1] = index;
            false
        } else if let Some(len) = array
            && args.len() == 2
            && !range
            && let Some(index) = self.finite_subscript(module, args[1], len, pos)?
        {
            args[1] = index;
            true
        } else {
            false
        };
        let (lo, hi) = (args[1], args.get(2).copied());
        let scalar = hi.is_some() || self.steps[lo].ty == Ty::I64 || array.is_some();
        let op = if hi.is_some() {
            Operator::Slice
        } else {
            Operator::Index
        };
        let read_only = self.steps[args[0]].ty == Ty::ByteView;
        let known = if let Some(len) = array
            && hi.is_none()
        {
            self.array_index(lo, len, names, pos)?
        } else {
            None
        };
        let guarded =
            finite || known.is_none() && self.guard_subscript(module, &args, names, pos)?;
        let result = if let Some(index) = known {
            self.push(
                module,
                Instruction::Apply(Operator::Field(index.to_string()), vec![args[0]]),
                pos,
            )?
        } else {
            self.push(module, Instruction::Apply(op, args), pos)?
        };
        // Only scalar loads and continuous ranges support the
        // unchecked lowering. A gather still uses its vector kernel.
        self.steps[result].proven_safe |= guarded && scalar;
        self.source_site(module, pos, result, None);
        if let Some(mut place) = place
            && scalar
            && !read_only
        {
            for (p, witness) in place.paths.iter_mut().zip(witnesses) {
                self.project_region(module, p, lo, hi, witness, pos)?;
            }
            if read_place {
                self.scope_access(&place, false, names, pos)?;
            }
            self.returned_references.insert(result, place);
        }
        Ok(result)
    }

    fn index_method(
        &self,
        receiver: &Ty,
        key: &Ty,
        protocol: &str,
        method: &str,
        pos: Position,
    ) -> Result<((TraitId, usize), Ty), Diagnostic> {
        let Item::TraitMethod(id, slot) = self.project.std_item(&["ops", protocol, method], pos)?
        else {
            return Err(Diagnostic::compiler("invalid index protocol"));
        };
        let matches =
            self.project
                .candidates(id, receiver, Some(std::slice::from_ref(key)), pos)?;
        let [implementation] = matches.as_slice() else {
            let reason = if matches.is_empty() {
                "must implement"
            } else {
                "has ambiguous implementations of"
            };
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("{receiver:?} {reason} {protocol}<{key:?}>"),
            ));
        };
        let output = self.project.instance(*implementation).types["Self::Output"].clone();
        Ok(((id, slot), output))
    }

    pub(super) fn index_call(
        &mut self,
        module: usize,
        ids: Vec<usize>,
        input: Option<BorrowInput>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let receiver = &self.steps[ids[0]].ty;
        if receiver.is_symbolic_shape()
            || matches!(
                receiver.tensor_parts(),
                Some((crate::value::TensorKind::View, _))
            )
        {
            let op = if receiver.is_symbolic_shape() {
                TensorOp::ShapeAxis
            } else {
                TensorOp::ViewGet
            };
            if ids.len() != 2 {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    if op == TensorOp::ShapeAxis {
                        "symbolic shapes are read-only"
                    } else {
                        "views are read-only, use layout.copy(src, mut dst, target)"
                    },
                ));
            }
            self.check_owner_argument(module, ids[0], input.as_ref(), names, pos)?;
            if let Some(input) = &input {
                self.scope_access(&input.place, false, names, pos)?;
            }
            return self.push(module, Instruction::Apply(Operator::Tensor(op), ids), pos);
        }
        let key = &self.steps[ids[1]].ty;
        let (get, output) = self.index_method(receiver, key, "Index", "index", pos)?;
        let (name, method) = if let Some(&value) = ids.get(2) {
            let (set, written) = self.index_method(receiver, key, "IndexSet", "set_index", pos)?;
            if written != output {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("IndexSet output {written:?} must match Index output {output:?}"),
                ));
            }
            self.require_type(Some(output), value, pos, "indexed value")?;
            ("set_index", set)
        } else {
            ("index", get)
        };
        if let Some(input) = &input {
            self.scope_access(&input.place, ids.len() == 3, names, pos)?;
        }
        let mut arguments = vec![Argument::default(); ids.len()];
        arguments[0].access = Access::Receiver;
        let places = [input, None, None];
        let call = Call {
            name,
            arguments: &arguments,
            places: &places[..ids.len()],
            types: &[],
            pos,
        };
        self.check_owner_arguments(module, &ids, call, names)?;
        self.dispatch(module, call, ids, Some(method), None, names)
    }

    // Keep the vector assignment path intact. For a nominal value, capture
    // the receiver before the key and the RHS, without issuing an index read.
    pub(super) fn set_index(
        &mut self,
        module: usize,
        statement: &Statement<'a>,
        names: &mut Locals,
    ) -> Result<Option<usize>, Diagnostic> {
        let Some(((_, pos), destination)) = statement.destination.split_last() else {
            return Ok(None);
        };
        let Some(base) = destination
            .iter()
            .enumerate()
            .rposition(|(i, (e, _))| matches!(e, Expr::IndexBase(len) if i == *len))
        else {
            return Ok(None);
        };
        let source = &destination[..base];
        let [(Expr::Name(root), _), fields @ ..] = source else {
            return Ok(None);
        };
        if fields
            .iter()
            .any(|(node, _)| !matches!(node, Expr::Field(_)))
        {
            return Ok(None);
        }
        if let Some(&id) = names.values.get(root) {
            let mut ty = &self.steps[id].ty;
            for (node, _) in fields {
                let Expr::Field(field) = node else {
                    unreachable!()
                };
                let Some(f) = ty
                    .fields()
                    .and_then(|fs| fs.iter().find(|f| f.name == *field))
                else {
                    return Ok(None);
                };
                ty = &f.ty;
            }
            if ty.array_parts().is_some()
                || self.project.is_refined_vector(ty)
                || !matches!(ty, Ty::Struct(_) | Ty::Enum(_))
            {
                return Ok(None);
            }
        }
        let receiver = self.expression(module, source, names)?;
        if self.steps[receiver].ty.array_parts().is_some()
            || self.project.is_refined_vector(&self.steps[receiver].ty)
            || !matches!(self.steps[receiver].ty, Ty::Struct(_) | Ty::Enum(_))
        {
            return Ok(None);
        }
        let input = self
            .expression_place(source, receiver, names)
            .and_then(|p| names.borrow_input(p))
            .ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    *pos,
                    "index assignment requires a writable binding",
                )
            })?;
        self.check_place_writable(&input.place, *pos)?;
        let key = self.value_expression(module, &destination[base + 1..], names, true, false)?;
        if self.blocks[self.current].end.is_some() {
            return Ok(Some(key));
        }
        let value = self.value_expression(module, &statement.expression, names, true, false)?;
        if self.blocks[self.current].end.is_some() {
            return Ok(Some(value));
        }
        if self.on_device() && self.steps[receiver].ty.tensor_parts().is_some() {
            self.scope_access(&input.place, true, names, *pos)?;
            return self
                .push(
                    module,
                    Instruction::Apply(
                        Operator::Tensor(TensorOp::SimtStore),
                        vec![receiver, key, value],
                    ),
                    *pos,
                )
                .map(Some);
        }
        let result =
            self.index_call(module, vec![receiver, key, value], Some(input), names, *pos)?;
        // An assignment statement discards its value. Never discard an Err.
        if self.is_std_result(&self.steps[result].ty, *pos) {
            return self.propagate_result(module, result, names, *pos).map(Some);
        }
        Ok(Some(result))
    }
}
