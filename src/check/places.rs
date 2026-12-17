use super::Locals;
use super::{
    Call, Compiler, Diagnostic, Instruction, Operator, Position, Ty, bind_arguments, named_constant,
};
use crate::parser::{Access, Parameter};
use std::collections::HashMap;

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum OriginPart {
    Field(String),
    ConstantIndex(i64),
    Index(usize),
}

pub(super) type Origin = (usize, Vec<OriginPart>);

impl Call<'_> {
    pub(super) fn check_read_arguments(self) -> Result<(), Diagnostic> {
        if self.arguments.iter().any(|a| a.access == Access::Mut) {
            return Err(Diagnostic::new(
                "TypeError",
                self.pos,
                format!("{} takes read-only arguments", self.name),
            ));
        }
        Ok(())
    }
}

impl Compiler<'_, '_> {
    pub(super) fn check_writable(&self, name: &str, pos: Position) -> Result<(), Diagnostic> {
        let frame = self.calls.last().filter(|f| f.readonly.contains(name));
        if frame.is_none() && named_constant(name).is_none() {
            return Ok(());
        }
        let mut message = format!("{name} is read-only");
        if let Some(id) = frame.and_then(|f| f.function)
            && self
                .project
                .function(id)
                .1
                .parameters
                .iter()
                .any(|p| p.name == name && p.reference)
        {
            message.push_str(&format!(
                ". Use 'mut {name}' instead of 'ref {name}' to allow writes"
            ));
        }
        Err(Diagnostic::new("TypeError", pos, message))
    }

    pub(super) fn check_place_writable(
        &self,
        place: &super::LocalReference,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for p in place.candidates() {
            if p.readonly {
                if p.root.starts_with("#static:") {
                    return Err(Diagnostic::new("BorrowError", pos, "static borrow is read-only"));
                }
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{} is read-only through this reference", p.root),
                ));
            }
            if p.path.iter().any(|part| matches!(part, super::references::Projection::Element { writable: false, .. })) {
                return Err(Diagnostic::new("BorrowError", pos, "get gives read-only access. Use get_mut to write"));
            }
            if p.path
                .iter()
                .any(|p| matches!(p, super::references::Projection::BorrowedStr { .. }))
            {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "borrowed Rust str is read-only",
                ));
            }
            if p.path.iter().any(|p| {
                matches!(
                    p,
                    super::references::Projection::BoxValue {
                        writable: false,
                        ..
                    }
                )
            }) {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "as_ref() gives read-only access. Use as_mut() to write",
                ));
            }
            self.check_writable(&p.root, pos)?;
        }
        Ok(())
    }

    pub(super) fn argument_locations(
        &self,
        call: Call<'_>,
        labels: &[&str],
    ) -> Result<Vec<Option<super::BorrowInput>>, Diagnostic> {
        // Compiler-generated calls have only temporary operands.
        let locations = if call.places.is_empty() {
            vec![None; call.arguments.len()]
        } else {
            call.places.to_vec()
        };
        bind_arguments(call.name, labels, call.arguments, &locations, call.pos)
    }

    pub(super) fn require_exclusive(
        &self,
        locations: &[Option<super::BorrowInput>],
        index: usize,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let Some(input) = &locations[index] else {
            return Ok(());
        };
        let place = &input.place;
        if locations.iter().enumerate().any(|(j, other)| {
            index != j
                && other
                    .as_ref()
                    .is_some_and(|other| self.locations_overlap(place, &other.place))
        }) {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("overlapping borrow of {}", place.paths[0].root),
            ));
        }
        Ok(())
    }

    pub(super) fn mutable_arguments(
        &mut self,
        module: usize,
        call: Call<'_>,
        labels: &[&str],
        parameters: &[Parameter<'_>],
        ids: &[usize],
        names: &Locals,
    ) -> Result<Vec<(String, super::LocalReference, usize)>, Diagnostic> {
        if !parameters.iter().any(|p| p.mutable || p.reference) {
            call.check_read_arguments()?;
            return Ok(vec![]);
        }
        let args = bind_arguments(call.name, labels, call.arguments, call.arguments, call.pos)?;
        let locations = self.argument_locations(call, labels)?;
        let mut writes = Vec::new();
        for (i, (p, arg)) in parameters.iter().zip(&args).enumerate() {
            let error = |message| Diagnostic::new("TypeError", call.pos, message);
            if !p.mutable && arg.access == Access::Mut {
                return Err(error(format!("{} is a read-only parameter", labels[i])));
            }
            if !p.mutable && !p.reference {
                continue;
            }
            if p.mutable && arg.access == Access::Read {
                let mut message = format!("{} requires a mut argument", labels[i]);
                if locations[i].is_none() {
                    message.push_str(
                        ". Pass a writable binding with `mut` for write-back. \
                         For local changes only, declare a by-value parameter",
                    );
                } else {
                    message.push_str(". Write 'mut' before the argument to allow write-back");
                }
                return Err(error(message));
            }
            let Some(input) = &locations[i] else {
                if arg.access == Access::Mut {
                    return Err(error(
                        "mut requires a binding, a field or a borrowed result".into(),
                    ));
                }
                // A temporary receiver may be advanced. A ref parameter borrows
                // a temporary read-only for the duration of this call.
                continue;
            };
            let place = &input.place;
            self.validate_place(module, place, names, call.pos)?;
            if !self.current_argument(input, names) {
                return Err(error(format!(
                    "{} changed during argument evaluation or is not a local binding",
                    place.paths[0].root
                )));
            }
            if !p.mutable {
                continue;
            }
            if self.steps[ids[i]].receiver_view {
                return Err(Diagnostic::new("BorrowError", call.pos,
                    "the native view is read-only. Call .clone() before writing"));
            }
            self.check_place_writable(place, call.pos)?;
            self.require_exclusive(&locations, i, call.pos)?;
            self.check_exclusive_map_args(module, ids, i, input, names, call.pos);
            if p.name != "_" {
                writes.push((p.name.into(), place.clone(), ids[i]));
            }
        }
        Ok(writes)
    }

    // Arguments are evaluated in source order. A later expression can rebuild
    // a record after changing a sibling of the field borrowed by an earlier one.
    pub(super) fn field_origin(&self, value: usize, fields: &[String]) -> Origin {
        self.projection_origin(
            value,
            fields.iter().cloned().map(OriginPart::Field).collect(),
        )
    }

    fn index_part(&self, id: usize) -> OriginPart {
        let id = self.original_id(id);
        match self.steps[id].instruction {
            Instruction::Literal(super::Value::I64(i)) => OriginPart::ConstantIndex(i),
            _ => OriginPart::Index(id),
        }
    }

    pub(super) fn projection_origin(&self, value: usize, path: Vec<OriginPart>) -> Origin {
        self.projection_origin_since(value, path, 0)
    }

    pub(super) fn projection_origin_since(
        &self,
        mut value: usize,
        mut path: Vec<OriginPart>,
        first: usize,
    ) -> Origin {
        path.reverse();
        while value >= first {
            match &self.steps[value].instruction {
                Instruction::Alias(input) => value = *input,
                Instruction::Apply(Operator::Field(field), args) => {
                    path.push(OriginPart::Field(field.clone()));
                    value = args[0];
                }
                Instruction::Apply(Operator::Construct(record), args)
                    if let Some(OriginPart::Field(name)) = path.last() =>
                {
                    let index = record
                        .0
                        .fields
                        .iter()
                        .position(|f| &f.name == name)
                        .expect("checked field");
                    path.pop();
                    value = args[index];
                }
                Instruction::Apply(Operator::Index, args)
                    if self.steps[args[1]].ty == Ty::I64
                        && matches!(&self.steps[args[0]].ty, Ty::Vector(el) if el.is_aggregate()) =>
                {
                    path.push(self.index_part(args[1]));
                    value = args[0];
                }
                Instruction::Apply(Operator::SetElement, args)
                    if let Some(part @ (OriginPart::ConstantIndex(_) | OriginPart::Index(_))) =
                        path.last() =>
                {
                    let written = self.index_part(args[1]);
                    if part == &written {
                        path.pop();
                        value = args[2];
                    } else if matches!(
                        (part, written),
                        (OriginPart::ConstantIndex(_), OriginPart::ConstantIndex(_))
                    ) {
                        value = args[0];
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        path.reverse();
        (value, path)
    }

    pub(super) fn same_projection(
        &self,
        origin: Origin,
        expected: &Origin,
        known: &mut HashMap<Origin, bool>,
    ) -> bool {
        if &origin == expected {
            return true;
        }
        let step = &self.steps[origin.0];
        let Instruction::BlockArgument(slot) = step.instruction else {
            return false;
        };
        if let Some(result) = known.get(&origin) {
            return *result;
        }
        // A join can carry a rebuilt record whose borrowed field is unchanged
        // on every incoming edge. Cyclic or unfinished edges are inconclusive.
        if self.loops.iter().any(|l| l.header == step.block) {
            return false;
        }
        known.insert(origin.clone(), false);
        let mut edges = self
            .blocks
            .iter()
            .filter_map(|b| match &b.end {
                Some(super::Terminator::Jump { to, args }) if *to == step.block => {
                    args.get(slot).copied()
                }
                _ => None,
            })
            .peekable();
        let same = edges.peek().is_some()
            && edges.all(|v| {
                self.same_projection(self.projection_origin(v, origin.1.clone()), expected, known)
            });
        known.insert(origin, same);
        same
    }

    pub(super) fn write_arguments(
        &mut self,
        module: usize,
        writes: &[(String, super::LocalReference, usize)],
        locals: &Locals,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for (parameter, place, initial) in writes {
            let value = locals.values[parameter];
            // Reading or forwarding a borrow does not replace its caller's storage.
            if value != *initial {
                self.check_callback_escape(&self.steps[value].ty, names, pos)?;
                self.write_reference(module, place, value, names, pos)?;
            }
        }
        Ok(())
    }

    pub(super) fn write_root(
        &mut self,
        name: &str,
        root: usize,
        next: usize,
        names: &mut Locals,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        self.unify_values(root, next, pos, name)?;
        if let Some(frame) = self.calls.last_mut()
            && let Some(bounds) = frame.receivers.get(&root).cloned()
        {
            frame.receivers.insert(next, bounds);
        }
        names.values.insert(name.into(), next);
        Ok(())
    }

    pub(super) fn replace_field(
        &mut self,
        module: usize,
        root: usize,
        path: &[String],
        value: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let Some((name, tail)) = path.split_first() else {
            return Ok(value);
        };
        let ty = self.steps[root].ty.clone();
        self.project.check_field(module, &ty, name, pos)?;
        if self.project.proof_record(&ty).is_some() {
            return Err(Diagnostic::new(
                "ProofError",
                pos,
                format!("changing {name} requires a new proof, replace the whole record"),
            ));
        }
        let Ty::Struct(record) = &ty else {
            return Err(Diagnostic::new(
                "FieldError",
                pos,
                format!("{ty:?} has no field {name}"),
            ));
        };
        if record.rust_path().is_some() {
            return Err(Diagnostic::new(
                "BorrowError",
                pos,
                "the native borrowed field is read-only",
            ));
        }
        if !record.0.fields.iter().any(|f| &f.name == name) {
            return Err(Diagnostic::new(
                "FieldError",
                pos,
                format!("{ty:?} has no field {name}"),
            ));
        }
        if self.project.refinement(&ty).is_some() {
            return self
                .refine(module, record.clone(), value, names, pos)
                .map_err(|mut error| {
                    error
                        .message
                        .push_str(" when replacing the refined payload");
                    error
                });
        }
        let mut fields = Vec::with_capacity(record.0.fields.len());
        for f in &record.0.fields {
            let id = if &f.name == name && tail.is_empty() {
                self.require_type(Some(f.ty.clone()), value, pos, name)?;
                value
            } else {
                let old = self.push(
                    module,
                    Instruction::Apply(Operator::Field(f.name.clone()), vec![root]),
                    pos,
                )?;
                if &f.name == name {
                    self.replace_field(module, old, tail, value, names, pos)?
                } else {
                    // Rebuilding a writable record preserves the other slots in
                    // the same owner. No user expression can take this projection.
                    if f.ty.owns_resources() {
                        self.own_capture(old);
                    }
                    old
                }
            };
            fields.push(id);
        }
        self.push(
            module,
            Instruction::Apply(Operator::Construct(record.clone()), fields),
            pos,
        )
    }
}
