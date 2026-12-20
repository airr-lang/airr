use super::{
    Compiler, Diagnostic, Element, Instruction, Operator, Position, Step, Ty, Value, Values,
};

impl Step {
    pub(super) fn needs_inference(&self) -> bool {
        // A type literal itself always has type Type. Its payload can still
        // refer to the caller's unsolved type variables.
        self.ty.has_inference()
            || matches!(&self.instruction, Instruction::Literal(Value::Type(ty)) if ty.has_inference())
    }

    pub(super) fn unknown_element(&self) -> Diagnostic {
        Diagnostic::new(
            "TypeError",
            self.pos,
            "cannot infer empty vector element type; add a Vec<T> annotation",
        )
        .in_file(&self.source)
    }
}

impl Compiler<'_, '_> {
    pub(super) fn argument_type(&mut self, id: usize, pos: Position) -> Result<Ty, Diagnostic> {
        if self.steps[id].empty_group.is_some() {
            let variable = self.type_variable();
            self.require_type(Some(variable), id, pos, "tuple element")?;
        }
        Ok(self.steps[id].ty.clone())
    }

    pub(super) fn application_type(
        &mut self,
        op: &Operator,
        args: &[usize],
        pos: Position,
    ) -> Result<(Ty, Option<usize>), Diagnostic> {
        use Operator::*;
        if let Some(&first) = args.first()
            && let Ty::Hash(table) = &self.steps[first].ty
            && (matches!(op, Hash(h) if h.needs_key())
                || matches!(op, Eq | Ne | AssertEq | AssertNe))
        {
            self.project.check_hash_key(table, pos)?;
            if let Hash(h) = op && let [map, q] = args
                && h.accepts_borrowed_key()
                && self.native_key(table.key())
                && self.project.has_borrowed_projection(table.key(), &self.steps[*q].ty)
            {
                return h.result_type(&[self.steps[*map].ty.clone(), table.key().clone()])
                    .map(|ty| (ty, None)).map_err(|why| Diagnostic::new("TypeError", pos, why));
            }
            if let Some(&key) = args.get(1)
                && matches!(op, Hash(_))
                && (self.steps[key].ty.has_inference() || self.steps[key].empty_group.is_some())
            {
                self.require_type(Some(table.key().clone()), key, pos, "hash key")?;
            }
        }
        if self.on_device()
            && matches!(op, Add | Sub | Mul)
            && let &[a, b] = args
            && self.steps[a].ty == Ty::RustNumber(crate::value::RustNumber::F32)
            && self.steps[a].ty == self.steps[b].ty
        {
            return Ok((self.steps[a].ty.clone(), None));
        }
        if let (Append, &[vector, item]) | (SetElement, &[vector, _, item]) = (op, args)
            && (self.steps[vector].ty.has_inference() || self.steps[item].ty.has_inference())
            && let Some(element) = self.steps[vector].ty.vector_element()
        {
            self.require_type(Some(element), item, pos, "vector element")?;
        }
        if let (Vector, [first, rest @ ..]) = (op, args)
            && args.iter().any(|&id| self.steps[id].ty.has_inference())
        {
            for &id in rest {
                self.unify_values(*first, id, pos, "vector element")?;
            }
        }
        if matches!(op, Eq | Ne | AssertEq | AssertNe)
            && let &[a, b] = args
            && (self.steps[a].ty.has_inference() || self.steps[b].ty.has_inference())
        {
            let broadcast = if matches!(op, Eq | Ne) {
                match (
                    self.steps[a].ty.vector_element(),
                    self.steps[b].ty.vector_element(),
                ) {
                    (Some(el), None) if self.steps[b].empty_group.is_none() => Some((el, b)),
                    (None, Some(el)) if self.steps[a].empty_group.is_none() => Some((el, a)),
                    _ => None,
                }
            } else {
                None
            };
            if let Some((element, scalar)) = broadcast {
                self.require_type(Some(element), scalar, pos, "comparison")?;
            } else {
                self.unify_values(a, b, pos, "comparison")?;
            }
        }
        if let (SetRange, &[vector, _, _, replacement]) = (op, args)
            && (self.steps[vector].ty.has_inference()
                || self.steps[replacement].ty.has_inference()
                || self.steps[replacement].empty_group.is_some())
        {
            self.require_type(
                Some(self.steps[vector].ty.clone()),
                replacement,
                pos,
                "slice assignment",
            )?;
        }
        if let Some(&id) = args
            .iter()
            .find(|&&id| self.steps[id].empty_group.is_some())
        {
            let group = self.steps[id].empty_group;
            match (op, args) {
                (Append, &[vector, item]) if vector == id => {
                    let ty = &self.steps[item].ty;
                    let el = ty.element().ok_or_else(|| {
                        Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("unsupported vector element type {ty:?}"),
                        )
                    })?;
                    self.require_type(Some(Ty::Vector(el)), vector, pos, "append")?;
                }
                (Eq | Ne | AssertEq | AssertNe, &[a, b]) => {
                    self.unify_values(a, b, pos, "comparison")?;
                    if self.steps[id].empty_group.is_some() {
                        let ty = if matches!(op, Eq | Ne) {
                            Ty::Vector(Element::Bool)
                        } else {
                            Ty::Null
                        };
                        return Ok((ty, None));
                    }
                }
                // The result of either operation retains its input's pending
                // element type. Capacity and printing do not supply a type.
                (ReserveHint, &[vector, n]) if vector == id => {
                    self.require_type(Some(Ty::I64), n, pos, "capacity hint")?;
                    return Ok((Ty::Null, group));
                }
                (Print, [_]) => return Ok((Ty::Null, group)),
                (Length, [_]) => return Ok((Ty::I64, None)),
                (Indices, [_]) => return Ok((Ty::Vector(Element::I64), None)),
                (TypeOf, [_]) => return Ok((Ty::Type, None)),
                (TypeName, [_]) => return Ok((Ty::String, None)),
                _ => return Err(self.steps[id].unknown_element()),
            }
        }
        let inputs: Vec<_> = args.iter().map(|&id| self.steps[id].ty.clone()).collect();
        let kind = if matches!(op, Field(_)) {
            "FieldError"
        } else {
            "TypeError"
        };
        op.result_type(&inputs)
            .map(|ty| (ty, None))
            .map_err(|why| Diagnostic::new(kind, pos, why))
    }

    pub(super) fn add_to_empty_group(&mut self, id: usize, group: Option<usize>) {
        if let Some(group) = group {
            self.steps[id].empty_group = Some(group);
            self.empty_groups[group].push(id);
        }
    }

    pub(super) fn unify_values(
        &mut self,
        a: usize,
        b: usize,
        pos: Position,
        name: &str,
    ) -> Result<(), Diagnostic> {
        match (self.steps[a].empty_group, self.steps[b].empty_group) {
            (Some(left), Some(right)) => {
                if left != right {
                    for id in std::mem::take(&mut self.empty_groups[right]) {
                        self.add_to_empty_group(id, Some(left));
                    }
                }
                Ok(())
            }
            (Some(_), None) => self.require_type(Some(self.steps[b].ty.clone()), a, pos, name),
            _ => self.require_type(Some(self.steps[a].ty.clone()), b, pos, name),
        }
    }

    pub(super) fn require_type(
        &mut self,
        expected: Option<Ty>,
        id: usize,
        pos: Position,
        name: &str,
    ) -> Result<(), Diagnostic> {
        let expected = expected
            .map(|ty| self.resolve_inference(&ty, pos))
            .transpose()?;
        if let Some(old) = &expected
            && let (Some((_, want)), Some((_, got))) =
                (old.array_parts(), self.steps[id].ty.array_parts())
            && want != got
        {
            return Err(Diagnostic::new(
                "ShapeError",
                pos,
                format!("{name} expects {old:?}, received {:?}", self.steps[id].ty),
            ).mismatch(name, old, &self.steps[id].ty));
        }
        if let (Some(group), Some(ty)) = (self.steps[id].empty_group, &expected) {
            // These steps were created with a Null placeholder. Their first
            // type variable may arrive here, after aliases or joins were made.
            if matches!(ty, Ty::Infer(_) | Ty::InferredVector(_)) {
                let element = self.type_variable();
                let vector = Ty::vector_of(&element).unwrap();
                for id in std::mem::take(&mut self.empty_groups[group]) {
                    self.pending_types.push(id);
                    self.steps[id].ty = vector.clone();
                    self.steps[id].empty_group = None;
                }
                return self.constrain_types(ty, &vector, pos, name);
            }
            let Ty::Vector(el) = ty else {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("{name} has type {ty:?}, received an empty vector"),
                ));
            };
            if ty.has_inference() {
                self.pending_types
                    .extend_from_slice(&self.empty_groups[group]);
            }
            for id in std::mem::take(&mut self.empty_groups[group]) {
                let step = &mut self.steps[id];
                step.ty = ty.clone();
                if let Instruction::Literal(value) = &mut step.instruction {
                    *value = Value::Vector(el.clone(), Values(vec![]));
                }
                step.empty_group = None;
            }
        }
        if let Some(old) = &expected
            && (old.has_inference() || self.steps[id].ty.has_inference())
        {
            let actual = self.steps[id].ty.clone();
            return self.constrain_types(old, &actual, pos, name);
        }
        let new = &self.steps[id].ty;
        if let (Some(Ty::Struct(hint)), Ty::Struct(actual)) = (&expected, new)
            && hint.is_join_handle()
            && actual.is_join_handle()
            && matches!(&hint.0.arguments[1], Ty::Errors(e) if e.0 == ["#inferred"])
        {
            return self.constrain_types(
                &hint.0.arguments[0],
                &actual.0.arguments[0].clone(),
                pos,
                name,
            );
        }

        if let Some(old) = expected
            && &old != new
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                match (&old, new) {
                    (Ty::Struct(a), Ty::Struct(b))
                        if a.0.name == b.0.name && a.0.module != b.0.module =>
                    {
                        format!(
                            "{name} expects {}::{}, received {}::{}",
                            a.0.module, a.0.name, b.0.module, b.0.name
                        )
                    }
                    _ => format!("{name} has type {old:?}, received {new:?}"),
                },
            ).mismatch(name, &old, new));
        }
        Ok(())
    }
}
