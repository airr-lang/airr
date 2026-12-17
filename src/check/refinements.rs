//! A refinement is nominal until lowering. Its single payload can
//! enter through a static proof or the success edge of an explicit check.
use super::{
    Call, Compiler, Diagnostic, Expr, Instruction, Item, Locals, Operator, Position, Terminator,
    Ty, Value,
};
use crate::parser::Refinement;
use crate::value::RecordType;

mod order;
mod search;
mod vectors;

pub(super) fn verify(
    project: &crate::modules::Project<'_>,
    record: &RecordType,
    constraint: &Refinement,
    value: &Value,
    pos: Position,
) -> Result<(), Diagnostic> {
    let tests = match (constraint, value) {
        (Refinement::Scalar(tests), _) => tests,
        (Refinement::NonEmpty, Value::Vector(_, items)) if !items.0.is_empty() => return Ok(()),
        (Refinement::Sorted { .. }, Value::Vector(_, items))
            if project.sorted_order(record)?.sorted_items(&items.0) =>
        {
            return Ok(());
        }
        _ => {
            return Err(Diagnostic::new(
                "RefinementError",
                pos,
                format!("vector does not satisfy {}", record.0.name),
            ));
        }
    };
    for test in tests {
        let holds = match (value, &test.bound) {
            (Value::I64(a), Value::I64(b)) => super::constants::compare(&test.op, a, b),
            (Value::F64(a), Value::F64(b)) => {
                super::constants::compare(&test.op, f64::from_bits(*a), f64::from_bits(*b))
            }
            _ => return Err(Diagnostic::compiler("invalid scalar refinement input")),
        }
        .expect("checked comparison");
        if !holds {
            return Err(Diagnostic::new(
                "RefinementError",
                pos,
                format!("{value} does not satisfy {}", record.0.name),
            ));
        }
    }
    Ok(())
}

impl Compiler<'_, '_> {
    pub(super) fn refined_argument(
        &self,
        item: Item,
        rest: &[(Expr<'_>, Position)],
        pos: Position,
    ) -> Option<Ty> {
        let (_, args, slot) = super::signature::enclosing_call(rest)?;
        let ty = match item {
            Item::Function(m, i) => {
                let f = &self.project.modules[m].file.functions[i];
                let param = f.parameter_for_argument(args, slot)?;
                self.project
                    .resolve_type(m, param.ty.as_ref()?, pos, None)
                    .ok()?
            }
            Item::Struct(m, i) | Item::RefinementCheck(m, i)
                if matches!(
                    self.project.modules[m].file.structs[i].refinement,
                    Some(Refinement::Scalar(_))
                ) =>
            {
                Ty::Struct(self.project.record_type(m, i, vec![], &mut vec![]).ok()?)
            }
            _ => return None,
        };
        self.project.refinement(&ty)?;
        Some(ty)
    }

    pub(super) fn refinement_input(
        &mut self,
        module: usize,
        owner: usize,
        index: usize,
        call: Call<'_>,
        ids: &[usize],
    ) -> Result<(RecordType, usize), Diagnostic> {
        if let ([value], [arg]) = (ids, call.arguments)
            && arg.label.is_none_or(|n| n == "value")
        {
            self.require_owned_slice(module, *value, call.pos)?;
            let decl = &self.project.modules[owner].file.structs[index];
            let args = self.constructor_arguments(
                module,
                call,
                &decl.parameters,
                [&decl.fields[0].1],
                ids,
            )?;
            let record = self.project.record_type(owner, index, args, &mut vec![])?;
            return Ok((record, *value));
        }
        Err(Diagnostic::new(
            "ArgumentError",
            call.pos,
            format!("{} expects one value", call.name),
        ))
    }

    // Only a projection made in this function carries evidence. A plain
    // parameter cannot acquire a stronger contract from one caller's argument.
    fn payload_owner(&self, value: usize) -> Option<&Ty> {
        let id = self.original_id(value);
        if id >= self.first_local_step()
            && let Instruction::Apply(Operator::Field(field), args) = &self.steps[id].instruction
            && field == "value"
        {
            return Some(&self.steps[args[0]].ty);
        }
        None
    }

    pub(super) fn payload_refinement(&self, value: usize) -> Option<&Refinement> {
        self.project.refinement(self.payload_owner(value)?)
    }

    pub(super) fn excludes_zero(&self, value: usize) -> bool {
        matches!(self.payload_refinement(value), Some(Refinement::Scalar(tests))
            if tests.iter().any(|test| matches!(test.bound, Value::I64(n)
                if super::constants::compare(&test.op, 0, n) == Some(false))))
    }

    pub(super) fn coerce_refinement(
        &mut self,
        module: usize,
        expected: &Ty,
        id: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let actual = &self.steps[id].ty;
        if actual == expected {
            return Ok(id);
        }
        if let Ty::Struct(record) = expected
            && self.project.refinement(expected).is_some()
        {
            self.require_owned_slice(module, id, pos)?;
            return self.refine(module, record.clone(), id, names, pos);
        }
        if let Ty::Struct(record) = actual
            && matches!(self.project.refinement(actual), Some(Refinement::Scalar(_)))
            && &record.0.fields[0].ty == expected
        {
            return self.push(
                module,
                Instruction::Apply(Operator::Field("value".into()), vec![id]),
                pos,
            );
        }
        Ok(id)
    }

    pub(super) fn guarded(
        &self,
        names: &Locals,
        expected: &Operator,
        bound: &Value,
        applies: impl Fn(usize) -> bool,
    ) -> bool {
        let mut pending = names.conditions.clone();
        let first = self.first_local_step();
        let mut visited = std::collections::HashSet::new();
        while let Some(guard) = pending.pop() {
            let guard = self.original_id(guard);
            if guard < first || !visited.insert(guard) {
                continue;
            }
            if let Some(&(left, right)) = self.conjunctions.get(&guard) {
                pending.extend([left, right]);
            } else if let Instruction::Apply(op, args) = &self.steps[guard].instruction
                && op == expected
                && self.original_id(args[1]) >= first
                && let Instruction::Literal(literal) = &self.original(args[1]).instruction
                && literal == bound
                && applies(args[0])
            {
                return true;
            }
        }
        false
    }

    pub(super) fn refine(
        &mut self,
        module: usize,
        record: RecordType,
        value: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        self.require_type(
            Some(record.0.fields[0].ty.clone()),
            value,
            pos,
            &record.0.name,
        )?;
        let ty = Ty::Struct(record.clone());
        let constraint = self.project.refinement(&ty).expect("refined record");
        let proven = self.payload_owner(value) == Some(&ty)
            || match constraint {
                Refinement::Scalar(tests) => {
                    if let Some(known) =
                        super::constants::scalar(&self.steps, self.first_local_step(), value)
                    {
                        verify(self.project, &record, constraint, &known, pos)?;
                        true
                    } else {
                        let first = self.first_local_step();
                        let origin = self.projection_origin_since(value, vec![], first);
                        tests.iter().all(|test| {
                            self.guarded(names, &test.op, &test.bound, |id| {
                                self.projection_origin_since(id, vec![], first) == origin
                            })
                        })
                    }
                }
                Refinement::NonEmpty => self.nonempty(value, names),
                Refinement::Sorted { .. } => {
                    self.sorted_vector(value, &ty, &self.project.sorted_order(&record)?)
                }
            };
        if !proven {
            let name = &record.0.name;
            return Err(Diagnostic::new(
                "RefinementError",
                pos,
                format!("cannot prove {name}, use {name}::try_from(value) for dynamic input"),
            ));
        }
        self.push(
            module,
            Instruction::Apply(Operator::Construct(record), vec![value]),
            pos,
        )
    }

    pub(super) fn require_condition(&mut self, condition: usize, reject: usize) {
        let yes = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Branch {
            condition,
            yes,
            no: reject,
        });
        self.current = yes;
    }

    pub(super) fn try_refinement(
        &mut self,
        module: usize,
        record: RecordType,
        value: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let base = record.0.fields[0].ty.clone();
        self.require_type(Some(base.clone()), value, pos, &record.0.name)?;
        let ty = Ty::Struct(record.clone());
        let reject = self.new_block();
        match self.project.refinement(&ty).expect("refined record") {
            Refinement::Scalar(tests) => {
                for test in tests {
                    let bound = self.push(module, Instruction::Literal(test.bound.clone()), pos)?;
                    let condition = self.push(
                        module,
                        Instruction::Apply(test.op.clone(), vec![value, bound]),
                        pos,
                    )?;
                    self.require_condition(condition, reject);
                }
            }
            Refinement::NonEmpty => {
                let length = self.push(
                    module,
                    Instruction::Apply(Operator::Length, vec![value]),
                    pos,
                )?;
                let zero = self.push(module, Instruction::Literal(Value::I64(0)), pos)?;
                let condition = self.push(
                    module,
                    Instruction::Apply(Operator::Gt, vec![length, zero]),
                    pos,
                )?;
                self.require_condition(condition, reject);
            }
            Refinement::Sorted { .. } => self.check_sorted(
                module,
                value,
                reject,
                &self.project.sorted_order(&record)?,
                pos,
            )?,
        }
        self.finish_refinement(module, record, value, reject, pos)
    }

    pub(super) fn finish_refinement(
        &mut self,
        module: usize,
        record: RecordType,
        value: usize,
        reject: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let ty = Ty::Struct(record.clone());
        let base = record.0.fields[0].ty.clone();
        let join = self.new_block();
        let payload = self.push(
            module,
            Instruction::Apply(Operator::Construct(record), vec![value]),
            pos,
        )?;
        let ok = self.make_result(module, vec![ty.clone(), base.clone()], 0, payload, pos)?;
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: join,
            args: vec![ok],
        });
        self.current = reject;
        let err = self.make_result(module, vec![ty, base], 1, value, pos)?;
        self.blocks[reject].end = Some(Terminator::Jump {
            to: join,
            args: vec![err],
        });
        self.current = join;
        Ok(self.parameter_like(module, ok, pos))
    }
}
