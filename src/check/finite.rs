//! A bounded Nat keeps its full precision. Only a subscript on a matching
//! fixed layout needs a machine index.
use super::{
    Call, Compiler, Diagnostic, Instruction, Locals, Operator, Position, Terminator, Ty, Value,
    bind_arguments, constants,
};
use crate::value::{NatOp, RecordType};
use num_bigint::BigUint;

impl Compiler<'_, '_> {
    pub(super) fn static_nat_bound(
        &self,
        id: usize,
        names: &Locals,
        pos: Position,
    ) -> Result<Value, Diagnostic> {
        if let Some(n @ Value::Nat(_)) = constants::scalar(&self.steps, self.first_local_step(), id)
        {
            return Ok(n);
        }
        if let Some((_, n)) = names
            .indices
            .values()
            .find(|(key, _)| *key == self.original_id(id))
        {
            return Ok(Value::Nat(n.to_string().into()));
        }
        Err(Diagnostic::new(
            "ShapeError",
            pos,
            "expected a statically known Nat bound",
        ))
    }

    pub(super) fn construct_finite(
        &mut self,
        module: usize,
        (owner, index): (usize, usize),
        call: Call<'_>,
        ids: &[usize],
        names: &Locals,
        checked: bool,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let project = self.project;
        project.check_public_fields(module, owner, index, None, pos)?;
        let decl = &project.modules[owner].file.structs[index];
        let params = [decl.nat_bound().unwrap(), &decl.fields[0].0];
        if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "expected a Nat bound and value",
            ));
        }
        let args = bind_arguments(call.name, &params, call.arguments, ids, pos)?;
        let (bound, value) = (args[0], args[1]);
        let first = self.first_local_step();
        let convert = Operator::Nat(NatOp::FromIndex);
        let verified = !checked && self.verified_operator(module, pos, &convert);
        let limit = if verified
            && let Instruction::Apply(Operator::Add, args) = &self.original(bound).instruction
            && let Some(Value::I64(offset)) = constants::scalar(&self.steps, first, args[1])
            && let Some((_, n)) = names
                .indices
                .values()
                .find(|(key, _)| *key == self.original_id(args[0]))
        {
            let n = n
                .checked_add(offset)
                .filter(|n| *n >= 0)
                .ok_or_else(|| Diagnostic::new("ShapeError", pos, "invalid index bound"))?;
            Value::Nat(n.to_string().into())
        } else {
            self.static_nat_bound(bound, names, pos)?
        };
        let Value::Nat(digits) = &limit else {
            unreachable!()
        };
        let n: BigUint = digits.as_str().parse().expect("checked Nat");
        let record = project.record_type(
            owner,
            index,
            vec![RecordType::nat_argument(&n)],
            &mut vec![],
        )?;
        if verified && self.steps[value].ty == Ty::I64 {
            let nat = self.push(module, Instruction::Apply(convert, vec![value]), pos)?;
            return self.push(
                module,
                Instruction::Apply(Operator::Construct(record), vec![nat]),
                pos,
            );
        }
        self.require_type(Some(Ty::Nat), value, pos, "bounded value")?;
        let op = Operator::Nat(NatOp::Lt);
        if checked {
            let bound = self.push(module, Instruction::Literal(limit), pos)?;
            let condition = self.push(module, Instruction::Apply(op, vec![value, bound]), pos)?;
            let reject = self.new_block();
            self.require_condition(condition, reject);
            return self.finish_refinement(module, record, value, reject, pos);
        }
        if let Some(Value::Nat(x)) = constants::scalar(&self.steps, first, value) {
            if x.as_str().parse::<BigUint>().expect("checked Nat") >= n {
                return Err(Diagnostic::new(
                    "ProofError",
                    pos,
                    format!("{} is outside {}({n})", x.as_str(), decl.name),
                ));
            }
        } else if self.bounded_projection(value) != Some(&record)
            && !self.guarded(names, &op, &limit, |id| {
                self.projection_origin_since(id, vec![], first)
                    == self.projection_origin_since(value, vec![], first)
            })
        {
            let name = decl.name;
            return Err(Diagnostic::new(
                "ProofError",
                pos,
                format!("cannot prove value < {n}, use {name}::try_from({n}, value)"),
            ));
        }
        self.push(
            module,
            Instruction::Apply(Operator::Construct(record), vec![value]),
            pos,
        )
    }

    // A caller's projection passed as an ordinary Nat does not strengthen
    // the callee's parameter. A local projection retains its exact owner.
    pub(super) fn bounded_projection(&self, id: usize) -> Option<&RecordType> {
        let id = self.original_id(id);
        if id >= self.first_local_step()
            && let Instruction::Apply(Operator::Field(field), args) = &self.steps[id].instruction
            && let Ty::Struct(record) = &self.steps[args[0]].ty
            && record.nat_bound().is_some()
            && field == &record.0.fields[0].name
        {
            return Some(record);
        }
        None
    }

    pub(super) fn finite_subscript(
        &mut self,
        module: usize,
        index: usize,
        len: usize,
        pos: Position,
    ) -> Result<Option<usize>, Diagnostic> {
        let (record, project) = match &self.steps[index].ty {
            Ty::Struct(record) if record.nat_bound().is_some() => (record, true),
            Ty::Nat if let Some(record) = self.bounded_projection(index) => (record, false),
            _ => return Ok(None),
        };
        // Equality to the layout length proves n <= usize::MAX. Do not
        // narrow the bound, or let a huge bound alias a short vector.
        if record.nat_bound().unwrap() != len.to_string() {
            return Err(Diagnostic::new(
                "ShapeError",
                pos,
                format!(
                    "{}({}) does not match length {len}",
                    record.0.name,
                    record.nat_bound().unwrap()
                ),
            ));
        }
        let value = if project {
            let field = record.0.fields[0].name.clone();
            self.project
                .check_field(module, &self.steps[index].ty, &field, pos)?;
            self.push(
                module,
                Instruction::Apply(Operator::Field(field), vec![index]),
                pos,
            )?
        } else {
            index
        };
        self.push(
            module,
            Instruction::Apply(Operator::Nat(NatOp::ToIndex), vec![value]),
            pos,
        )
        .map(Some)
    }

    pub(super) fn add_mod(
        &mut self,
        module: usize,
        lhs: usize,
        call: Call<'_>,
        ids: &[usize],
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        call.check_read_arguments()?;
        let [rhs] = ids else {
            return Err(Diagnostic::new(
                "ArgumentError",
                pos,
                "add_mod expects one bounded value",
            ));
        };
        let ty = self.steps[lhs].ty.clone();
        self.require_type(Some(ty.clone()), *rhs, pos, "add_mod")?;
        let Ty::Struct(record) = ty else {
            unreachable!()
        };
        let bound = Value::Nat(record.nat_bound().unwrap().into());
        let field = Operator::Field(record.0.fields[0].name.clone());
        let a = self.push(module, Instruction::Apply(field.clone(), vec![lhs]), pos)?;
        let b = self.push(module, Instruction::Apply(field, vec![*rhs]), pos)?;
        let n = self.push(module, Instruction::Literal(bound), pos)?;
        // Both inputs are below n, so the exact sum is below 2*n.
        let sum = self.push(
            module,
            Instruction::Apply(Operator::Nat(NatOp::Add), vec![a, b]),
            pos,
        )?;
        let condition = self.push(
            module,
            Instruction::Apply(Operator::Nat(NatOp::Ge), vec![sum, n]),
            pos,
        )?;
        let keep = self.new_block();
        self.require_condition(condition, keep);
        let reduced = self.push(
            module,
            Instruction::Apply(Operator::Nat(NatOp::Sub), vec![sum, n]),
            pos,
        )?;
        let join = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: join,
            args: vec![reduced],
        });
        self.blocks[keep].end = Some(Terminator::Jump {
            to: join,
            args: vec![sum],
        });
        self.current = join;
        let value = self.parameter_like(module, sum, pos);
        self.push(
            module,
            Instruction::Apply(Operator::Construct(record), vec![value]),
            pos,
        )
    }
}
