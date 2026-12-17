//! Recheck the new SSA value, including any updates between a projection
//! and its writeback. Unknown elements never establish an ordering fact.
use super::{
    Compiler, Diagnostic, Instruction, Locals, Operator, Position, Refinement, Terminator, Ty,
    Value,
};
use crate::check::{constants, places::OriginPart};

use super::order::Order;

impl Compiler<'_, '_> {
    pub(super) fn nonempty(&self, mut id: usize, names: &Locals) -> bool {
        let first = self.first_local_step();
        loop {
            if matches!(self.payload_refinement(id), Some(Refinement::NonEmpty)) {
                return true;
            }
            let origin = self.projection_origin_since(id, vec![], first);
            if self.guarded(names, &Operator::Gt, &Value::I64(0), |length| {
                let length = self.original_id(length);
                length >= first
                    && matches!(&self.steps[length].instruction,
                    Instruction::Apply(Operator::Length, input)
                    if self.projection_origin_since(input[0], vec![], first) == origin)
            }) {
                return true;
            }
            let (origin, path) = origin;
            if origin < first || !path.is_empty() {
                return false;
            }
            match &self.steps[origin].instruction {
                Instruction::Literal(Value::Vector(_, items)) => return !items.0.is_empty(),
                Instruction::Apply(Operator::Vector, items) => return !items.is_empty(),
                Instruction::Apply(Operator::Filled(_) | Operator::Repeat, args) => {
                    return matches!(constants::scalar(&self.steps, first, *args.last().unwrap()), Some(Value::I64(n)) if n > 0);
                }
                Instruction::Apply(Operator::Append, _) => return true,
                Instruction::Apply(
                    Operator::SetElement
                    | Operator::StoreElement
                    | Operator::SetRange
                    | Operator::ReserveHint,
                    args,
                ) => id = args[0],
                _ => return false,
            }
        }
    }

    // A write to another field rebuilds the record with its old key.
    // Require the very same vector and index, even for equal-looking keys.
    fn keeps_key(&self, args: &[usize], order: &Order) -> bool {
        let Some((slot, name)) = &order.field else {
            return false;
        };
        let [vector, index, replacement] = args else {
            return false;
        };
        let Instruction::Apply(Operator::Construct(_), fields) =
            &self.steps[*replacement].instruction
        else {
            return false;
        };
        let Instruction::Apply(Operator::Field(field), source) =
            &self.steps[fields[*slot]].instruction
        else {
            return false;
        };
        field == name
            && matches!(&self.steps[source[0]].instruction,
            Instruction::Apply(Operator::Index, read) if read.as_slice() == [*vector, *index])
    }

    pub(super) fn sorted_vector(&self, mut id: usize, expected: &Ty, order: &Order) -> bool {
        let first = self.first_local_step();
        let scalar = |id| constants::scalar(&self.steps, first, id);
        let key = |id| {
            let path = order
                .field
                .as_ref()
                .map(|(_, f)| OriginPart::Field(f.clone()))
                .into_iter()
                .collect();
            let (origin, path) = self.projection_origin_since(id, path, first);
            if origin < first {
                return None;
            }
            if path.is_empty() {
                if let Instruction::Literal(v @ Value::U8(_)) = &self.steps[origin].instruction {
                    return Some(v.clone());
                }
                return scalar(origin);
            }
            if let Instruction::Literal(item) = &self.steps[origin].instruction
                && self.steps[origin].ty == self.steps[id].ty
                && matches!(path.as_slice(), [OriginPart::Field(name)] if order.field.as_ref().is_some_and(|(_, f)| f == name))
            {
                return order.project(item).cloned();
            }
            None
        };
        let keys = |items: &[Value]| {
            items
                .iter()
                .map(|v| order.project(v).cloned())
                .collect::<Option<Vec<_>>>()
        };
        let mut writes = vec![];
        let mut items = loop {
            if writes.is_empty() && self.payload_owner(id) == Some(expected) {
                return true;
            }
            let (origin, path) = self.projection_origin_since(id, vec![], first);
            if origin < first {
                return false;
            }
            if matches!(path.as_slice(), [OriginPart::Field(name)] if name == "value")
                && self.project.is_refined_vector(&self.steps[origin].ty)
                && let Instruction::Literal(Value::Struct(_, fields)) =
                    &self.steps[origin].instruction
                && let [Value::Vector(_, items)] = fields.0.as_slice()
            {
                let Some(keys) = keys(&items.0) else {
                    return false;
                };
                break keys;
            }
            if !path.is_empty() {
                return false;
            }
            match &self.steps[origin].instruction {
                Instruction::Literal(Value::Vector(_, items)) => {
                    let Some(keys) = keys(&items.0) else {
                        return false;
                    };
                    break keys;
                }
                Instruction::Apply(Operator::Filled(_) | Operator::Repeat, args) => {
                    // A uniform vector is ordered at any length. Never allocate
                    // a user's requested length during static verification.
                    if writes.is_empty() {
                        return true;
                    }
                    if scalar(*args.last().unwrap()) == Some(Value::I64(0)) {
                        break vec![];
                    }
                    return false;
                }
                Instruction::Apply(Operator::Vector, ids) => {
                    let Some(items) = ids.iter().copied().map(key).collect::<Option<Vec<_>>>()
                    else {
                        return false;
                    };
                    break items;
                }
                Instruction::Apply(
                    Operator::Append | Operator::SetElement | Operator::StoreElement,
                    args,
                ) => {
                    if !self.keeps_key(args, order) {
                        writes.push(args.as_slice());
                    }
                    id = args[0];
                }
                Instruction::Apply(Operator::ReserveHint, args) => id = args[0],
                _ => return false,
            }
        };
        for write in writes.into_iter().rev() {
            match write {
                [_, x] if let Some(item) = key(*x) => items.push(item),
                [_, i, x]
                    if let Some(slot) = scalar(*i).and_then(|v| v.array_slot(items.len()))
                        && let Some(item) = key(*x) =>
                {
                    items[slot] = item
                }
                _ => return false,
            }
        }
        items
            .windows(2)
            .all(|pair| order.ordered(&pair[0], &pair[1]))
    }

    // The caller establishes the index bound before projecting the key.
    pub(super) fn ordered_key(
        &mut self,
        module: usize,
        vector: usize,
        i: usize,
        order: &Order,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let item = self.push(
            module,
            Instruction::Apply(Operator::Index, vec![vector, i]),
            pos,
        )?;
        self.steps[item].proven_safe = true;
        if let Some((_, name)) = &order.field {
            self.push(
                module,
                Instruction::Apply(Operator::Field(name.clone()), vec![item]),
                pos,
            )
        } else {
            Ok(item)
        }
    }

    pub(super) fn check_sorted(
        &mut self,
        module: usize,
        value: usize,
        reject: usize,
        order: &Order,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        use Operator::*;
        let length = self.push(module, Instruction::Apply(Length, vec![value]), pos)?;
        let one = self.push(module, Instruction::Literal(Value::I64(1)), pos)?;
        let header = self.new_block();
        let body = self.new_block();
        let done = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: header,
            args: vec![one],
        });
        self.current = header;
        let i = self.parameter(module, Ty::I64, pos);
        let condition = self.push(module, Instruction::Apply(Lt, vec![i, length]), pos)?;
        self.blocks[header].end = Some(Terminator::Branch {
            condition,
            yes: body,
            no: done,
        });
        self.current = body;
        // 1 <= i < length <= i64::MAX makes both indices and i + 1 safe.
        let prev = self.push(module, Instruction::Apply(Sub, vec![i, one]), pos)?;
        let a = self.ordered_key(module, value, prev, order, pos)?;
        let b = self.ordered_key(module, value, i, order, pos)?;
        let op = if order.reversed { Ge } else { Le };
        let ordered = self.push(module, Instruction::Apply(op, vec![a, b]), pos)?;
        self.require_condition(ordered, reject);
        let next = self.push(module, Instruction::Apply(Add, vec![i, one]), pos)?;
        for id in [prev, next] {
            self.steps[id].proven_safe = true;
        }
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: header,
            args: vec![next],
        });
        self.current = done;
        Ok(())
    }
}
