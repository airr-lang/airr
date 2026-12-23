use super::{
    Compiler, Diagnostic, Instruction, Locals, Operator, Position, TensorOp, Terminator, Ty, Value,
    places::Origin,
};

const MIN: i128 = i64::MIN as i128;
const MAX: i128 = i64::MAX as i128;

/// Input intervals are within i64. Keep the full i128 result until the
/// caller has checked that the operation fits its result type.
pub(super) fn binary_bounds(
    op: &Operator,
    (lo, hi): (i128, i128),
    (b_lo, b_hi): (i128, i128),
) -> (i128, i128) {
    match op {
        Operator::Add => (lo + b_lo, hi + b_hi),
        Operator::Sub => (lo - b_hi, hi - b_lo),
        Operator::Mul => {
            let products = [lo * b_lo, lo * b_hi, hi * b_lo, hi * b_hi];
            (*products.iter().min().unwrap(), *products.iter().max().unwrap())
        }
        _ => unreachable!(),
    }
}

pub(super) struct Bound {
    origin: Origin,
    low: i128,
    high: i128,
    shorter_than: Option<Origin>,
}

impl Compiler<'_, '_> {
    /// Record the comparison on the taken edge against the tested SSA value.
    /// After a reassignment a new origin prevents using the old bound.
    pub(super) fn assume_condition(&mut self, condition: usize, taken: bool) {
        if taken && self.conjunctions.contains_key(&self.original_id(condition)) {
            let mut pending = vec![condition];
            let mut seen = std::collections::HashSet::new();
            while let Some(id) = pending.pop() {
                let id = self.original_id(id);
                if id < self.first_local_step() || !seen.insert(id) {
                    continue;
                }
                if let Some(&(a, b)) = self.conjunctions.get(&id) {
                    pending.extend([a, b]);
                } else {
                    self.assume_comparison(id, true);
                }
            }
        } else {
            self.assume_comparison(condition, taken);
        }
    }

    fn assume_comparison(&mut self, condition: usize, taken: bool) {
        use Operator::*;
        if self.original_id(condition) < self.first_local_step() {
            return;
        }
        let Instruction::Apply(op @ (Lt | Le | Gt | Ge | Eq | Ne), args) =
            &self.original(condition).instruction
        else {
            return;
        };
        let [a, b] = [args[0], args[1]];
        let op = op.clone();
        if self.steps[a].ty != Ty::I64 || self.steps[b].ty != Ty::I64 {
            return;
        }
        // A strict ordering of two i64s leaves room to advance the smaller
        // (or decrement the larger), including half-open ranges ending at MAX.
        let strict = match (&op, taken) {
            (Lt, true) | (Ge, false) => Some((a, b)),
            (Gt, true) | (Le, false) => Some((b, a)),
            _ => None,
        };
        if let Some((lo, hi)) = strict {
            for (value, low, high) in [(lo, MIN, MAX - 1), (hi, MIN + 1, MAX)] {
                self.ranges.push(Bound {
                    origin: self.range_origin(value),
                    low,
                    high,
                    shorter_than: None,
                });
            }
        }
        // A vector length fits i64. On the strict upper edge i + 1 fits too.
        if let Some((index, len)) = strict
            && let Instruction::Apply(Length, vector) = &self.original(len).instruction
            && matches!(self.steps[vector[0]].ty, Ty::Vector(_) | Ty::ByteView)
        {
            self.ranges.push(Bound {
                origin: self.range_origin(index),
                low: MIN,
                high: MAX - 1,
                shorter_than: Some(self.range_origin(vector[0])),
            });
        }
        let (tested, constant, op) = if let Some(n) = self.local_integer(b) {
            (a, i128::from(n), op.clone())
        } else if let Some(n) = self.local_integer(a) {
            (
                b,
                i128::from(n),
                match op {
                    Lt => Gt,
                    Le => Ge,
                    Gt => Lt,
                    Ge => Le,
                    _ => op.clone(),
                },
            )
        } else {
            return;
        };
        let (low, high) = match (op, taken) {
            (Lt, true) | (Ge, false) => (MIN, constant - 1),
            (Le, true) | (Gt, false) => (MIN, constant),
            (Gt, true) | (Le, false) => (constant + 1, MAX),
            (Ge, true) | (Lt, false) => (constant, MAX),
            (Eq, true) | (Ne, false) => (constant, constant),
            (Ne, true) | (Eq, false) if constant == MAX => (MIN, MAX - 1),
            (Ne, true) | (Eq, false) if constant == MIN => (MIN + 1, MAX),
            _ => return,
        };
        self.ranges.push(Bound {
            origin: self.range_origin(tested),
            low,
            high,
            shorter_than: None,
        });
    }

    // A named function's signature cannot depend on the caller's literal or bounds.
    pub(super) fn literal_since(&self, id: usize, start: usize) -> Option<&Value> {
        let id = self.original_id(id);
        if id < start {
            return None;
        }
        match &self.steps[id].instruction {
            Instruction::Literal(value) => Some(value),
            _ => None,
        }
    }

    fn local_integer(&self, id: usize) -> Option<i64> {
        match self.literal_since(id, self.first_local_step())? {
            Value::I64(n) => Some(*n),
            _ => None,
        }
    }

    pub(super) fn first_local_step(&self) -> usize {
        self.calls.last().map_or(0, |f| f.first_step)
    }

    fn range_origin(&self, value: usize) -> Origin {
        self.projection_origin_since(value, vec![], self.first_local_step())
    }

    pub(super) fn bounds(&self, id: usize, depth: usize) -> (i128, i128) {
        use Operator::*;
        let origin = self.range_origin(id);
        let mut interval = (MIN, MAX);
        if depth > 0 && origin.0 >= self.first_local_step() && origin.1.is_empty() {
            interval = match &self.steps[origin.0].instruction {
                Instruction::Literal(Value::I64(n)) => ((*n).into(), (*n).into()),
                Instruction::Apply(Length | CheckedLength, _) => (0, MAX),
                // The SIMT launch boundary checks both axes. The x limits
                // also bound the smaller y dimension.
                Instruction::Apply(Tensor(TensorOp::BlockIdx(_)), _) => (0, i32::MAX as i128 - 1),
                Instruction::Apply(Tensor(TensorOp::BlockDim(_)), _) => (1, 1024),
                Instruction::Apply(Tensor(TensorOp::ThreadIdx(_)), _) => (0, 1023),
                Instruction::Apply(Tensor(TensorOp::WarpSize), _) => (32, 32),
                Instruction::Apply(Tensor(TensorOp::LaneId | TensorOp::WarpId), _) => (0, 31),
                Instruction::Apply(Tensor(TensorOp::GlobalIdx(_)), _) => {
                    (0, i32::MAX as i128 * 1024 - 1)
                }
                Instruction::Apply(CheckedI64, a) if self.steps[a[0]].ty == Ty::U8 => (0, 255),
                Instruction::Apply(CheckedI64, a) if self.steps[a[0]].ty == Ty::Char => {
                    (0, 0x10ffff)
                }
                Instruction::Apply(Rem, a)
                    if let Some(n) = self.local_integer(a[1])
                        && n != 0 =>
                {
                    let max = i128::from(n).abs() - 1;
                    let (lo, hi) = self.bounds(a[0], depth - 1);
                    (if lo < 0 { -max } else { 0 }, if hi > 0 { max } else { 0 })
                }
                instruction => self
                    .arithmetic_bounds(instruction, depth - 1)
                    .map_or(interval, |(lo, hi)| {
                        (lo.clamp(MIN, MAX), hi.clamp(MIN, MAX))
                    }),
            };
        }
        let start = self.calls.last().map_or(0, |f| f.first_bound);
        for bound in self.ranges[start..].iter().filter(|b| b.origin == origin) {
            interval = (interval.0.max(bound.low), interval.1.min(bound.high));
        }
        interval
    }

    pub(super) fn assume_range_item(&mut self, item: usize, range: usize) {
        let mut bounds = (MIN, MAX - 1);
        let origin = self.range_origin(range);
        if origin.0 >= self.first_local_step()
            && origin.1.is_empty()
            && let Instruction::Apply(Operator::Construct(_), args) =
                &self.steps[origin.0].instruction
            && let [start, end] = args.as_slice()
        {
            bounds = (self.bounds(*start, 8).0, self.bounds(*end, 8).1 - 1);
        }
        self.ranges.push(Bound {
            origin: self.range_origin(item),
            low: bounds.0,
            high: bounds.1,
            shorter_than: None,
        });
    }

    pub(super) fn proven_in_range(&self, instruction: &Instruction, ty: &Ty) -> bool {
        if let Instruction::Apply(Operator::ShiftLeft | Operator::ShiftRight, args) = instruction
            && let Some(width) = ty.integer_bits()
            && let Some(n) = self.literal_since(args[1], self.first_local_step())
        {
            return match n {
                Value::I64(n) => (0..i64::from(width)).contains(n),
                _ => n.unsigned().is_some_and(|n| n < u64::from(width)),
            };
        }
        if let Instruction::Apply(Operator::Index, args) = instruction
            && self.steps[args[1]].ty == Ty::I64
        {
            let index = self.range_origin(args[1]);
            let vector = self.range_origin(args[0]);
            return self.bounds(args[1], 8).0 >= 0
                && self.ranges[self.calls.last().map_or(0, |f| f.first_bound)..]
                    .iter()
                    .any(|b| b.origin == index && b.shorter_than.as_ref() == Some(&vector));
        }
        *ty == Ty::I64 && self.within_integer_range(instruction)
    }

    pub(super) fn refined_head(&self, args: &[usize]) -> bool {
        matches!(args, [v, i] if self.local_integer(*i) == Some(0)
            && matches!(self.payload_refinement(*v), Some(crate::parser::Refinement::NonEmpty)))
    }

    fn within_integer_range(&self, instruction: &Instruction) -> bool {
        self.arithmetic_bounds(instruction, 8)
            .is_some_and(|(lo, hi)| lo >= MIN && hi <= MAX)
    }

    fn arithmetic_bounds(&self, instruction: &Instruction, depth: usize) -> Option<(i128, i128)> {
        use Operator::*;
        let Instruction::Apply(op @ (Add | Sub | Mul | Neg), args) = instruction else {
            return None;
        };
        if *op == Sub && args[0] == args[1] {
            return Some((0, 0));
        }
        let (lo, hi) = self.bounds(args[0], depth);
        if *op == Neg {
            return Some((-hi, -lo));
        }
        Some(binary_bounds(op, (lo, hi), self.bounds(args[1], depth)))
    }

    pub(super) fn returns_index_error(&self, ty: &Ty, pos: Position) -> bool {
        self.project
            .result_items(ty, pos)
            .is_some_and(|(_, error)| self.project.is_index_error(error))
    }

    // Subscripts are already evaluated in source order. Check those SSA
    // values once, before projecting a place or writing through it.
    pub(super) fn guard_subscript(
        &mut self,
        module: usize,
        args: &[usize],
        names: &Locals,
        pos: Position,
    ) -> Result<bool, Diagnostic> {
        use Operator::*;
        let caught = self
            .catches
            .last()
            .is_some_and(|s| s.call_depth == self.calls.len());
        let gather =
            args.len() == 2 && self.steps[args[1]].ty == Ty::Vector(crate::value::Element::I64);
        let array = self.steps[args[0]].ty.array_parts().map(|(_, n)| n);
        let unsigned = array.is_some() && self.steps[args[1]].ty == Ty::Usize;
        if !(caught || self.calls.last().is_some_and(|frame| frame.catch_index))
            || self.refined_head(args)
            || (array.is_none() && !matches!(self.steps[args[0]].ty, Ty::Vector(_) | Ty::ByteView))
            || array.is_some() && (gather || args.len() != 2)
            || !gather && !unsigned && !args[1..].iter().all(|&id| self.steps[id].ty == Ty::I64)
        {
            return Ok(false);
        }
        let mut lo = args[1];
        let hi = args.get(2).copied();
        let zero = self.push(module, Instruction::Literal(Value::I64(0)), pos)?;
        let len = if unsigned {
            self.push(
                module,
                Instruction::Literal(Value::Usize(array.unwrap())),
                pos,
            )?
        } else {
            self.push(module, Instruction::Apply(Length, vec![args[0]]), pos)?
        };
        // Gather preserves input order and reports the first invalid index.
        // An empty selection never reads from either vector.
        let scan = if gather {
            let count = self.push(module, Instruction::Apply(Length, vec![lo]), pos)?;
            let header = self.new_block();
            let body = self.new_block();
            let done = self.new_block();
            self.blocks[self.current].end = Some(Terminator::Jump {
                to: header,
                args: vec![zero],
            });
            self.current = header;
            let cursor = self.parameter(module, Ty::I64, pos);
            let condition = self.push(module, Instruction::Apply(Lt, vec![cursor, count]), pos)?;
            self.blocks[header].end = Some(Terminator::Branch {
                condition,
                yes: body,
                no: done,
            });
            self.current = body;
            lo = self.push(module, Instruction::Apply(Index, vec![lo, cursor]), pos)?;
            self.steps[lo].proven_safe = true;
            Some((header, cursor, done))
        } else {
            None
        };
        let error = self.new_block();
        let mut reject = |op, a, b| {
            let condition = self.push(module, Instruction::Apply(op, vec![a, b]), pos)?;
            let next = self.new_block();
            self.blocks[self.current].end = Some(Terminator::Branch {
                condition,
                yes: error,
                no: next,
            });
            self.current = next;
            Ok::<_, Diagnostic>(())
        };
        if !unsigned {
            reject(Lt, lo, zero)?;
        }
        if let Some(hi) = hi {
            reject(Gt, lo, hi)?;
            reject(Gt, hi, len)?;
        } else {
            reject(Ge, lo, len)?;
        }
        if let Some((header, cursor, done)) = scan {
            let one = self.push(module, Instruction::Literal(Value::I64(1)), pos)?;
            let next = self.push(module, Instruction::Apply(Add, vec![cursor, one]), pos)?;
            self.steps[next].proven_safe = true;
            self.blocks[self.current].end = Some(Terminator::Jump {
                to: header,
                args: vec![next],
            });
            self.current = done;
        }
        let ok = std::mem::replace(&mut self.current, error);
        let crate::modules::Item::Struct(m, i) =
            self.project.std_item(&["slice", "IndexError"], pos)?
        else {
            return Err(Diagnostic::compiler("missing std::slice::IndexError"));
        };
        let ty = self.project.record_type(m, i, vec![], &mut vec![])?;
        let prefix = Diagnostic::new(
            "IndexError",
            pos,
            if hi.is_some() { "range " } else { "index " },
        )
        .at(&self.project.modules[module].artifact_source);
        let mut text = |value: &str| {
            self.push(
                module,
                Instruction::Literal(Value::String(value.into())),
                pos,
            )
        };
        let mut parts = vec![text(&prefix)?, lo];
        if let Some(hi) = hi {
            parts.extend([text("..")?, hi]);
        }
        let suffix = if array.is_some() {
            " outside array of length "
        } else {
            " outside vector of length "
        };
        parts.extend([text(suffix)?, len]);
        let message = self.push(module, Instruction::Apply(Paste0, parts), pos)?;
        let error = self.push(
            module,
            Instruction::Apply(Construct(ty), vec![message]),
            pos,
        )?;
        self.raise_result(module, error, names, pos)?;
        self.current = ok;
        Ok(true)
    }

    pub(super) fn arithmetic_expression(
        &mut self,
        module: usize,
        op: Operator,
        args: Vec<usize>,
        names: &Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        use Operator::*;
        // Fold the sign after name resolution so -Inf is a literal just like
        // f64::NEG_INFINITY, even on backends that format literals at compile time.
        if op == Neg
            && let [id] = args.as_slice()
            && let Instruction::Literal(Value::F64(bits)) = self.steps[*id].instruction
        {
            let value = Value::F64((-f64::from_bits(bits)).to_bits());
            return self.push(module, Instruction::Literal(value), pos);
        }
        let guard = match op {
            Add => Some(AddOverflows),
            Sub | Neg => Some(SubOverflows),
            Mul => Some(MulOverflows),
            _ => None,
        };
        let instruction = Instruction::Apply(op.clone(), args.clone());
        // The device verifier knows launch extents that are unavailable
        // during local inference. Deferred index arithmetic must pass that
        // second proof before it can reach NVVM.
        if self.on_device()
            && matches!(op, Add | Sub | Mul)
            && args.iter().all(|&id| self.steps[id].ty == Ty::I64)
            && !self.within_integer_range(&instruction)
        {
            let pending = match op {
                Add => TensorOp::IndexAdd,
                Sub => TensorOp::IndexSub,
                _ => TensorOp::IndexMul,
            };
            return self.push(module, Instruction::Apply(Tensor(pending), args), pos);
        }
        let caught = self
            .catches
            .last()
            .is_some_and(|s| s.call_depth == self.calls.len());
        let named = self.calls.last().is_some_and(|f| f.function.is_some());
        let unsigned = args.len() == 2
            && self.steps[args[0]].ty.unsigned_bits().is_some()
            && self.steps[args[0]].ty == self.steps[args[1]].ty;
        // A length specialization knows the Nat argument even though the
        // parameter is not a const generic. Fold its successor without
        // weakening overflow checks on unrelated runtime arguments.
        if op == Add
            && !names.indices.is_empty()
            && let [x, y] = args.as_slice()
            && names
                .indices
                .values()
                .any(|&(id, _)| id == self.original_id(*x) || id == self.original_id(*y))
            && let (Ok(x), Ok(y)) = (self.nat_index(*x, pos), self.nat_index(*y, pos))
        {
            let n = x
                .checked_add(y)
                .ok_or_else(|| Diagnostic::new("ShapeError", pos, "length index overflow"))?;
            return self.push(module, Instruction::Literal(Value::I64(n)), pos);
        }
        // Adding two specialization parameters (e.g. N + j in a const for)
        // has a known result, so no runtime overflow or index check is needed.
        if unsigned
            && op == Add
            && args.iter().all(|&id| names.is_const_arg(id))
            && let (Instruction::Literal(Value::Usize(a)), Instruction::Literal(Value::Usize(b))) = (
                &self.steps[args[0]].instruction,
                &self.steps[args[1]].instruction,
            )
        {
            let n = a.checked_add(*b).ok_or_else(|| {
                Diagnostic::new("OverflowError", pos, "constant outside integer range")
            })?;
            return self.push(module, Instruction::Literal(Value::Usize(n)), pos);
        }
        if let Some(guard) = guard
            && (named || caught)
            && !self.contract_proves(module, &instruction, pos)
            && (unsigned
                || args.iter().all(|&id| self.steps[id].ty == Ty::I64)
                    && !self.within_integer_range(&instruction))
        {
            if !caught && !self.calls.last().is_some_and(|f| f.can_raise) {
                let name = self
                    .calls
                    .last()
                    .and_then(|f| f.function)
                    .map(|id| self.project.function(id).1.name)
                    .unwrap_or("closure");
                return Err(Diagnostic::new(
                    "EffectError",
                    pos,
                    format!(
                        "{name} may raise undeclared OverflowError. Declare raises OverflowError or ! and propagate the Result with ?"
                    ),
                ));
            }
            let overflow = self.steps[args[0]].ty.overflow_message();
            let operands = if op == Neg {
                vec![
                    self.push(module, Instruction::Literal(Value::I64(0)), pos)?,
                    args[0],
                ]
            } else {
                args
            };
            let condition = self.push(module, Instruction::Apply(guard, operands), pos)?;
            let error = self.new_block();
            let ok = self.new_block();
            self.blocks[self.current].end = Some(Terminator::Branch {
                condition,
                yes: error,
                no: ok,
            });
            self.current = error;
            let crate::modules::Item::Struct(m, i) =
                self.project.std_item(&["num", "OverflowError"], pos)?
            else {
                return Err(Diagnostic::compiler("missing std::num::OverflowError"));
            };
            let ty = self.project.record_type(m, i, vec![], &mut vec![])?;
            let message = Diagnostic::new("OverflowError", pos, overflow)
                .at(&self.project.modules[module].artifact_source);
            let message = self.push(
                module,
                Instruction::Literal(Value::String(message.into())),
                pos,
            )?;
            let error = self.push(
                module,
                Instruction::Apply(Construct(ty), vec![message]),
                pos,
            )?;
            self.raise_result(module, error, names, pos)?;
            self.current = ok;
            let value = self.push(module, instruction, pos)?;
            self.steps[value].proven_safe = true;
            self.steps[value].overflow_guard = Some(condition);
            return Ok(value);
        }
        self.push(module, instruction, pos)
    }
}
