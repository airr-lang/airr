use super::order::Order;
use super::{Call, Compiler, Diagnostic, Instruction, Operator, Position, Terminator, Ty, Value};

impl Compiler<'_, '_> {
    pub(in crate::check) fn sorted_search(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        args: &[usize],
    ) -> Result<usize, Diagnostic> {
        call.check_read_arguments()?;
        let pos = call.pos;
        let bad_args = || {
            Diagnostic::new(
                "ArgumentError",
                pos,
                "expected binary_search(target) or binary_search_by_key(target, key[, compare])",
            )
        };
        if !call.types.is_empty() || call.arguments.iter().any(|a| a.label.is_some()) {
            return Err(bad_args());
        }
        let (target, key, comparison) = match (call.name, args) {
            ("binary_search", [target]) => (*target, None, None),
            ("binary_search_by_key", [target, key, rest @ ..]) if rest.len() <= 1 => (
                *target,
                Some(&self.steps[*key].ty),
                rest.first().map(|&id| &self.steps[id].ty),
            ),
            _ => return Err(bad_args()),
        };
        let Ty::Struct(record) = &self.steps[receiver].ty else {
            unreachable!()
        };
        let order = self.project.sorted_order(record)?;
        if !order.matches_search(self.project, key, comparison) {
            return Err(Diagnostic::new(
                "RefinementError",
                pos,
                format!(
                    "{} requires the same key function and comparison instance for binary search",
                    record.0.name
                ),
            ));
        }
        self.require_type(Some(order.key_ty.clone()), target, pos, "search key")?;
        let vector = self.push(
            module,
            Instruction::Apply(Operator::Field("value".into()), vec![receiver]),
            pos,
        )?;
        self.lower_bound(module, vector, target, &order, pos)
    }

    // Search [lo, hi) for the first key not strictly before target. The
    // insertion position may equal length, so test it before the last read.
    fn lower_bound(
        &mut self,
        module: usize,
        vector: usize,
        target: usize,
        order: &Order,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        use Operator::*;
        let length = self.push(module, Instruction::Apply(Length, vec![vector]), pos)?;
        let zero = self.push(module, Instruction::Literal(Value::I64(0)), pos)?;
        let one = self.push(module, Instruction::Literal(Value::I64(1)), pos)?;
        let two = self.push(module, Instruction::Literal(Value::I64(2)), pos)?;
        let header = self.new_block();
        let body = self.new_block();
        let advance = self.new_block();
        let narrow = self.new_block();
        let done = self.new_block();
        let test = self.new_block();
        let found = self.new_block();
        let missing = self.new_block();
        let join = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: header,
            args: vec![zero, length],
        });
        self.current = header;
        let lo = self.parameter(module, Ty::I64, pos);
        let hi = self.parameter(module, Ty::I64, pos);
        let condition = self.push(module, Instruction::Apply(Lt, vec![lo, hi]), pos)?;
        self.blocks[header].end = Some(Terminator::Branch {
            condition,
            yes: body,
            no: done,
        });
        self.current = body;
        // 0 <= lo < hi <= length <= MAX. The divisor is exactly 2,
        // lo <= mid < hi, and even mid + 1 fits in i64.
        let width = self.push(module, Instruction::Apply(Sub, vec![hi, lo]), pos)?;
        let half = self.push(module, Instruction::Apply(Div, vec![width, two]), pos)?;
        let mid = self.push(module, Instruction::Apply(Add, vec![lo, half]), pos)?;
        let key = self.ordered_key(module, vector, mid, order, pos)?;
        let before = if order.reversed { Gt } else { Lt };
        let condition = self.push(module, Instruction::Apply(before, vec![key, target]), pos)?;
        self.blocks[body].end = Some(Terminator::Branch {
            condition,
            yes: advance,
            no: narrow,
        });
        self.current = advance;
        let next = self.push(module, Instruction::Apply(Add, vec![mid, one]), pos)?;
        for id in [width, half, mid, next] {
            self.steps[id].proven_safe = true;
        }
        self.blocks[advance].end = Some(Terminator::Jump {
            to: header,
            args: vec![next, hi],
        });
        self.blocks[narrow].end = Some(Terminator::Jump {
            to: header,
            args: vec![lo, mid],
        });
        self.current = done;
        let condition = self.push(module, Instruction::Apply(Lt, vec![lo, length]), pos)?;
        self.blocks[done].end = Some(Terminator::Branch {
            condition,
            yes: test,
            no: missing,
        });
        self.current = test;
        let key = self.ordered_key(module, vector, lo, order, pos)?;
        let condition = self.push(module, Instruction::Apply(Eq, vec![key, target]), pos)?;
        self.blocks[test].end = Some(Terminator::Branch {
            condition,
            yes: found,
            no: missing,
        });
        self.current = found;
        let ok = self.make_result(module, vec![Ty::I64, Ty::I64], 0, lo, pos)?;
        self.blocks[found].end = Some(Terminator::Jump {
            to: join,
            args: vec![ok],
        });
        self.current = missing;
        let err = self.make_result(module, vec![Ty::I64, Ty::I64], 1, lo, pos)?;
        self.blocks[missing].end = Some(Terminator::Jump {
            to: join,
            args: vec![err],
        });
        self.current = join;
        Ok(self.parameter_like(module, ok, pos))
    }
}
