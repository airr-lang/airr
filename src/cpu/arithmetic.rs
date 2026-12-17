use super::{Builder, Operand};
use crate::{
    runtime,
    value::{Operator, Ty, Value as AirValue},
};
use melior::{
    dialect::{
        arith::{self, CmpfPredicate, CmpiPredicate},
        llvm,
    },
    ir::{Type, Value, attribute::DenseI64ArrayAttribute, operation::OperationBuilder},
};

impl<'c, 'r> Builder<'c, 'r> {
    pub(super) fn float_total_cmp(
        &self,
        left: Value<'c, 'r>,
        right: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        // IEEE totalOrder reverses the magnitude bits of negative encodings.
        let word = self.int(64);
        let key = |n| {
            let bits = self.emit(arith::bitcast(n, word, self.loc));
            let sign = self.emit(arith::shrsi(bits, self.integer(63, 64), self.loc));
            let mask = self.emit(arith::shrui(sign, self.integer(1, 64), self.loc));
            self.emit(arith::xori(bits, mask, self.loc))
        };
        let (a, b) = (key(left), key(right));
        let compare = |pred| {
            let flag = self.emit(arith::cmpi(self.ctx, pred, a, b, self.loc));
            self.emit(arith::extui(flag, word, self.loc))
        };
        self.emit(arith::subi(
            compare(CmpiPredicate::Sgt),
            compare(CmpiPredicate::Slt),
            self.loc,
        ))
    }

    pub(super) fn checked_integer(
        &mut self,
        op: Operator,
        a: Value<'c, 'r>,
        b: Value<'c, 'r>,
        unsigned: bool,
    ) -> Value<'c, 'r> {
        let intrinsic = match op {
            Operator::Add | Operator::AddOverflows if unsigned => "llvm.intr.uadd.with.overflow",
            Operator::Sub | Operator::SubOverflows if unsigned => "llvm.intr.usub.with.overflow",
            Operator::Mul | Operator::MulOverflows if unsigned => "llvm.intr.umul.with.overflow",
            Operator::Add | Operator::AddOverflows => "llvm.intr.sadd.with.overflow",
            Operator::Sub | Operator::SubOverflows => "llvm.intr.ssub.with.overflow",
            Operator::Mul | Operator::MulOverflows => "llvm.intr.smul.with.overflow",
            _ => unreachable!("checked integer arithmetic"),
        };
        let pair_type = llvm::r#type::r#struct(self.ctx, &[self.int(64), self.int(1)], false);
        let pair = self.emit(
            OperationBuilder::new(intrinsic, self.loc)
                .add_operands(&[a, b])
                .add_results(&[pair_type])
                .build()
                .expect("signed overflow intrinsic"),
        );
        let overflow = self.emit(llvm::extract_value(
            self.ctx,
            pair,
            DenseI64ArrayAttribute::new(self.ctx, &[1]),
            self.int(1),
            self.loc,
        ));
        if matches!(
            op,
            Operator::AddOverflows | Operator::SubOverflows | Operator::MulOverflows
        ) {
            return overflow;
        }
        let value = self.extract_word(pair, 0);
        let ok = self.emit(arith::xori(overflow, self.integer(1, 1), self.loc));
        self.guard(ok, "OverflowError", if unsigned { "result outside usize range" } else { "result outside i64 range" });
        value
    }

    pub(super) fn promote(&mut self, input: Operand<'c, 'r>) -> Value<'c, 'r> {
        if *input.ty == Ty::F64 {
            return input.value;
        }
        let converted = self.emit(arith::sitofp(
            input.value,
            Type::float64(self.ctx),
            self.loc,
        ));
        if *input.ty == Ty::U8 {
            return converted;
        }
        // Even i64::MAX rounded up to 2^63 can be converted back to i128.
        let wide = self.int(128);
        let restored = self.emit(arith::fptosi(converted, wide, self.loc));
        let exact = self.emit(arith::extsi(input.value, wide, self.loc));
        let ok = self.emit(arith::cmpi(
            self.ctx,
            CmpiPredicate::Eq,
            exact,
            restored,
            self.loc,
        ));
        self.guard(
            ok,
            "PrecisionLossError",
            "i64 cannot be represented exactly as f64",
        );
        converted
    }

    pub(super) fn checked_i64(&mut self, input: Operand<'c, 'r>) -> Value<'c, 'r> {
        if *input.ty == Ty::Usize {
            let fits = self.emit(arith::cmpi(self.ctx, CmpiPredicate::Sge, input.value, self.integer(0, 64), self.loc));
            self.guard(fits, "PrecisionLossError", "usize is outside the i64 range");
        }
        if *input.ty != Ty::F64 {
            return input.value;
        }
        // The upper endpoint 2^63 is representable in f64, but outside i64.
        // Guard before fptosi, which would produce poison for NaN or overflow.
        let lower = i64::MIN as f64;
        let min = self.constant(&AirValue::F64(lower.to_bits()));
        let end = self.constant(&AirValue::F64((-lower).to_bits()));
        let above = self.emit(arith::cmpf(
            self.ctx,
            CmpfPredicate::Oge,
            input.value,
            min,
            self.loc,
        ));
        let below = self.emit(arith::cmpf(
            self.ctx,
            CmpfPredicate::Olt,
            input.value,
            end,
            self.loc,
        ));
        let in_range = self.emit(arith::andi(above, below, self.loc));
        self.guard(
            in_range,
            "PrecisionLossError",
            "f64 is outside the finite i64 range",
        );
        let integer = self.emit(arith::fptosi(input.value, self.int(64), self.loc));
        let restored = self.emit(arith::sitofp(integer, Type::float64(self.ctx), self.loc));
        let exact = self.emit(arith::cmpf(
            self.ctx,
            CmpfPredicate::Oeq,
            input.value,
            restored,
            self.loc,
        ));
        self.guard(exact, "PrecisionLossError", "f64 has a fractional part");
        integer
    }

    fn differs_from(&self, value: Value<'c, 'r>, constant: i64) -> Value<'c, 'r> {
        self.emit(arith::cmpi(
            self.ctx,
            CmpiPredicate::Ne,
            value,
            self.integer(constant, 64),
            self.loc,
        ))
    }

    pub(super) fn integer_division(
        &mut self,
        op: Operator,
        a: Value<'c, 'r>,
        b: Value<'c, 'r>,
        unsigned: bool,
    ) -> Value<'c, 'r> {
        self.guard(
            self.differs_from(b, 0),
            "DivisionByZeroError",
            "integer divisor is zero",
        );
        if unsigned {
            return self.emit(if op == Operator::Rem { arith::remui(a, b, self.loc) } else { arith::divui(a, b, self.loc) });
        }
        self.signed_division(op, a, b)
    }

    // Both entry paths have excluded zero. MIN / -1 and MIN % -1
    // still require an overflow check before either LLVM instruction.
    pub(super) fn signed_division(
        &mut self,
        op: Operator,
        a: Value<'c, 'r>,
        b: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        let fits = self.emit(arith::ori(
            self.differs_from(a, i64::MIN),
            self.differs_from(b, -1),
            self.loc,
        ));
        self.guard(fits, "OverflowError", "integer quotient outside i64 range");
        self.emit(if op != Operator::Rem {
            arith::divsi(a, b, self.loc)
        } else {
            arith::remsi(a, b, self.loc)
        })
    }

    pub(super) fn shift(
        &mut self,
        op: Operator,
        a: Value<'c, 'r>,
        n: Value<'c, 'r>,
    ) -> Value<'c, 'r> {
        let valid = self.emit(arith::cmpi(
            self.ctx,
            CmpiPredicate::Ult,
            n,
            self.integer(64, 64),
            self.loc,
        ));
        self.guard(
            valid,
            "OverflowError",
            "i64 shift count must be between 0 and 63",
        );
        self.emit(if op == Operator::ShiftLeft {
            arith::shli(a, n, self.loc)
        } else {
            arith::shrsi(a, n, self.loc)
        })
    }

    pub(super) fn arithmetic(
        &mut self,
        op: Operator,
        a: Operand<'c, 'r>,
        b: Operand<'c, 'r>,
    ) -> Value<'c, 'r> {
        if matches!(a.ty, Ty::I64 | Ty::Usize) && a.ty == b.ty {
            return if op == Operator::Div {
                self.integer_division(op, a.value, b.value, *a.ty == Ty::Usize)
            } else {
                self.checked_integer(op, a.value, b.value, *a.ty == Ty::Usize)
            };
        }
        let a = self.promote(a);
        let b = self.promote(b);
        self.emit(match op {
            Operator::Add => arith::addf(a, b, self.loc),
            Operator::Sub => arith::subf(a, b, self.loc),
            Operator::Mul => arith::mulf(a, b, self.loc),
            Operator::Div => arith::divf(a, b, self.loc),
            _ => unreachable!("floating arithmetic"),
        })
    }

    pub(super) fn compare(
        &mut self,
        op: Operator,
        a: Operand<'c, 'r>,
        b: Operand<'c, 'r>,
    ) -> Value<'c, 'r> {
        use Operator::*;
        if matches!(
            a.ty,
            Ty::Vector(_) | Ty::ByteView | Ty::Struct(_) | Ty::Enum(_) | Ty::Hash(_) | Ty::Nat
        ) {
            let equal = self.collection(runtime::Kernel::Equal(a.ty.clone()), &[a, b], &Ty::Bool);
            return if op == Ne {
                self.emit(arith::xori(equal, self.integer(1, 1), self.loc))
            } else {
                equal
            };
        }
        if *a.ty != Ty::F64 && *b.ty != Ty::F64 {
            let pred = match op {
                Eq => CmpiPredicate::Eq,
                Ne => CmpiPredicate::Ne,
                Lt if *a.ty == Ty::Usize => CmpiPredicate::Ult,
                Le if *a.ty == Ty::Usize => CmpiPredicate::Ule,
                Gt if *a.ty == Ty::Usize => CmpiPredicate::Ugt,
                Ge if *a.ty == Ty::Usize => CmpiPredicate::Uge,
                Lt => CmpiPredicate::Slt,
                Le => CmpiPredicate::Sle,
                Gt => CmpiPredicate::Sgt,
                Ge => CmpiPredicate::Sge,
                _ => unreachable!("integer comparison"),
            };
            return self.emit(arith::cmpi(self.ctx, pred, a.value, b.value, self.loc));
        }
        debug_assert_eq!(a.ty, b.ty);
        let pred = match op {
            Eq => CmpfPredicate::Oeq,
            Ne => CmpfPredicate::Une,
            Lt => CmpfPredicate::Olt,
            Le => CmpfPredicate::Ole,
            Gt => CmpfPredicate::Ogt,
            Ge => CmpfPredicate::Oge,
            _ => unreachable!("floating comparison"),
        };
        self.emit(arith::cmpf(self.ctx, pred, a.value, b.value, self.loc))
    }
}
