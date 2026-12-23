use super::*;
use crate::value::IntOp;

// Keep every intermediate in range, including MIN / -1. These predicates
// work on ISO C++ compilers without overflow intrinsics or wider integers.
const ADD: &str = r#"static bool airr_add_overflows(int64_t a, int64_t b) {
    return (b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b);
}"#;
const SUB: &str = r#"static bool airr_sub_overflows(int64_t a, int64_t b) {
    return (b > 0 && a < INT64_MIN + b) || (b < 0 && a > INT64_MAX + b);
}"#;
const MUL: &str = r#"static bool airr_mul_overflows(int64_t a, int64_t b) {
    if (a > 0) return b < INT64_MIN / a || b > INT64_MAX / a;
    if (a == 0) return false;
    return (b > 0 && a < INT64_MIN / b) || (b < 0 && a < INT64_MAX / b);
}"#;

// Use a negative accumulator so that INT64_MIN has a representable magnitude
// throughout parsing. The status codes match std::i64::from_str.
const PARSE_I64: &str = r#"static std::tuple<int64_t, int64_t> airr_parse_i64(const std::string& text) {
    if (text.empty()) return {0, 1};
    bool first = true, negative = false, digits = false;
    int64_t value = 0;
    for (char c : text) {
        if (first && (c == '-' || c == '+')) {
            first = false;
            negative = c == '-';
            continue;
        }
        first = false;
        if (c < '0' || c > '9') return {0, 2};
        digits = true;
        int64_t digit = c - '0';
        int64_t limit = negative ? INT64_MIN : -INT64_MAX;
        if (value < (limit + digit) / 10) return {0, negative ? 4 : 3};
        value = value * 10 - digit;
    }
    if (!digits) return {0, 2};
    return {negative ? value : -value, 0};
}"#;

impl Emitter {
    fn overflow(&mut self, op: IntOp, a: &str, b: &str) -> String {
        let (helper, name) = match op {
            IntOp::Add => (ADD, "add"),
            IntOp::Sub => (SUB, "sub"),
            IntOp::Mul => (MUL, "mul"),
        };
        self.includes.insert("stdint.h");
        self.helpers.insert(helper);
        format!("airr_{name}_overflows({a}, {b})")
    }

    pub(super) fn numeric(
        &mut self,
        step: &Step,
        op: &Operator,
        types: &[&Ty],
        args: &[&str],
        pad: &str,
    ) -> Result<String, String> {
        use Operator::*;
        let Some(&a) = args.first() else {
            return Err(format!("{op:?}"));
        };
        let b = args.get(1).copied().unwrap_or("");
        let input = types[0];
        let mut promote = |i: usize| {
            let v = args[i];
            if types[i] == &Ty::I64 {
                // INT64_MAX rounds up to 2^63, outside the range of a signed cast.
                let f = format!("static_cast<double>({v})");
                self.guard(
                    pad,
                    &format!("{f} >= 0x1p63 || static_cast<int64_t>({f}) != {v}"),
                    step,
                    "PrecisionLossError",
                    "i64 cannot be represented exactly as f64",
                );
                f
            } else {
                v.to_owned()
            }
        };
        Ok(match op {
            ParseIntParts => {
                self.includes.extend(["stdint.h", "tuple", "string"]);
                self.helpers.insert(PARSE_I64);
                format!("airr_parse_i64({a})")
            }
            CheckedI64 => {
                self.includes.insert("stdint.h");
                if *input == Ty::F64 {
                    self.includes.insert("cmath");
                    self.guard(
                        pad,
                        &format!("!({a} >= -0x1p63 && {a} < 0x1p63)"),
                        step,
                        "PrecisionLossError",
                        "f64 is outside the finite i64 range",
                    );
                    self.guard(
                        pad,
                        &format!("std::trunc({a}) != {a}"),
                        step,
                        "PrecisionLossError",
                        "f64 has a fractional part",
                    );
                } else if *input == Ty::Usize {
                    self.guard(
                        pad,
                        &format!("{a} > static_cast<uint64_t>(INT64_MAX)"),
                        step,
                        "PrecisionLossError",
                        "usize is outside the i64 range",
                    );
                }
                format!("static_cast<int64_t>({a})")
            }
            CheckedF64 => promote(0),
            AsF64 => format!("static_cast<double>({a})"),
            Pos => a.to_owned(),
            Neg if *input == Ty::F64 => format!("-{a}"),
            IsNan | IsFinite | AbsF64 | Sqrt => {
                self.includes.insert("cmath");
                let name = match op {
                    IsNan => "isnan",
                    IsFinite => "isfinite",
                    Sqrt => "sqrt",
                    _ => "abs",
                };
                format!("std::{name}({a})")
            }
            Add | Sub | Mul | Div if step.ty == Ty::F64 => {
                let sign = match op {
                    Add => "+",
                    Sub => "-",
                    Mul => "*",
                    _ => "/",
                };
                format!("{} {sign} {}", promote(0), promote(1))
            }
            Neg if *input == Ty::I64 => {
                self.includes.insert("stdint.h");
                if !step.proven_safe {
                    self.guard(
                        pad,
                        &format!("{a} == INT64_MIN"),
                        step,
                        "OverflowError",
                        "result outside i64 range",
                    );
                }
                format!("-{a}")
            }
            Add | Sub | Mul | WrappingAdd | WrappingSub | WrappingMul | AddOverflows
            | SubOverflows | MulOverflows | CheckedInteger(..) | SaturatingInteger(_)
                if *input == Ty::I64 =>
            {
                let kind = match op {
                    Add | WrappingAdd | AddOverflows => IntOp::Add,
                    Sub | WrappingSub | SubOverflows => IntOp::Sub,
                    CheckedInteger(i, _) | SaturatingInteger(i) => *i,
                    _ => IntOp::Mul,
                };
                let sign = match kind {
                    IntOp::Add => "+",
                    IntOp::Sub => "-",
                    IntOp::Mul => "*",
                };
                let plain = format!("({a} {sign} {b})");
                match op {
                    WrappingAdd | WrappingSub | WrappingMul => {
                        self.includes.insert("stdint.h");
                        format!(
                            "static_cast<int64_t>(static_cast<uint64_t>({a}) {sign} static_cast<uint64_t>({b}))"
                        )
                    }
                    AddOverflows | SubOverflows | MulOverflows => self.overflow(kind, a, b),
                    CheckedInteger(..) => {
                        let ty = self.ty(&step.ty)?;
                        format!("{} ? {ty}{{}} : {ty}{{{plain}}}", self.overflow(kind, a, b))
                    }
                    SaturatingInteger(_) => {
                        let negative = if kind == IntOp::Mul {
                            format!("({a} < 0) != ({b} < 0)")
                        } else {
                            format!("{a} < 0")
                        };
                        format!(
                            "{} ? ({negative} ? INT64_MIN : INT64_MAX) : {plain}",
                            self.overflow(kind, a, b)
                        )
                    }
                    _ => {
                        if !step.proven_safe {
                            let test = self.overflow(kind, a, b);
                            self.guard(
                                pad,
                                &test,
                                step,
                                "OverflowError",
                                "result outside i64 range",
                            );
                        }
                        plain
                    }
                }
            }
            Div | Rem if *input == Ty::I64 => {
                self.includes.insert("stdint.h");
                if !step.proven_safe {
                    self.guard(
                        pad,
                        &format!("{b} == 0"),
                        step,
                        "DivisionByZeroError",
                        "integer divisor is zero",
                    );
                    self.guard(
                        pad,
                        &format!("{a} == INT64_MIN && {b} == -1"),
                        step,
                        "OverflowError",
                        "integer quotient outside i64 range",
                    );
                }
                let sign = if *op == Div { "/" } else { "%" };
                format!("({a} {sign} {b})")
            }
            BitNot if *input == Ty::I64 => format!("~{a}"),
            BitAnd | BitOr | BitXor if *input == Ty::I64 => {
                let sign = match op {
                    BitAnd => "&",
                    BitOr => "|",
                    _ => "^",
                };
                format!("({a} {sign} {b})")
            }
            _ => {
                return Err(format!(
                    "operation {}",
                    format!("{op:?}").split(['(', ' ', '{']).next().unwrap()
                ));
            }
        })
    }
}
