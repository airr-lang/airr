//! Scalar Rust expressions shared by ordinary Rust locals and values read from a host frame.
use crate::{
    check::Step,
    value::{Operator, Ty},
};

// Keep argument expressions in source order. The host checks integer
// promotions after all arguments have been evaluated.
pub(super) fn tolerance(
    op: &Operator,
    args: &[String],
    library: &str,
    site: &str,
) -> Option<String> {
    use Operator::*;
    let (function, values) = match (op, args) {
        (AssertAbsDiffEq, [a, b, epsilon]) => ("assert_close", format!("{a}, {b}, 0.0, {epsilon}")),
        (AssertRelativeEq, [a, b, rel]) => ("assert_close", format!("{a}, {b}, {rel}, 0.0")),
        (AssertRelativeEq, [_, _, _, _]) => ("assert_close", args.join(", ")),
        (AssertUlpsEq, [_, _, _]) => ("assert_ulps", args.join(", ")),
        _ => return None,
    };
    Some(format!(
        "{library}::tolerance::{function}({values}, {site:?})?"
    ))
}

pub(super) fn checked_shift(op: &Operator, a: &str, b: &str, error: &str) -> String {
    let method = if *op == Operator::ShiftLeft {
        "checked_shl"
    } else {
        "checked_shr"
    };
    // Evaluate both operands once, in source order. Reject counts outside
    // u32 before invoking Rust's width check.
    format!(
        "{{ let (value, n) = ({a}, {b}); u32::try_from(n).ok().and_then(|n| value.{method}(n)).ok_or({error})? }}"
    )
}

pub(super) fn expression<'a>(
    op: &Operator,
    step: &Step,
    ty: impl Fn(usize) -> &'a Ty,
    value: impl Fn(usize) -> String,
    error: impl Fn(&'static str, &'static str) -> String,
) -> Option<String> {
    use Operator::*;
    let float = |i| match ty(i) {
        ty if ty.is_float() => value(i),
        Ty::U8 => format!("f64::from({})", value(i)),
        _ => format!(
            "airr_std::exact_f64({}).ok_or_else(|| {})?",
            value(i),
            error(
                "PrecisionLossError",
                "i64 cannot be represented exactly as f64"
            )
        ),
    };
    let overflow = || error("OverflowError", step.ty.overflow_message());
    Some(match op {
        IsNan | IsFinite if *ty(0) == Ty::I64 => (*op == IsFinite).to_string(),
        IsNan | IsFinite => format!(
            "{}.{}()",
            value(0),
            if *op == IsNan { "is_nan" } else { "is_finite" }
        ),
        Pos => value(0),
        CheckedInteger(..) | SaturatingInteger(_) => {
            format!("({}).{}({})", value(0), op.integer_method()?, value(1))
        }
        WrappingAdd | WrappingSub | WrappingMul | AddOverflows | SubOverflows | MulOverflows => {
            let (method, field) = match op {
                WrappingAdd => ("wrapping_add", ""),
                WrappingSub => ("wrapping_sub", ""),
                WrappingMul => ("wrapping_mul", ""),
                AddOverflows => ("overflowing_add", ".1"),
                SubOverflows => ("overflowing_sub", ".1"),
                MulOverflows => ("overflowing_mul", ".1"),
                _ => unreachable!(),
            };
            format!("({}).{method}({}){field}", value(0), value(1))
        }
        Neg if ty(0).is_float() => format!("(-{})", value(0)),
        Neg => format!("{}.checked_neg().ok_or_else(|| {})?", value(0), overflow()),
        AsF64 => format!("({} as f64)", value(0)),
        CheckedF64 => float(0),
        CheckedI64 if *ty(0) == Ty::Usize => format!("i64::try_from({}).map_err(|_| {})?", value(0), error("PrecisionLossError", "usize is outside the i64 range")),
        CheckedI64 if *ty(0) != Ty::F64 => format!("({} as i64)", value(0)),
        CheckedI64 => format!(
            "{{ let x = {}; if !((i64::MIN as f64)..-(i64::MIN as f64)).contains(&x) {{ return Err({}); }} if x.trunc() != x {{ return Err({}); }} x as i64 }}",
            value(0),
            error("PrecisionLossError", "f64 is outside the finite i64 range"),
            error("PrecisionLossError", "f64 has a fractional part")
        ),
        CheckedLength => format!(
            "{{ let n = {}; if n < 0 {{ return Err({}); }} n }}",
            value(0),
            error("LengthError", "length must be nonnegative")
        ),
        CheckedU8 => format!(
            "u8::try_from({}).map_err(|_| {})?",
            value(0),
            error("OverflowError", "value outside u8 range 0..255")
        ),
        Sqrt => format!("{}.sqrt()", value(0)),
        AbsF64 => format!("{}.abs()", value(0)),
        BitAnd | BitOr | BitXor => {
            let symbol = match op {
                BitAnd => "&",
                BitOr => "|",
                _ => "^",
            };
            format!("({} {symbol} {})", value(0), value(1))
        }
        BitNot | Not => format!("(!{})", value(0)),
        ScalarCast(t) => format!("({} as {t:?})", value(0)),
        LeadingZeros => format!("({}).leading_zeros()", value(0)),
        TrailingZeros => format!("({}).trailing_zeros()", value(0)),
        ShiftLeft | ShiftRight => checked_shift(
            op,
            &value(0),
            &value(1),
            &error("OverflowError", ty(0).shift_message()),
        ),
        Add | Sub | Mul if step.ty.integer_bits().is_some() => {
            let method = match op {
                Add => "add",
                Sub => "sub",
                _ => "mul",
            };
            if step.proven_safe {
                format!("{}.wrapping_{method}({})", value(0), value(1))
            } else {
                format!(
                    "{}.checked_{method}({}).ok_or_else(|| {})?",
                    value(0),
                    value(1),
                    overflow()
                )
            }
        }
        Div | Rem if step.ty.unsigned_bits().is_some() => {
            let method = if *op == Rem { "checked_rem" } else { "checked_div" };
            format!("{}.{method}({}).ok_or_else(|| {})?", value(0), value(1), error("DivisionByZeroError", "integer divisor is zero"))
        }
        Div if step.ty == Ty::I64 && step.proven_safe => format!("({} / {})", value(0), value(1)),
        Div | Rem if step.ty == Ty::I64 => {
            let method = if *op != Rem {
                "checked_div"
            } else {
                "checked_rem"
            };
            let zero = if step.nonzero_divisor() {
                String::new()
            } else {
                format!(
                    "if b == 0 {{ return Err({}); }} ",
                    error("DivisionByZeroError", "integer divisor is zero")
                )
            };
            format!(
                "{{ let b = {}; {zero}{}.{method}(b).ok_or_else(|| {})? }}",
                value(1),
                value(0),
                error("OverflowError", "integer quotient outside i64 range")
            )
        }
        Add | Sub | Mul | Div => {
            let symbol = match op {
                Add => "+",
                Sub => "-",
                Mul => "*",
                _ => "/",
            };
            format!("({} {symbol} {})", float(0), float(1))
        }
        FloatTotalCmp => format!("({}.total_cmp(&{}) as i64)", value(0), value(1)),
        _ => return None,
    })
}
