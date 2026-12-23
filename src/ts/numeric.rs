//! Match the checked scalar operations in aot/numeric.rs. Keep wide values
//! and intermediate integer products exact until after the range check.
use super::{Emitter, Instruction, Step, Ty, expression::FAIL, quote};
use crate::value::{IntOp, Operator, RustNumber::*, Value};

// For signed division and remainder even a nonzero divisor can overflow
// at MIN / -1. Only omit both guards when the full operation is safe.
pub(super) fn plain_division(step: &Step, divisor: &Step) -> bool {
    step.proven_safe
        || match &divisor.instruction {
            Instruction::Literal(Value::I64(n)) => !matches!(n, 0 | -1),
            Instruction::Literal(n) => n.unsigned().is_some_and(|n| n != 0),
            _ => false,
        }
}

pub(super) fn float_literal(n: f64) -> String {
    if n.is_infinite() {
        return if n.is_sign_negative() {
            "-Infinity"
        } else {
            "Infinity"
        }
        .into();
    }
    format!("{n:?}")
}

// Composite values and format strings need Rust's Debug and Display forms.
// Standalone numbers go straight to the console.
pub(super) const FLOAT_TEXT: &str = r#"function $float(n: number, display = false, single = false): string {
  if (Number.isNaN(n)) return "NaN";
  if (!Number.isFinite(n)) return n < 0 ? "-inf" : "inf";
  if (Object.is(n, -0)) return display ? "-0" : "-0.0";
  const x = Math.abs(n);
  if (!display && (x >= 1e16 || (x > 0 && x < 1e-4))) return n.toExponential().replace("e+", "e");
  if (single) {
    for (let d = 1; d <= 9; d++) {
      const short = Number(n.toPrecision(d));
      if (Math.fround(short) === n) { n = short; break; }
    }
  }
  const text = String(n);
  if (text.includes("e")) {
    const [digits, exp] = String(Math.abs(n)).split("e");
    const raw = digits!.replace(".", "");
    const point = 1 + Number(exp);
    return (n < 0 ? "-" : "") + (point <= 0
      ? "0." + "0".repeat(-point) + raw : raw.padEnd(point, "0"));
  }
  const dot = text.indexOf(".");
  // At a decimal midpoint Rust chooses the larger magnitude. JS toString
  // uses ties to even, but toFixed with the same digit count breaks ties up.
  if (dot >= 0) return n.toFixed(text.length - dot - 1);
  return display ? text : text + ".0";
}"#;

const I64: &str = r#"function $checkedI64(value: bigint, message: string): bigint {
  return BigInt.asIntN(64, value) === value ? value : $fail(message);
}"#;

const SATURATE: &str = r#"function $saturateI64(value: bigint): bigint {
  if (value < -9223372036854775808n) return -9223372036854775808n;
  if (value > 9223372036854775807n) return 9223372036854775807n;
  return value;
}"#;

const EXACT: &str = r#"function $exact(n: bigint, message: string): number {
  const x = Number(n);
  return BigInt(x) === n ? x : $fail(message);
}"#;

pub(super) const FLOAT_BITS: &str = r#"const $bits = new DataView(new ArrayBuffer(8));
function $floatBits(x: number): bigint {
  $bits.setFloat64(0, x);
  return $bits.getBigInt64(0);
}"#;

// Rounding is monotone. Only tied bounds (including two overflows) need
// an exact comparison. Every finite double is an integer times 2^-1074.
const CLOSE: &str = r#"function $assertClose(a: number, b: number, relative: number, epsilon: number, site: string): null {
  if (!Number.isFinite(epsilon) || epsilon < 0)
    return $fail(site + "epsilon must be finite and nonnegative, received " + epsilon);
  if (!Number.isFinite(relative) || relative < 0)
    return $fail(site + "max_relative must be finite and nonnegative, received " + relative);
  if (a === b) return null;
  if (Number.isFinite(a) && Number.isFinite(b)) {
    const distance = Math.abs(a - b), high = Math.max(Math.abs(a), Math.abs(b));
    const bound = Math.max(epsilon, relative * high);
    if (distance < bound) return null;
    if (distance === bound) {
      const units = (x: number) => {
        const bits = $floatBits(Math.abs(x)), exp = bits >> 52n;
        const n = exp ? ((bits & 0xfffffffffffffn) | (1n << 52n)) << (exp - 1n) : bits;
        return x < 0 ? -n : n;
      };
      const diff = units(Math.max(a, b)) - units(Math.min(a, b));
      if (diff <= units(epsilon) || (diff << 1074n) <= units(relative) * units(high)) return null;
    }
  }
  return $fail(site + "expected " + b + ", actual " + a + ", epsilon " + epsilon + ", max_relative " + relative);
}"#;

const ULPS: &str = r#"function $assertUlps(a: number, b: number, limit: bigint, site: string): null {
  if (limit < 0n) return $fail(site + "max_ulps must be nonnegative, received " + limit);
  if (a === b) return null;
  let distance = "undefined";
  if (Number.isFinite(a) && Number.isFinite(b)) {
    const rank = (x: number) => x < 0 ? -$floatBits(-x) : $floatBits(Math.abs(x));
    const gap = rank(Math.max(a, b)) - rank(Math.min(a, b));
    if (gap <= limit) return null;
    distance = String(gap);
  }
  return $fail(site + "expected " + b + ", actual " + a + ", ULP distance " + distance + ", max_ulps " + limit);
}"#;

const ZEROS: &str = r#"function $zeros(n: bigint, width: number, leading: boolean): number {
  const bits = BigInt.asUintN(width, n);
  if (bits === 0n) return width;
  return leading ? width - bits.toString(2).length : (bits & -bits).toString(2).length - 1;
}"#;

const FLOAT_TO_INT: &str = r#"function $floatToInt(n: number, bits: number, signed: boolean): bigint {
  if (Number.isNaN(n)) return 0n;
  const limit = 1n << BigInt(signed ? bits - 1 : bits);
  const min = signed ? -limit : 0n;
  if (n <= min) return min;
  if (n >= limit) return limit - 1n;
  return BigInt(Math.trunc(n));
}"#;

// Converting a bigint to number first can round it onto an f32 midpoint.
// Round the magnitude to 24 significant bits before converting to number.
const INT_TO_F32: &str = r#"function $intToF32(n: bigint): number {
  const x = n < 0n ? -n : n;
  const shift = BigInt(x.toString(2).length - 24);
  if (shift <= 0n) return Number(n);
  const high = x >> shift, rest = x - (high << shift);
  const half = 1n << (shift - 1n);
  const rounded = rest > half || (rest === half && (high & 1n) !== 0n) ? high + 1n : high;
  return Math.fround(Number((n < 0n ? -rounded : rounded) << shift));
}"#;

pub(super) fn width(ty: &Ty) -> Option<u32> {
    // The portable backend always uses 64-bit pointer widths, even in wasm.
    Some(match ty {
        Ty::I64 | Ty::Usize | Ty::RustNumber(Isize | U64) => 64,
        Ty::U8 | Ty::RustNumber(I8) => 8,
        Ty::RustNumber(I16 | U16) => 16,
        Ty::RustNumber(I32 | U32) => 32,
        Ty::RustNumber(I128 | U128) => 128,
        _ => return None,
    })
}

impl Emitter {
    pub(super) fn numeric(
        &mut self,
        step: &Step,
        op: &Operator,
        ids: &[usize],
        steps: &[Step],
    ) -> Option<String> {
        use Operator::*;
        let first = *ids.first()?;
        let input = &steps[first].ty;
        let a = super::operand(first);
        let fail = |kind, why: &str| format!("$fail({})", quote(&step.runtime_error(kind, why)));
        let mut promote = |i: usize| {
            let id = ids[i];
            if steps[id].ty == Ty::I64 {
                if let Instruction::Literal(Value::I64(n)) = steps[id].instruction
                    && crate::host_std::exact_f64(n).is_some()
                {
                    return format!("Number({})", super::operand(id));
                }
                self.helpers.extend([EXACT, FAIL]);
                let message = quote(&step.runtime_error(
                    "PrecisionLossError",
                    "i64 cannot be represented exactly as f64",
                ));
                format!("$exact({}, {message})", super::operand(id))
            } else {
                super::operand(id)
            }
        };
        match op {
            Pos => return Some(a),
            ScalarCast(t) if input == t => return Some(a),
            ScalarCast(Ty::Char) => return Some(format!("String.fromCodePoint({a})")),
            ScalarCast(Ty::F64) => return Some(format!("Number({a})")),
            ScalarCast(Ty::RustNumber(F32)) => {
                if width(input).is_some_and(|bits| bits >= 64) {
                    self.helpers.insert(INT_TO_F32);
                    return Some(format!("$intToF32({a})"));
                }
                return Some(format!("Math.fround({a})"));
            }
            AsF64 => return Some(format!("Number({a})")),
            CheckedF64 => return Some(promote(0)),
            AssertAbsDiffEq | AssertRelativeEq | AssertUlpsEq => {
                let (a, b) = (promote(0), promote(1));
                let site = quote(&step.runtime_error("AssertionError", ""));
                let (helper, expression) = if *op == AssertUlpsEq {
                    let limit = super::operand(ids[2]);
                    (ULPS, format!("$assertUlps({a}, {b}, {limit}, {site})"))
                } else {
                    let (relative, epsilon) = if *op == AssertAbsDiffEq {
                        ("0".into(), promote(2))
                    } else {
                        (
                            promote(2),
                            if ids.len() == 4 {
                                promote(3)
                            } else {
                                "0".into()
                            },
                        )
                    };
                    (
                        CLOSE,
                        format!("$assertClose({a}, {b}, {relative}, {epsilon}, {site})"),
                    )
                };
                self.helpers.extend([helper, FLOAT_BITS, FAIL]);
                return Some(expression);
            }
            Neg if step.ty.is_float() => return Some(format!("-{a}")),
            Add | Sub | Mul | Div if step.ty.is_float() => {
                let sign = match op {
                    Add => "+",
                    Sub => "-",
                    Mul => "*",
                    _ => "/",
                };
                let expr = format!("{} {sign} {}", promote(0), promote(1));
                return Some(if step.ty == Ty::RustNumber(F32) {
                    format!("Math.fround({expr})")
                } else {
                    expr
                });
            }
            IsNan | IsFinite if *input == Ty::I64 => return Some((*op == IsFinite).to_string()),
            IsNan => return Some(format!("Number.isNaN({a})")),
            IsFinite => return Some(format!("Number.isFinite({a})")),
            Sqrt => return Some(format!("Math.sqrt({a})")),
            AbsF64 => return Some(format!("Math.abs({a})")),
            CheckedI64 => {
                let loss = |why| fail("PrecisionLossError", why);
                self.helpers.insert(FAIL);
                return Some(match input {
                    Ty::F64 => format!(
                        "!({a} >= -(2 ** 63) && {a} < 2 ** 63) ? {} : !Number.isInteger({a}) ? {} : BigInt({a})",
                        loss("f64 is outside the finite i64 range"),
                        loss("f64 has a fractional part")
                    ),
                    Ty::Usize => format!(
                        "{a} >= 1n << 63n ? {} : {a}",
                        loss("usize is outside the i64 range")
                    ),
                    Ty::Char => format!("BigInt({a}.codePointAt(0)!)"),
                    _ => format!("BigInt({a})"),
                });
            }
            CheckedLength => {
                self.helpers.insert(FAIL);
                return Some(format!(
                    "{a} < 0n ? {} : {a}",
                    fail("LengthError", "length must be nonnegative")
                ));
            }
            CheckedU8 => {
                self.helpers.insert(FAIL);
                return Some(format!(
                    "{a} < 0 || {a} > 255 ? {} : Number({a})",
                    fail("OverflowError", "value outside u8 range 0..255")
                ));
            }
            _ => {}
        }

        let target = if let ScalarCast(t) = op { t } else { input };
        let bits = width(target)?;
        let signed = matches!(
            target,
            Ty::I64 | Ty::RustNumber(I8 | I16 | I32 | Isize | I128)
        );
        let cast = if signed { "asIntN" } else { "asUintN" };
        let wrap = |expr: &str| format!("BigInt.{cast}({bits}, {expr})");
        let store = |expr: String| {
            if bits < 64 {
                format!("Number({expr})")
            } else {
                expr
            }
        };
        let operand = |id: usize| {
            if width(&steps[id].ty)? < 64 {
                Some(format!("BigInt({})", super::operand(id)))
            } else {
                Some(super::operand(id))
            }
        };
        if matches!(op, ScalarCast(_)) {
            return Some(store(match input {
                Ty::F64 | Ty::RustNumber(F32) => {
                    self.helpers.insert(FLOAT_TO_INT);
                    format!("$floatToInt({a}, {bits}, {signed})")
                }
                Ty::Char => wrap(&format!("BigInt({a}.codePointAt(0)!)")),
                Ty::Bool => wrap(&format!("BigInt({a})")),
                _ => wrap(&operand(first)?),
            }));
        }
        let a = operand(first)?;
        match op {
            BitNot | Not => return Some(store(wrap(&format!("~{a}")))),
            LeadingZeros | TrailingZeros => {
                self.helpers.insert(ZEROS);
                return Some(format!("$zeros({a}, {bits}, {})", *op == LeadingZeros));
            }
            _ => {}
        }
        let b = if *op == Neg {
            String::new()
        } else {
            operand(*ids.get(1)?)?
        };
        let sign = match op {
            ShiftLeft | ShiftRight => {
                let sign = if *op == ShiftLeft { "<<" } else { ">>" };
                let result = store(wrap(&format!("{a} {sign} {b}")));
                if step.proven_safe {
                    return Some(result);
                }
                self.helpers.insert(FAIL);
                return Some(format!(
                    "{b} < 0n || {b} >= {bits}n ? {} : {result}",
                    fail("OverflowError", input.shift_message())
                ));
            }
            BitOr | BitAnd | BitXor => {
                let sign = match op {
                    BitOr => "|",
                    BitAnd => "&",
                    _ => "^",
                };
                return Some(store(format!("{a} {sign} {b}")));
            }
            Div | Rem => {
                let sign = if *op == Div { "/" } else { "%" };
                if plain_division(step, &steps[ids[1]]) {
                    return Some(store(format!("{a} {sign} {b}")));
                }
                self.helpers.insert(FAIL);
                let zero = fail("DivisionByZeroError", "integer divisor is zero");
                let overflow = if signed {
                    format!(
                        "{a} === -9223372036854775808n && {b} === -1n ? {} : ",
                        fail("OverflowError", "integer quotient outside i64 range")
                    )
                } else {
                    String::new()
                };
                return Some(store(format!(
                    "{b} === 0n ? {zero} : {overflow}{a} {sign} {b}"
                )));
            }
            CheckedInteger(int, _) | SaturatingInteger(int) => match int {
                IntOp::Add => "+",
                IntOp::Sub => "-",
                IntOp::Mul => "*",
            },
            Add | WrappingAdd | AddOverflows => "+",
            Sub | WrappingSub | SubOverflows => "-",
            Mul | WrappingMul | MulOverflows => "*",
            Neg => "",
            _ => return None,
        };
        let expr = if *op == Neg {
            format!("-{a}")
        } else {
            format!("{a} {sign} {b}")
        };
        let wrapped = wrap(&expr);
        Some(match op {
            WrappingAdd | WrappingSub | WrappingMul => store(wrapped),
            AddOverflows | SubOverflows | MulOverflows => format!("{wrapped} !== {expr}"),
            CheckedInteger(..) => format!(
                r#"{wrapped} !== {expr} ? {{ tag: "None" }} : {{ tag: "Some", value: {} }}"#,
                store(expr.clone())
            ),
            SaturatingInteger(_) if signed && bits == 64 => {
                self.helpers.insert(SATURATE);
                format!("$saturateI64({expr})")
            }
            SaturatingInteger(_) => {
                let (min, max) = if signed {
                    (i64::MIN as i128, i64::MAX as i128)
                } else {
                    (0, (1i128 << bits) - 1)
                };
                store(format!(
                    "{expr} < {min}n ? {min}n : {expr} > {max}n ? {max}n : {expr}"
                ))
            }
            // The checker proves bounds from literals, branch conditions,
            // contracts or an explicit overflow test on the incoming edge.
            Add | Sub | Mul | Neg if step.proven_safe => store(expr),
            _ if signed && bits == 64 => {
                self.helpers.extend([FAIL, I64]);
                let message = quote(&step.runtime_error("OverflowError", input.overflow_message()));
                format!("$checkedI64({expr}, {message})")
            }
            _ => {
                self.helpers.insert(FAIL);
                store(format!(
                    "{wrapped} === {expr} ? {expr} : {}",
                    fail("OverflowError", input.overflow_message())
                ))
            }
        })
    }
}
