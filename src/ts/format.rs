//! Fold known text and floating assertions at emission time.
use super::{
    Emit, Emitter, Instruction, Step, Ty, expression::FAIL, locals::scalar, numeric, quote,
};
use crate::value::{FormatSpec, LimitedText, Operator, Value};
use std::{
    collections::BTreeMap,
    fmt::{self, Write},
};

const PAD: &str = r#"function $padNumber(head: string, digits: string, width: number, align: string, fill: string, zero: boolean): string {
  const count = width - head.length - digits.length;
  if (count <= 0) return head + digits;
  if (zero) return head + "0".repeat(count) + digits;
  const left = align === "<" ? 0 : align === "^" ? Math.floor(count / 2) : count;
  return fill.repeat(left) + head + digits + fill.repeat(count - left);
}"#;

const INTEGER: &str = r#"function $formatInt(n: bigint, bits: number, kind: string, precision: number,
    plus: boolean, alt: boolean, width: number, align: string, fill: string, zero: boolean): string {
  let head = plus ? "+" : "", digits: string;
  const radix = kind === "b" ? 2 : kind === "o" ? 8 : kind === "x" || kind === "X" ? 16 : 10;
  if (radix !== 10) {
    if (alt) head += "0" + kind.toLowerCase();
    digits = BigInt.asUintN(bits, n).toString(radix);
    if (kind === "X") digits = digits.toUpperCase();
  } else {
    if (n < 0n) { head = "-"; n = -n; }
    digits = String(n);
    if (kind === "e" || kind === "E") {
      let exp = digits.length - 1;
      if (precision < 0) {
        digits = digits.replace(/0+$/, "") || "0";
      } else {
        if (precision < exp) {
          const scale = 10n ** BigInt(exp - precision);
          const base = n / scale, twice = 2n * (n % scale);
          digits = String(base + (twice > scale || (twice === scale && (base & 1n) !== 0n) ? 1n : 0n));
          if (digits.length > precision + 1) { exp++; digits = digits.slice(0, -1); }
        }
        digits = digits.padEnd(precision + 1, "0");
      }
      if (digits.length > 1) digits = digits.slice(0, 1) + "." + digits.slice(1);
      digits += kind + exp;
    }
  }
  return $padNumber(head, digits, width, align, fill, zero);
}"#;

// JS toFixed rounds midpoints up, caps precision at 100 and switches to
// exponents for large inputs. Scale the exact binary value and round once.
const FIXED: &str = r#"function $fixed(x: number | bigint, places: bigint, site: string): string {
  if (places < 0n || places > 65535n) return $fail(site + "digits must be between 0 and 65535, received " + places);
  const p = Number(places);
  if (typeof x === "bigint") return String(x) + (p ? "." + "0".repeat(p) : "");
  if (!Number.isFinite(x)) return Number.isNaN(x) ? "NaN" : x < 0 ? "-inf" : "inf";
  const negative = x < 0 || Object.is(x, -0);
  const bits = $floatBits(Math.abs(x)), exponent = bits >> 52n;
  const mantissa = (bits & ((1n << 52n) - 1n)) + (exponent ? 1n << 52n : 0n);
  const shift = (exponent || 1n) - 1075n;
  const used = Math.min(p, 1074);
  const scaled = mantissa * 10n ** BigInt(used);
  let whole = scaled << shift;
  if (shift < 0n) {
    const divisor = 1n << -shift;
    const twice = 2n * (scaled % divisor);
    if (twice > divisor || (twice === divisor && (whole & 1n) !== 0n)) whole++;
  }
  const digits = String(whole).padStart(used + 1, "0");
  const point = digits.length - used;
  return (negative ? "-" : "") + digits.slice(0, point) + (p ? "." + digits.slice(point) + "0".repeat(p - used) : "");
}"#;

fn write_vector<'a>(
    out: &mut impl Write,
    items: &[usize],
    value: impl Fn(usize) -> Option<&'a Value>,
) -> fmt::Result {
    out.write_char('[')?;
    for (n, &id) in items.iter().enumerate() {
        if n > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{}", value(id).ok_or(fmt::Error)?)?;
    }
    out.write_char(']')
}

// Follow checked value IDs, never source names. A loop argument, a call or
// an update does not inherit the value that happened to precede it.
pub(super) fn constants(
    steps: &[Step],
    uses: &mut [usize],
    emit: &mut [Emit],
) -> BTreeMap<usize, String> {
    use Operator::*;
    let mut origin: Vec<_> = (0..steps.len()).collect();
    let mut strings = BTreeMap::new();
    let mut folded = BTreeMap::new();
    for (id, step) in steps.iter().enumerate() {
        if step.analysis_only {
            continue;
        }
        if let Instruction::Alias(input) = step.instruction {
            origin[id] = origin[input];
            continue;
        }
        let Instruction::Apply(op, ids) = &step.instruction else {
            continue;
        };
        let value = |i: usize| {
            let i = origin[i];
            match &steps[i].instruction {
                Instruction::Literal(v) => Some(v),
                _ => strings.get(&i),
            }
        };
        if matches!(op, AssertAbsDiffEq | AssertRelativeEq | AssertUlpsEq) {
            if let Some(args) = ids.iter().map(|&i| value(i)).collect::<Option<Vec<_>>>() {
                // A failed assertion still runs in its original branch, after
                // earlier effects and before any following statements.
                match op.check_tolerance(&args, step.pos) {
                    Ok(()) => emit[id] = Emit::Skip,
                    Err(error) => {
                        folded.insert(id, quote(&error.at(&step.artifact_source)));
                    }
                }
            }
            continue;
        }
        let mut text = String::new();
        // Do not expand a large precision or repeated field into more
        // source than the formatter we would otherwise include.
        let mut out = LimitedText {
            text: &mut text,
            limit: FIXED.len(),
        };
        let written = match op {
            Print => {
                let input = &steps[origin[ids[0]]];
                match value(ids[0]) {
                    Some(v @ (Value::F64(_) | Value::F32(_))) => {
                        if let Some(number) = super::expression::literal(v) {
                            folded.insert(id, number);
                        }
                        continue;
                    }
                    Some(v @ (Value::String(_) | Value::Char(_))) => write!(out, "{v}"),
                    Some(v @ Value::Vector(el, _)) if scalar(&el.ty()) => write!(out, "{v}"),
                    _ if let Instruction::Apply(Vector, items) = &input.instruction
                        && matches!(&input.ty, Ty::Vector(el) if scalar(&el.ty())) =>
                    {
                        write_vector(&mut out, items, value)
                    }
                    _ => continue,
                }
            }
            FormatFixed => {
                let Some(Value::I64(n)) = value(ids[1]) else {
                    continue;
                };
                // Invalid precision must still fail at the original call site.
                let Ok(digits) = crate::host_std::fixed_digits(*n) else {
                    continue;
                };
                match value(ids[0]) {
                    Some(Value::F64(bits)) => write!(out, "{:.digits$}", f64::from_bits(*bits)),
                    Some(Value::I64(x)) if digits == 0 => write!(out, "{x}"),
                    Some(Value::I64(x)) => write!(out, "{x}.{:0<digits$}", ""),
                    _ => continue,
                }
            }
            Format(plan) | PrintFormatted(_, plan) => {
                let Some(args) = ids.iter().map(|&i| value(i)).collect::<Option<Vec<_>>>() else {
                    continue;
                };
                plan.write(&mut out, args.into_iter())
            }
            _ => continue,
        };
        if written.is_ok() {
            folded.insert(id, quote(&text));
            if matches!(op, FormatFixed | Format(_)) {
                strings.insert(id, Value::String(text.into()));
            }
        }
    }

    if folded.is_empty() && !emit.contains(&Emit::Skip) {
        return folded;
    }
    // Drop only the pure producers whose last use was just folded. A print
    // used as an expression still returns its operand after writing it.
    for (id, step) in steps.iter().enumerate().rev() {
        let returns_input =
            uses[id] != 0 && matches!(step.instruction, Instruction::Apply(Print, _));
        if step.analysis_only
            || returns_input
            || emit[id] != Emit::Skip && !folded.contains_key(&id)
        {
            continue;
        }
        for &arg in step.instruction.inputs() {
            uses[arg] -= 1;
            if uses[arg] == 0
                && (matches!(
                    steps[arg].instruction,
                    Instruction::Literal(_) | Instruction::Alias(_) | Instruction::Apply(Vector, _)
                ) || strings.contains_key(&arg))
            {
                emit[arg] = Emit::Skip;
            }
        }
    }
    folded
}

impl Emitter {
    pub(super) fn fixed(&mut self, step: &Step, x: &str, places: &str) -> String {
        self.helpers.extend([numeric::FLOAT_BITS, FIXED, FAIL]);
        let site = quote(&step.runtime_error("ArgumentError", ""));
        format!("$fixed({x}, {places}, {site})")
    }

    pub(super) fn format_value(
        &mut self,
        step: &Step,
        ty: &Ty,
        arg: &str,
        spec: &FormatSpec,
    ) -> Option<String> {
        if spec == &FormatSpec::default() {
            return Some(match ty {
                Ty::F64 => {
                    self.helpers.insert(numeric::FLOAT_TEXT);
                    format!("$float({arg}, true)")
                }
                Ty::String | Ty::Char | Ty::Bool => format!("String({arg})"),
                Ty::I64 | Ty::Usize | Ty::U8 | Ty::RustNumber(_) => self.display(ty, arg),
                _ => return None,
            });
        }
        if *ty == Ty::F64
            && let Some(p) = spec.precision
            && *spec
                == (FormatSpec {
                    precision: Some(p),
                    ..Default::default()
                })
        {
            return Some(self.fixed(step, arg, &format!("{p}n")));
        }
        let bits = numeric::width(ty)?;
        let kind = quote(spec.kind.trim_end_matches('?'));
        let precision = spec.precision.map_or(-1, i32::from);
        let plus = spec.sign == Some('+');
        let alt = spec.alternate;
        let width = spec.width.unwrap_or(0);
        let align = quote(&spec.align.unwrap_or('>').to_string());
        let fill = quote(&spec.fill.unwrap_or(' ').to_string());
        let zero = spec.zero_pad;
        self.helpers.extend([INTEGER, PAD]);
        Some(format!(
            "$formatInt(BigInt({arg}), {bits}, {kind}, {precision}, {plus}, {alt}, {width}, {align}, {fill}, {zero})"
        ))
    }
}
