//! Format integral operands without projecting wide integers through number.
use super::{Emitter, Step, Ty, expression::FAIL, numeric, quote};
use crate::value::FormatSpec;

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
const FIXED: &str = r#"function $fixed(x: number | bigint, places: bigint, site: string, display = false): string {
  if (places < 0n || places > 65535n) return $fail(site + "digits must be between 0 and 65535, received " + places);
  const p = Number(places);
  if (typeof x === "bigint") return String(x) + (p ? "." + "0".repeat(p) : "");
  if (!Number.isFinite(x)) return $float(x, display);
  const negative = x < 0 || Object.is(x, -0);
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, Math.abs(x));
  const bits = view.getBigUint64(0), exponent = bits >> 52n;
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

impl Emitter {
    pub(super) fn fixed(&mut self, step: &Step, x: &str, places: &str, display: bool) -> String {
        self.helpers.extend([FIXED, numeric::FLOAT_TEXT, FAIL]);
        let site = quote(&step.runtime_error("ArgumentError", ""));
        format!("$fixed({x}, {places}, {site}, {display})")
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
            return Some(self.fixed(step, arg, &format!("{p}n"), true));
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
