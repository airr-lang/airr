//! Operations on Unicode scalars, decimal integers and natural numbers.
use super::{Emitter, Step, expression::FAIL, quote};
use crate::value::{BigOp, CharOp, NatOp, Operator};

const WIDTH: &str = r#"function $utf8Width(cp: number): number {
  return cp < 128 ? 1 : cp < 2048 ? 2 : cp < 65536 ? 3 : 4;
}"#;

// Keep a UTF-16 position per call site so a forward scan is linear. The AirR
// iterator still owns its UTF-8 byte offset, including after a copy or rewind.
const CURSOR: &str = r#"function $charCursor() {
  let source = "", unit = 0, byte = 0;
  return (text: string, offset: bigint): [bigint, string] => {
    const target = Number(offset);
    if (text !== source || target < byte) {
      source = text;
      unit = byte = 0;
    }
    while (unit < text.length && byte <= target) {
      const start = byte, cp = text.codePointAt(unit)!;
      byte += $utf8Width(cp);
      unit += cp < 65536 ? 1 : 2;
      if (start === target) return [BigInt(byte), String.fromCodePoint(cp)];
    }
    return [-1n, "\0"];
  };
}"#;

// The second result is the IntErrorKind tag used by std::i64 and std::usize.
// Check each digit before consuming the next one, including on very long input.
const PARTS: &str = r#"function $parseParts(s: string, signed: boolean): [bigint, bigint] {
  if (s.length === 0) return [0n, 1n];
  const negative = signed && s[0] === "-";
  const start = negative || s[0] === "+" ? 1 : 0;
  if (start === s.length) return [0n, 2n];
  const max = signed ? (negative ? 1n << 63n : (1n << 63n) - 1n) : (1n << 64n) - 1n;
  let n = 0n;
  for (let i = start; i < s.length; i++) {
    const digit = s.charCodeAt(i) - 48;
    if (digit < 0 || digit > 9) return [0n, 2n];
    n = 10n * n + BigInt(digit);
    if (n > max) return [0n, negative ? 4n : 3n];
  }
  return [negative ? -n : n, 0n];
}"#;

const PARSE: &str = r#"function $parseInt(s: string, site: string): bigint {
  const [n, error] = $parseParts(s, true);
  if (!error) return n;
  const why = ["", "cannot parse integer from empty string", "invalid digit found in string",
    "number too large to fit in target type", "number too small to fit in target type"];
  return $fail(site + "invalid i64 " + $debugText(s, '"') + ": " + why[Number(error)]);
}"#;

const FLOAT: &str = r#"function $parseFloat(s: string, site: string): number {
  if (/^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$/.test(s)) return Number(s);
  if (/^[+-]?inf(?:inity)?$/i.test(s)) return s[0] === "-" ? -Infinity : Infinity;
  if (/^[+-]?nan$/i.test(s)) return s[0] === "-" ? -NaN : NaN;
  const why = s.length === 0 ? "cannot parse float from empty string" : "invalid float literal";
  return $fail(site + "invalid f64 " + $debugText(s, '"') + ": " + why);
}"#;

const BIG: &str = r#"function $parseBig(s: string, site: string): bigint {
  const digits = s[0] === "-" || s[0] === "+" ? s.slice(1) : s;
  if (!digits.length) return $fail(site + "cannot parse integer from empty string");
  if (digits[0] === "_" || /[^0-9_]/.test(digits)) return $fail(site + "invalid digit found in string");
  const magnitude = BigInt(digits.replace(/_/g, ""));
  return s[0] === "-" ? -magnitude : magnitude;
}"#;

impl Emitter {
    pub(super) fn character(&mut self, op: CharOp, id: usize, a: &str, b: &str) -> String {
        match op {
            CharOp::Next => {
                self.helpers.extend([WIDTH, CURSOR]);
                format!("$next{id}({a}, {b})")
            }
            CharOp::ToString => a.to_owned(),
            CharOp::LenUtf8 => {
                self.helpers.insert(WIDTH);
                format!("BigInt($utf8Width({a}.codePointAt(0)!))")
            }
            CharOp::IsAsciiAlphabetic => format!("/[A-Za-z]/.test({a})"),
            CharOp::IsAsciiAlphanumeric => format!("/[A-Za-z0-9]/.test({a})"),
            CharOp::IsAlphabetic => format!(r"/\p{{Alphabetic}}/u.test({a})"),
            CharOp::IsAlphanumeric => format!(r"/[\p{{Alphabetic}}\p{{Number}}]/u.test({a})"),
        }
    }

    pub(super) fn parse_number(&mut self, step: &Step, op: &Operator, a: &str) -> String {
        if *op == Operator::ParseFloat {
            self.helpers
                .extend([FLOAT, FAIL, super::expression::DEBUG_TEXT]);
            let site = quote(&step.runtime_error("ParseError", ""));
            return format!("$parseFloat({a}, {site})");
        }
        self.helpers.insert(PARTS);
        if *op == Operator::ParseInt {
            self.helpers
                .extend([PARSE, FAIL, super::expression::DEBUG_TEXT]);
            let site = quote(&step.runtime_error("ParseError", ""));
            format!("$parseInt({a}, {site})")
        } else {
            format!("$parseParts({a}, {})", *op == Operator::ParseIntParts)
        }
    }

    pub(super) fn bigint(&mut self, step: &Step, op: BigOp, a: &str, b: &str) -> String {
        use BigOp::*;
        let sign = match op {
            Parse => {
                self.helpers.extend([BIG, FAIL]);
                let site = quote(&step.runtime_error("ParseError", ""));
                return format!("$parseBig({a}, {site})");
            }
            FromInt => return a.into(),
            Text => return format!("String({a})"),
            Neg => return format!("-{a}"),
            Div | Rem => {
                self.helpers.insert(FAIL);
                let error =
                    quote(&step.runtime_error("DivisionByZeroError", "integer division by zero"));
                let sign = if op == Div { "/" } else { "%" };
                return format!("{b} === 0n ? $fail({error}) : {a} {sign} {b}");
            }
            Add => "+",
            Sub => "-",
            Mul => "*",
            Eq => "===",
            Ne => "!==",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
        };
        format!("{a} {sign} {b}")
    }

    pub(super) fn natural(&mut self, step: &Step, op: NatOp, a: &str, b: &str) -> String {
        use NatOp::*;
        let sign = match op {
            Tag => return format!("{a} === 0n ? 0n : 1n"),
            Even => return format!("({a} & 1n) === 0n"),
            Succ => return format!("{a} + 1n"),
            Pred => return format!("{a} === 0n ? 0n : {a} - 1n"),
            Sub => return format!("{a} < {b} ? 0n : {a} - {b}"),
            Rem => return format!("{b} === 0n ? {a} : {a} % {b}"),
            FromIndex | ToIndex => {
                self.helpers.insert(FAIL);
                let (test, why) = if op == ToIndex {
                    (
                        format!("{a} >= 1n << 64n"),
                        "checked Nat index exceeds usize",
                    )
                } else {
                    (format!("{a} < 0n"), "negative Nat index")
                };
                let error = quote(&step.runtime_error("OverflowError", why));
                return format!("{test} ? $fail({error}) : {a}");
            }
            Add => "+",
            Mul => "*",
            Eq => "===",
            Ne => "!==",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
        };
        format!("{a} {sign} {b}")
    }
}
