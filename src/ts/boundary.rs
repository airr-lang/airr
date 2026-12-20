//! JS callers, inline expressions and imported adapters use the same value
//! conversions. No JS object or array is retained as AirR storage.
use super::{Emitter, RustNumber, Ty, exports, payload, quote, shape, type_name};
use std::fmt::Write;

const SMALL: &str = r#"function $integer(n: unknown, min: number, max: number, name: string): number {
  if (typeof n !== "number") throw new TypeError("expected number");
  if (!Number.isInteger(n) || n < min || n > max) throw new RangeError("outside " + name);
  return n === 0 ? 0 : n;
}"#;

const WIDE: &str = r#"function $wide(n: unknown, signed: boolean, bits: number, name: string): bigint {
  if (typeof n !== "bigint") throw new TypeError("expected bigint");
  if ((signed ? BigInt.asIntN(bits, n) : BigInt.asUintN(bits, n)) !== n) throw new RangeError("outside " + name);
  return n;
}"#;

const FLOAT: &str = r#"function $number(n: unknown): number {
  if (typeof n !== "number") throw new TypeError("expected number");
  return n;
}"#;

const SINGLE: &str = "function $single(n: unknown): number { return Math.fround($number(n)); }";

const BIG: &str = r#"function $bigint(n: unknown, natural: boolean): bigint {
  if (typeof n !== "bigint") throw new TypeError("expected bigint");
  if (natural && n < 0n) throw new RangeError("outside Nat");
  return n;
}"#;

const CHAR: &str = r#"function $char(n: unknown): string {
  const s = $string(n);
  if (Array.from(s).length !== 1) throw new TypeError("expected one Unicode scalar");
  return s;
}"#;

const FIELD: &str = r#"function $field(v: object, key: string | number): unknown {
  if (!Object.hasOwn(v, key)) {
    if (typeof key === "number") throw new TypeError("missing array element at index " + key);
    throw new TypeError("missing field " + key);
  }
  return Reflect.get(v, key);
}"#;

pub(super) const ARRAY_LENGTH: &str = r#"function $arrayLength(v: unknown[]): number {
  const size = v.length;
  if (!Number.isInteger(size) || size < 0 || size > 4294967295) throw new RangeError("invalid array length");
  return size;
}"#;

const ARRAY: &str = r#"function $array(v: unknown, length?: number): unknown[] {
  if (!Array.isArray(v)) throw new TypeError("expected array");
  const size = $arrayLength(v);
  if (length !== undefined && size !== length) throw new RangeError("expected array of length " + length);
  const items: unknown[] = [];
  for (let i = 0; i < size; i++) items.push($field(v, i));
  return items;
}"#;

// Convert only the fresh snapshot. Reading all own properties first keeps
// getters on nested elements from changing which outer elements we validate.
const ITEMS: &str = r#"function $convertItems<T>(items: unknown[], convert: (item: unknown) => T): asserts items is T[] {
  for (let i = 0; i < items.length; i++) items[i] = convert(items[i]);
}"#;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Direction {
    IntoAirR,
    IntoJs,
}

impl Emitter {
    pub(super) fn input(&mut self, ty: &Ty, value: &str) -> Option<String> {
        self.convert(ty, value, Direction::IntoAirR)
    }

    pub(super) fn output(&mut self, ty: &Ty, value: &str) -> Option<String> {
        self.convert(ty, value, Direction::IntoJs)
    }

    /// The caller checks public visibility before asking for a conversion.
    fn convert(&mut self, ty: &Ty, value: &str, dir: Direction) -> Option<String> {
        use RustNumber::*;
        let read = dir == Direction::IntoAirR;
        if !matches!(
            ty,
            Ty::Vector(_) | Ty::Hash(_) | Ty::Struct(_) | Ty::Enum(_)
        ) {
            if !read {
                return Some(value.to_owned());
            }
            let (helper, cast) = match ty {
                Ty::Closure(c) if matches!(c.0.code, crate::value::Code::TsCallback(..)) => {
                    (super::callback::CALLABLE, "$callable")
                }
                Ty::String => (exports::STRING, "$string"),
                Ty::Char => {
                    self.helpers.insert(exports::STRING);
                    (CHAR, "$char")
                }
                Ty::Bool => (exports::BOOL, "$bool"),
                Ty::Null => (
                    r#"function $null(v: unknown): null {
  if (v !== null) throw new TypeError("expected null");
  return null;
}"#,
                    "$null",
                ),
                Ty::F64 => (FLOAT, "$number"),
                Ty::BigInt | Ty::Nat => {
                    self.helpers.insert(BIG);
                    return Some(format!("$bigint({value}, {})", *ty == Ty::Nat));
                }
                Ty::RustNumber(F32) => {
                    self.helpers.insert(FLOAT);
                    (SINGLE, "$single")
                }
                Ty::I64 | Ty::Usize | Ty::RustNumber(Isize | U64 | I128 | U128) => {
                    self.helpers.insert(WIDE);
                    let signed = matches!(ty, Ty::I64 | Ty::RustNumber(Isize | I128));
                    let bits = if matches!(ty, Ty::RustNumber(I128 | U128)) {
                        128
                    } else {
                        64
                    };
                    return Some(format!(r#"$wide({value}, {signed}, {bits}, "{ty:?}")"#));
                }
                _ => {
                    let (lo, hi): (i64, i64) = match ty {
                        Ty::U8 => (0, 255),
                        Ty::RustNumber(U16) => (0, 65535),
                        Ty::RustNumber(U32) => (0, u32::MAX.into()),
                        Ty::RustNumber(I8) => (i8::MIN.into(), i8::MAX.into()),
                        Ty::RustNumber(I16) => (i16::MIN.into(), i16::MAX.into()),
                        Ty::RustNumber(I32) => (i32::MIN.into(), i32::MAX.into()),
                        _ => return None,
                    };
                    self.helpers.insert(SMALL);
                    return Some(format!(r#"$integer({value}, {lo}, {hi}, "{ty:?}")"#));
                }
            };
            self.helpers.insert(helper);
            return Some(format!("{cast}({value})"));
        }
        let key = (ty.clone(), dir);
        if let Some(i) = self.conversions.iter().position(|k| k == &key) {
            return Some(format!("$convert{i}({value})"));
        }
        let index = self.conversions.len();
        self.conversions.push(key);
        let internal = type_name(ty)?;
        let (param, result) = if read {
            ("unknown".to_owned(), internal)
        } else {
            (internal, shape(ty, Some(dir))?)
        };
        let mut body = format!("function $convert{index}(v: {param}): {result} {{\n");
        if let Ty::Struct(s) = ty
            && let Some(host) = super::opaque::host(s)
        {
            use super::opaque::{Host, Js};
            if matches!(host, Host::Standard(Js::Callback)) {
                return None;
            }
            if read {
                host.check(self, index, &mut body);
            } else if let Host::Standard(js) = host {
                if matches!(js, Js::ArrayBuffer | Js::Uint8Array | Js::DataView) {
                    let guard = super::js::binary::guard(self, js, "v.raw");
                    writeln!(body, "  {guard};").unwrap();
                }
                body.push_str("  return v.raw;\n");
            } else {
                body.push_str("  return v;\n");
            }
            writeln!(self.expressions, "{body}}}").unwrap();
            return Some(format!("$convert{index}({value})"));
        }
        if read && !matches!(ty, Ty::Hash(_)) {
            self.helpers.insert(FIELD);
            if matches!(ty, Ty::Vector(_))
                || matches!(ty, Ty::Struct(s) if s.is_array() || s.is_tuple())
            {
                self.helpers.extend([ARRAY_LENGTH, ARRAY]);
            } else {
                body.push_str("  if (!v || typeof v !== \"object\" || Array.isArray(v)) throw new TypeError(\"expected object\");\n");
            }
        }
        match ty {
            Ty::Hash(table) => {
                // Use the intrinsic to reject impostors and ignore overridden
                // iterators. Snapshot entries before invoking any nested getter.
                let key = self.convert(table.key(), "key", dir)?;
                let (pattern, write) = if let Some(item) = table.value() {
                    if read {
                        body.push_str("  const items: [unknown, unknown][] = Array.from(globalThis.Map.prototype.entries.call(v));\n");
                    }
                    let value = self.convert(item, "value", dir)?;
                    ("[key, value]", format!("out.set({key}, {value})"))
                } else {
                    if read {
                        body.push_str("  const items: unknown[] = Array.from(globalThis.Set.prototype.values.call(v));\n");
                    }
                    ("key", format!("out.add({key})"))
                };
                let source = if read { "items" } else { "v" };
                writeln!(body, "  const out = new {result}();\n  for (const {pattern} of {source}) {write};\n  return out;").unwrap();
            }
            Ty::Vector(e) => {
                let item = self.convert(&e.ty(), "item", dir)?;
                if read {
                    self.helpers.insert(ITEMS);
                    writeln!(body, "  const items = $array(v);\n  $convertItems(items, item => {item});\n  return items;").unwrap();
                } else {
                    writeln!(body, "  return v.map(item => {item});").unwrap();
                }
            }
            Ty::Struct(s) => {
                let named = !s.is_array() && !s.is_tuple();
                if read && !named {
                    writeln!(body, "  const items = $array(v, {});", s.0.fields.len()).unwrap();
                }
                let mut fields = vec![];
                for (i, f) in s.0.fields.iter().enumerate() {
                    let key = quote(&f.name);
                    let value = match (read, named) {
                        (true, true) => format!("$field(v, {key})"),
                        (true, false) => format!("items[{i}]"),
                        (false, _) => format!("v[{i}]"),
                    };
                    let field = self.convert(&f.ty, &value, dir)?;
                    fields.push(if !read && named {
                        format!("[{key}]: {field}")
                    } else {
                        field
                    });
                }
                let fields = fields.join(", ");
                if !read && named {
                    writeln!(body, "  return {{ {fields} }};").unwrap();
                } else {
                    writeln!(body, "  return [{fields}];").unwrap();
                }
            }
            Ty::Enum(e) => {
                let tag = if read { r#"$field(v, "tag")"# } else { "v.tag" };
                writeln!(body, "  switch ({tag}) {{").unwrap();
                for (i, variant) in e.0.variants.iter().enumerate() {
                    let tag = quote(&variant.name);
                    let payload = if let Some(field) = super::payload_type(&variant.fields) {
                        let name = payload(e, i);
                        let get = if read {
                            format!(r#"$field(v, "{name}")"#)
                        } else {
                            format!("v.{name}")
                        };
                        format!(", {name}: {}", self.convert(&field, &get, dir)?)
                    } else {
                        String::new()
                    };
                    writeln!(body, "    case {tag}: return {{ tag: {tag}{payload} }};").unwrap();
                }
                body.push_str("    default: throw new TypeError(\"invalid enum tag\");\n  }\n");
            }
            _ => unreachable!(),
        }
        writeln!(self.expressions, "{body}}}").unwrap();
        Some(format!("$convert{index}({value})"))
    }
}
