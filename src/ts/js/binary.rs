//! JS owns the backing storage. AirR vectors cross this boundary by copy.
//! Read offsets from intrinsic accessors, never from shadowable instance fields.
use super::super::{Emitter, opaque::Js};

const BUFFER: &str = r#"function $jsBuffer(v: unknown): globalThis.ArrayBuffer {
  try { Reflect.get(globalThis.ArrayBuffer.prototype, "byteLength", v); }
  catch { throw new TypeError("expected ArrayBuffer"); }
  const b = v as globalThis.ArrayBuffer;
  // Even an empty view throws if the buffer has been transferred.
  new globalThis.Uint8Array(b, 0, 0);
  return b;
}"#;

const VIEW: &str = r#"function $jsView(v: unknown, dataView: boolean): globalThis.Uint8Array<globalThis.ArrayBuffer> {
  const proto = dataView ? globalThis.DataView.prototype : globalThis.Uint8Array.prototype;
  if (!dataView) {
    if (Reflect.get(proto, Symbol.toStringTag, v) !== "Uint8Array") throw new TypeError("expected Uint8Array");
    // A detached or out-of-bounds typed array can report a zero length.
    globalThis.Uint8Array.prototype.values.call(v);
  }
  let buffer: unknown;
  try { buffer = Reflect.get(proto, "buffer", v); }
  catch { throw new TypeError("expected DataView"); }
  const b = $jsBuffer(buffer);
  const offset = Reflect.get(proto, "byteOffset", v);
  const length = Reflect.get(proto, "byteLength", v);
  return new globalThis.Uint8Array(b, offset, length);
}"#;

const OFFSET: &str = r#"function $jsOffset(n: bigint): number {
  if (n < 0n || n > 9007199254740991n) throw new RangeError("invalid byte offset or length " + n);
  return Number(n);
}"#;

const AT: &str = r#"function $jsAt(v: globalThis.Uint8Array, i: bigint): number {
  const length = Reflect.get(globalThis.Uint8Array.prototype, "byteLength", v);
  if (i < 0n || i >= BigInt(length)) throw new RangeError("byte index out of bounds " + i);
  return Number(i);
}"#;

pub(in crate::ts) fn guard(emitter: &mut Emitter, js: Js, value: &str) -> String {
    emitter.helpers.insert(BUFFER);
    if matches!(js, Js::ArrayBuffer) {
        return format!("$jsBuffer({value})");
    }
    emitter.helpers.insert(VIEW);
    let data = matches!(js, Js::DataView);
    format!("$jsView({value}, {data})")
}

pub(super) fn emit(emitter: &mut Emitter, name: &str, ids: &[usize]) -> Option<String> {
    let (class, method) = name.split_once("::")?;
    let js = match class {
        "JsArrayBuffer" => Js::ArrayBuffer,
        "JsUint8Array" => Js::Uint8Array,
        "JsDataView" => Js::DataView,
        _ => return None,
    };
    let arg = |i: usize| crate::ts::operand(ids[i]);
    let raw = format!("{}.raw", arg(0));
    Some(match method {
        "as_object" | "as_value" => arg(0),
        "new" => {
            emitter.helpers.insert(OFFSET);
            format!(
                "({{ raw: new globalThis.ArrayBuffer($jsOffset({})) }})",
                arg(0)
            )
        }
        "from_bytes" => {
            let buffer = if matches!(js, Js::ArrayBuffer) {
                ".buffer"
            } else {
                ""
            };
            format!("({{ raw: new globalThis.Uint8Array({}){buffer} }})", arg(0))
        }
        "view" => {
            emitter.helpers.insert(OFFSET);
            let ctor = if matches!(js, Js::DataView) {
                "DataView"
            } else {
                "Uint8Array"
            };
            format!(
                "({{ raw: new globalThis.{ctor}({raw}, $jsOffset({}), $jsOffset({})) }})",
                arg(1),
                arg(2)
            )
        }
        "buffer" | "byte_length" | "byte_offset" | "to_bytes" => {
            let mut view = guard(emitter, js, &raw);
            if matches!(js, Js::ArrayBuffer) {
                view = format!("new globalThis.Uint8Array({view})");
            }
            match method {
                "buffer" => format!("({{ raw: {view}.buffer }})"),
                "byte_length" => format!("BigInt({view}.byteLength)"),
                "byte_offset" => format!("BigInt({view}.byteOffset)"),
                _ => format!("Array.from({view})"),
            }
        }
        "get" | "set" => {
            emitter.helpers.insert(AT);
            let slot = format!("{raw}[$jsAt({raw}, {})]", arg(1));
            if method == "get" {
                slot
            } else {
                format!("({slot} = {}, null)", arg(2))
            }
        }
        _ if matches!(js, Js::DataView) => {
            let (op, ty) = method.split_once('_')?;
            let suffix = match ty {
                "u8" => "Uint8",
                "i8" => "Int8",
                "u16" => "Uint16",
                "i16" => "Int16",
                "u32" => "Uint32",
                "i32" => "Int32",
                "u64" => "BigUint64",
                "i64" => "BigInt64",
                "f32" => "Float32",
                "f64" => "Float64",
                _ => return None,
            };
            emitter.helpers.insert(OFFSET);
            let tail = ids[2..]
                .iter()
                .map(|&id| format!(", {}", crate::ts::operand(id)))
                .collect::<String>();
            let call = format!(
                "globalThis.DataView.prototype.{op}{suffix}.call({raw}, $jsOffset({}){tail})",
                arg(1)
            );
            if op == "set" {
                format!("({call}, null)")
            } else {
                call
            }
        }
        _ => return None,
    })
}
