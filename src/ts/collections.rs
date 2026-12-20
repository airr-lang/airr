//! Borrowed reads use a bounded view. Writes preserve older SSA values and
//! prior REPL bindings unless storage analysis proves a unique last use.
use super::{
    Emitter, Step, Ty,
    expression::{EQUAL, FAIL},
    quote,
};
use crate::value::{Element, Operator};

const INDEX: &str = r#"function $index(size: number, i: bigint, message: string, kind: string): number {
  if (i < 0n || i >= BigInt(size)) $fail(message + "index " + i + " outside " + kind + " of length " + size);
  return Number(i);
}"#;

const VIEW: &str = r#"type $View<T> = { data: T[], offset: number, length: number };
function $view<T>(v: T[] | $View<T>, lo: bigint, hi: bigint, message: string): $View<T> {
  if (lo < 0n || hi < lo || hi > BigInt(v.length)) $fail(message);
  const data = Array.isArray(v) ? v : v.data;
  const offset = (Array.isArray(v) ? 0 : v.offset) + Number(lo);
  return { data, offset, length: Number(hi - lo) };
}"#;

const MATERIALIZE: &str = r#"function $copyView<T>(v: $View<T>): T[] {
  return v.data.slice(v.offset, v.offset + v.length);
}"#;

const TRUNCATE: &str = r#"function $truncate<T>(v: T[], hi: bigint, message: string): T[] {
  if (hi < 0n || hi > BigInt(v.length)) $fail(message);
  v.length = Number(hi);
  return v;
}"#;

const REPLACE: &str = r#"function $replace<T>(v: T[], lo: bigint, hi: bigint, items: T[] | $View<T>, reuse: boolean, message: string): T[] {
  if (lo < 0n || hi < lo || hi > BigInt(v.length) || hi - lo !== BigInt(items.length)) $fail(message);
  const out = reuse ? v : v.slice();
  const start = Number(lo);
  const data = Array.isArray(items) ? items : items.data;
  const offset = Array.isArray(items) ? 0 : items.offset;
  if (out === data) return out.copyWithin(start, offset, offset + items.length);
  for (let i = 0; i < items.length; i++) out[start + i] = data[offset + i]!;
  return out;
}"#;

const UPDATE: &str = r#"function $update<T extends unknown[]>(v: T, i: number, value: T[number]): T {
  // Only homogeneous AirR arrays and vectors reach this helper. The checked
  // index cannot grow the copy, so slice preserves the tuple length.
  const copy = v.slice() as T;
  copy[i] = value;
  return copy;
}"#;

const FILL: &str = r#"function $fill<T>(v: T, n: bigint, message: string): T[] {
  if (n < 0n) $fail(message + "negative vector length " + n);
  if (n > 4294967295n) $fail(message + "cannot allocate vector of length " + n);
  return Array<T>(Number(n)).fill(v);
}"#;

const COMPARE: &str = r#"function $compare<T>(a: T[], b: T[], test: (x: T, y: T) => boolean, message: string): boolean[] {
  if (a.length !== 1 && b.length !== 1 && a.length !== b.length)
    $fail(message + "cannot broadcast vector lengths " + a.length + " and " + b.length);
  const size = a.length === 1 ? b.length : a.length;
  return Array.from({length: size}, (_, i) => test(a[a.length === 1 ? 0 : i]!, b[b.length === 1 ? 0 : i]!));
}"#;

impl Emitter {
    pub(super) fn collection(
        &mut self,
        id: usize,
        op: &Operator,
        ids: &[usize],
        steps: &[Step],
        buffers: &super::storage::Buffers,
    ) -> Option<String> {
        use Operator::*;
        let step = &steps[id];
        let ty = |i: usize| &steps[ids[i]].ty;
        let arg = |i: usize| super::operand(ids[i]);
        let a = arg(0);
        let read = |index: &str| {
            if buffers.view[ids[0]] {
                format!("{a}.data[{a}.offset + {index}]!")
            } else {
                format!("{a}[{index}]!")
            }
        };
        let message = |kind, why: &str| quote(&step.runtime_error(kind, why));
        Some(match op {
            Length if matches!(ty(0), Ty::Vector(_) | Ty::ByteView | Ty::Struct(_)) => {
                format!("BigInt({a}.length)")
            }
            Length => "1n".into(),
            EmptyPrefix => "[]".into(),
            // Detach shared storage once before the extend_from_slice loop.
            ReserveHint if buffers.reuse[id] => a,
            ReserveHint => format!("{a}.slice()"),
            Append | ExtendPrefix if buffers.reuse[id] => format!("({a}.push({}), {a})", arg(1)),
            Append | ExtendPrefix => format!("[...{a}, {}]", arg(1)),
            Indices => format!("{a}.map((_, i) => BigInt(i))"),
            CopyBytes => format!("Array.from({a})"),
            Filled(_) | Repeat => {
                let (value, n) = if let Filled(e) = op {
                    let seed = match e {
                        Element::Bool => "false",
                        Element::String => r#""""#,
                        Element::Char => r#""\0""#,
                        _ => match super::type_name(&e.ty())?.as_str() {
                            "bigint" => "0n",
                            "number" => "0",
                            _ => return None,
                        },
                    };
                    (seed.to_owned(), a)
                } else {
                    (a, arg(1))
                };
                self.helpers.extend([FAIL, FILL]);
                format!("$fill({value}, {n}, {})", message("LengthError", ""))
            }
            SliceSlot(_) => {
                let i = arg(1);
                format!(
                    r#"{i} >= 0n && {i} < BigInt({a}.length) ? {{ tag: "Some", value: [{i}] }} : {{ tag: "None" }}"#
                )
            }
            SliceFirst(_) => {
                format!(
                    r#"{a}.length ? {{ tag: "Some", value: {} }} : {{ tag: "None" }}"#,
                    read("0")
                )
            }
            Slice | SetRange => {
                let lo = arg(1);
                let hi = arg(2);
                self.helpers.insert(FAIL);
                if *op == Slice {
                    let error = message(
                        "IndexError",
                        "slice requires 0 <= start <= end <= vector length",
                    );
                    if *ty(0) == Ty::ByteView {
                        format!(
                            "{lo} < 0n || {hi} < {lo} || {hi} > BigInt({a}.length) ? $fail({error}) : {a}.subarray(Number({lo}), Number({hi}))"
                        )
                    } else if buffers.reuse[id] {
                        self.helpers.insert(TRUNCATE);
                        format!("$truncate({a}, {hi}, {error})")
                    } else {
                        self.helpers.insert(VIEW);
                        let view = format!("$view({a}, {lo}, {hi}, {error})");
                        if buffers.view[id] {
                            view
                        } else {
                            self.helpers.insert(MATERIALIZE);
                            format!("$copyView({view})")
                        }
                    }
                } else {
                    self.helpers.extend([VIEW, REPLACE]);
                    let items = arg(3);
                    format!(
                        "$replace({a}, {lo}, {hi}, {items}, {}, {})",
                        buffers.reuse[id],
                        message(
                            "ShapeError",
                            "replacement must have the same length as the borrowed slice"
                        )
                    )
                }
            }
            Index if matches!(ty(1), Ty::Vector(Element::Bool)) => {
                let mask = arg(1);
                self.helpers.insert(FAIL);
                format!(
                    r#"{mask}.length !== {a}.length ? $fail({} + "mask length " + {mask}.length + " differs from vector length " + {a}.length) : {a}.filter((_, $i) => {mask}[$i])"#,
                    message("ShapeError", "")
                )
            }
            Index | SetElement | StoreElement => {
                let i = arg(1);
                self.helpers.extend([FAIL, INDEX]);
                let kind = if ty(0).array_parts().is_some() {
                    "array"
                } else {
                    "vector"
                };
                let index = |n: &str| {
                    format!(
                        r#"$index({a}.length, {n}, {}, "{kind}")"#,
                        message("IndexError", "")
                    )
                };
                if matches!(ty(1), Ty::Vector(Element::I64)) {
                    format!("{i}.map($n => {a}[{}]!)", index("$n"))
                } else if *op == Index {
                    read(&index(&i))
                } else if buffers.reuse[id] {
                    format!("({a}[{}] = {}, {a})", index(&i), arg(2))
                } else {
                    self.helpers.insert(UPDATE);
                    format!("$update({a}, {}, {})", index(&i), arg(2))
                }
            }
            Eq | Ne | Lt | Le | Gt | Ge if matches!(step.ty, Ty::Vector(_)) => {
                self.helpers.extend([COMPARE, FAIL]);
                let operand = |i| {
                    if matches!(ty(i), Ty::Vector(_)) {
                        arg(i)
                    } else {
                        format!("[{}]", arg(i))
                    }
                };
                let test = match op {
                    Eq | Ne => {
                        self.helpers.insert(EQUAL);
                        if *op == Eq {
                            "$equal(x, y)"
                        } else {
                            "!$equal(x, y)"
                        }
                        .into()
                    }
                    _ => {
                        let sign = match op {
                            Lt => "<",
                            Le => "<=",
                            Gt => ">",
                            _ => ">=",
                        };
                        if ty(0).column_element()? == Element::Char {
                            format!("x.codePointAt(0)! {sign} y.codePointAt(0)!")
                        } else {
                            format!("x {sign} y")
                        }
                    }
                };
                format!(
                    "$compare({}, {}, (x, y) => {test}, {})",
                    operand(0),
                    operand(1),
                    message("ShapeError", "")
                )
            }
            _ => return None,
        })
    }
}
