use super::*;
use crate::value::{FormatPiece, IoOp, Operator, ResultDiagnostic, Value};

pub(super) const PROCESS: &str = r#"declare const process: {
  argv: string[];
  execPath: string;
  exitCode: number;
  stdout: { write(data: Uint8Array | string): boolean };
  stderr: { write(data: Uint8Array | string): boolean };
};"#;

pub(super) const FAIL: &str = r#"function $fail(message: string): never {
  const error = new Error(message);
  Object.defineProperty(error, Symbol.for("airr.panic"), { value: true });
  error.name = message.split("  ", 1)[0]!;
  throw error;
}"#;

// Capture the evaluated arguments now, including loop variables that will
// be reassigned. AirR moves the future into its single await expression.
const PENDING: &str = r#"function $pending<A extends unknown[], T>(run: (...args: A) => Promise<T>, ...args: A): () => Promise<T> {
  let started = false;
  return () => {
    if (started) throw new Error("Future already awaited");
    started = true;
    return run(...args);
  };
}"#;

// Match Rust's Debug escaping for strings and characters, including combining
// marks and joiners that can change the appearance of adjacent text.
pub(super) const DEBUG_TEXT: &str = r#"function $debugText(text: string, delimiter: string): string {
  const body = text.replace(/["'\\\p{C}\p{Z}\p{Grapheme_Extend}]/gu, c => {
    if (c === delimiter || c === "\\") return "\\" + c;
    switch (c) {
      case "'": case '"': case " ": return c;
      case "\0": return "\\0";
      case "\n": return "\\n";
      case "\r": return "\\r";
      case "\t": return "\\t";
      default: return "\\u{" + c.codePointAt(0)!.toString(16) + "}";
    }
  });
  return delimiter + body + delimiter;
}"#;

// UTF-8 byte order agrees with Unicode scalar order. JS string comparisons
// use UTF-16 code units and disagree above the surrogate range.
pub(super) const STRING_CMP: &str = r#"function $stringCmp(a: string, b: string): bigint {
  let i = 0;
  while (i < a.length && i < b.length) {
    const x = a.codePointAt(i)!, y = b.codePointAt(i)!;
    if (x !== y) return x < y ? -1n : 1n;
    i += x > 0xffff ? 2 : 1;
  }
  return a.length === b.length ? 0n : a.length < b.length ? -1n : 1n;
}"#;

const STRING_RANGE: &str = r#"function $stringRange(s: string, start: bigint, end: bigint):
    { tag: "None" } | { tag: "Some", value: string } {
  const data = new TextEncoder().encode(s);
  const boundary = (n: bigint) => n === BigInt(data.length) || (data[Number(n)]! & 0xc0) !== 0x80;
  if (start < 0n || start > end || end > BigInt(data.length) || !boundary(start) || !boundary(end))
    return { tag: "None" };
  const part = data.subarray(Number(start), Number(end));
  return { tag: "Some", value: new TextDecoder("utf-8", { ignoreBOM: true }).decode(part) };
}"#;

const FLOAT_CMP: &str = r#"function $floatKey(x: number): bigint {
  const bits = $floatBits(x);
  return bits < 0n ? bits ^ 0x7fffffffffffffffn : bits;
}
function $floatCmp(a: number, b: number): bigint {
  const x = $floatKey(a), y = $floatKey(b);
  return x === y ? 0n : x < y ? -1n : 1n;
}"#;

// TextDecoder doesn't report the byte offset. Walk only the failing input
// to distinguish an invalid prefix from an incomplete final scalar.
const UTF8: &str = r#"function $utf8(input: Uint8Array | number[], message: string): string {
  const bytes = input instanceof Uint8Array ? input : Uint8Array.from(input);
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
  } catch {
    for (let i = 0; i < bytes.length;) {
      const first = bytes[i]!;
      if (first < 0x80) { i++; continue; }
      const invalid = (len: number) => $fail(message + "invalid utf-8 sequence of " + len + " bytes from index " + i);
      if (first < 0xc2 || first > 0xf4) return invalid(1);
      const width = first < 0xe0 ? 2 : first < 0xf0 ? 3 : 4;
      for (let j = 1; j < width; j++) {
        const b = bytes[i + j];
        if (b === undefined) return $fail(message + "incomplete utf-8 byte sequence from index " + i);
        if (b < 0x80 || b > 0xbf || (j === 1 && (
            (first === 0xe0 && b < 0xa0) || (first === 0xed && b > 0x9f) ||
            (first === 0xf0 && b < 0x90) || (first === 0xf4 && b > 0x8f)))) return invalid(j);
      }
      i += width;
    }
    return $fail(message + "could not decode UTF-8");
  }
}"#;

pub(super) const EQUAL: &str = r#"function $equal(a: unknown, b: unknown): boolean {
  if (!a || !b || typeof a !== "object" || typeof b !== "object") return a === b;
  if (a instanceof globalThis.Map) {
    if (!(b instanceof globalThis.Map) || a.size !== b.size) return false;
    for (const [k, v] of a) if (!b.has(k) || !$equal(v, b.get(k))) return false;
    return true;
  }
  if (a instanceof globalThis.Set) {
    if (!(b instanceof globalThis.Set) || a.size !== b.size) return false;
    for (const k of a) if (!b.has(k)) return false;
    return true;
  }
  const keys = Object.keys(a);
  return keys.length === Object.keys(b).length && keys.every(k =>
    Object.hasOwn(b, k) && $equal(Reflect.get(a, k), Reflect.get(b, k)));
}"#;

// Keep type identity in the compiler. The printed name alone would equate
// two different records of the same name defined in separate modules.
fn reflected(steps: &[Step], mut id: usize) -> Option<&Ty> {
    loop {
        match &steps[id].instruction {
            Instruction::Alias(input) => id = *input,
            Instruction::Apply(Operator::TypeOf, args) => return Some(&steps[args[0]].ty),
            Instruction::Literal(Value::Type(ty)) => return Some(ty),
            _ => return None,
        }
    }
}

pub(super) fn check_reflection(p: &Checked) -> Result<(), Diagnostic> {
    use Operator::*;
    for (id, s) in p.steps.iter().enumerate().filter(|(_, s)| !s.analysis_only) {
        if !matches!(
            s.instruction,
            Instruction::Alias(_) | Instruction::Apply(Eq | Ne | AssertEq | AssertNe, _)
        ) && let Some(&arg) = s
            .instruction
            .inputs()
            .iter()
            .find(|&&i| p.steps[i].ty == Ty::Type)
        {
            return Err(unsupported(&p.steps[arg], "type Type"));
        }
        if s.ty == Ty::Type && (p.outputs.contains(&id) || reflected(&p.steps, id).is_none()) {
            return Err(unsupported(s, "type Type"));
        }
    }
    Ok(())
}

pub(super) fn literal(value: &Value) -> Option<String> {
    Some(match value {
        Value::I64(n) => format!("{n}n"),
        Value::Nat(n) | Value::BigInt(n) => format!("{}n", n.as_str()),
        Value::Usize(n) => format!("{n}n"),
        Value::Isize(n) => format!("{n}n"),
        Value::I8(n) => n.to_string(),
        Value::I16(n) => n.to_string(),
        Value::I128(n) => format!("{}n", n.signed()),
        Value::U16(n) => n.to_string(),
        Value::U128(n) => format!("{}n", n.bits()),
        Value::F32(bits) => numeric::float_literal(f64::from(f32::from_bits(*bits))),
        Value::U8(n) => n.to_string(),
        Value::U32(n) => n.to_string(),
        Value::U64(n) => format!("{n}n"),
        Value::I32(n) => n.to_string(),
        Value::F64(bits) => numeric::float_literal(f64::from_bits(*bits)),
        Value::Bool(b) => b.to_string(),
        Value::Char(c) => quote(&c.0.to_string()),
        Value::String(s) => quote(s),
        Value::Null => "null".into(),
        Value::Hash(table, _, items) => {
            let entries = items
                .0
                .chunks(table.0.len())
                .map(|pair| {
                    let key = literal(&pair[0])?;
                    Some(match pair.get(1) {
                        Some(value) => format!("[{key}, {}]", literal(value)?),
                        None => key,
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            format!(
                "new {}([{}])",
                hash::shape(table, type_name)?,
                entries.join(", ")
            )
        }
        Value::Vector(_, items) | Value::Struct(_, items) | Value::Closure(_, items) => format!(
            "[{}]",
            items
                .0
                .iter()
                .map(literal)
                .collect::<Option<Vec<_>>>()?
                .join(", ")
        ),
        Value::Variant(e, i, items) => variant(
            e,
            *i,
            &items.0.iter().map(literal).collect::<Option<Vec<_>>>()?,
        ),
        _ => return None,
    })
}

fn variant(e: &EnumType, index: usize, args: &[String]) -> String {
    let name = quote(&e.0.variants[index].name);
    match args {
        [] => format!("{{ tag: {name} }}"),
        [value] => format!("{{ tag: {name}, {}: {value} }}", payload(e, index)),
        _ => format!(
            "{{ tag: {name}, {}: [{}] }}",
            payload(e, index),
            args.join(", ")
        ),
    }
}

// A match tests the checked ordinal against a constant. The TS value
// already carries its tag, so this needs no table or numeric conversion.
pub(super) fn tag_test<'a>(steps: &'a [Step], ids: &[usize]) -> Option<(usize, &'a str)> {
    let &[disc, index] = ids else { return None };
    let Instruction::Apply(Operator::Discriminant, args) = &steps[disc].instruction else {
        return None;
    };
    let Instruction::Literal(Value::I64(i)) = steps[index].instruction else {
        return None;
    };
    let Ty::Enum(e) = &steps[args[0]].ty else {
        return None;
    };
    Some((args[0], &e.0.variants.get(usize::try_from(i).ok()?)?.name))
}

fn assertion(mode: Emit, condition: &str, message: &str) -> String {
    if mode == Emit::Statement {
        format!("{condition} || $fail({message})")
    } else {
        format!("{condition} ? null : $fail({message})")
    }
}

impl Emitter {
    // Console output and diagnostics can use the JS spelling of a number.
    // Formatting into an AirR string still needs the specified representation.
    fn console_value(&mut self, ty: &Ty, v: &str) -> String {
        match ty {
            Ty::F64 | Ty::RustNumber(RustNumber::F32) => v.to_owned(),
            _ => self.display(ty, v),
        }
    }

    // The same TS string can be an AirR char or String.
    pub(super) fn display(&mut self, ty: &Ty, v: &str) -> String {
        match ty {
            Ty::F64 => {
                self.helpers.insert(numeric::FLOAT_TEXT);
                format!("$float({v})")
            }
            Ty::RustNumber(RustNumber::F32) => {
                self.helpers.insert(numeric::FLOAT_TEXT);
                format!("$float({v}, true, true)")
            }
            Ty::String | Ty::Char => {
                self.helpers.insert(DEBUG_TEXT);
                let delimiter = if *ty == Ty::Char { r#""'""# } else { r#"'"'"# };
                format!("$debugText({v}, {delimiter})")
            }
            Ty::Null => r#""NULL""#.into(),
            Ty::Hash(table) => {
                let key = self.display(table.key(), "key");
                let show = match table.value() {
                    Some(item) => format!(
                        r#"([key, item]) => {key} + " => " + {}"#,
                        self.display(item, "item")
                    ),
                    None => format!("key => {key}"),
                };
                format!(
                    r#""{}(" + Array.from({v}, {show}).join(", ") + ")""#,
                    table.name()
                )
            }
            Ty::Struct(s) if s.is_entry() => {
                format!(r#""Entry(" + {} + ")""#, self.display(&s.0.arguments[0], v))
            }
            Ty::Struct(s) if s.is_borrow() => {
                format!(r#""ref " + {}"#, self.display(&s.0.arguments[0], v))
            }
            Ty::Struct(s) if s.is_box() => quote("<Box>"),
            Ty::Closure(_) => quote("<function>"),
            Ty::Struct(s) if opaque::host(s).is_some() => quote(&format!("<{}>", s.0.name)),
            Ty::Enum(e) if e.0.variants.is_empty() => format!("String({v})"),
            Ty::Enum(e) => {
                let mut out = format!("{v}.tag");
                for (i, case) in e.0.variants.iter().enumerate() {
                    if !case.fields.is_empty() {
                        let field = format!("{v}.{}", payload(e, i));
                        let inner = case
                            .fields
                            .iter()
                            .enumerate()
                            .map(|(slot, item)| {
                                if case.fields.len() == 1 {
                                    self.display(item, &field)
                                } else {
                                    self.display(item, &format!("{field}[{slot}]"))
                                }
                            })
                            .collect::<Vec<_>>()
                            .join(r#" + ", " + "#);
                        write!(
                            out,
                            r#" + ({v}.tag === {} ? "(" + {inner} + ")" : "")"#,
                            quote(&case.name)
                        )
                        .unwrap();
                    }
                }
                format!("({out})")
            }
            Ty::Struct(s) => {
                let fields =
                    s.0.fields
                        .iter()
                        .enumerate()
                        .map(|(i, f)| {
                            let item = self.display(&f.ty, &format!("{v}[{i}]"));
                            if s.is_array() || s.is_tuple() {
                                item
                            } else {
                                format!("{} + {item}", quote(&format!("{} = ", f.name)))
                            }
                        })
                        .collect::<Vec<_>>();
                let (left, right) = if s.is_array() {
                    ("[".into(), "]")
                } else if s.is_tuple() {
                    ("(".into(), if fields.len() == 1 { ",)" } else { ")" })
                } else {
                    (format!("{}(", s.0.name), ")")
                };
                format!(
                    r#"{} + [{}].join(", ") + {}"#,
                    quote(&left),
                    fields.join(", "),
                    quote(right)
                )
            }
            Ty::Vector(e) => format!(
                r#""[" + {v}.map(x => {}).join(", ") + "]""#,
                self.display(&e.ty(), "x")
            ),
            _ => format!("String({v})"),
        }
    }

    pub(super) fn expression(
        &mut self,
        id: usize,
        steps: &[Step],
        buffers: &storage::Buffers,
        mode: Emit,
        folded: Option<String>,
    ) -> Result<String, Diagnostic> {
        let step = &steps[id];
        use Operator::*;
        let (op, ids) = match &step.instruction {
            Instruction::TsCall(call, ids) => return self.foreign(step, steps, call, ids, mode),
            Instruction::Alias(n) => return Ok(operand(*n)),
            Instruction::Literal(v) => {
                return literal(v).ok_or_else(|| unsupported(step, "this literal"));
            }
            Instruction::RustCall(f, _) => {
                return Err(unsupported(step, format_args!("Rust call {}", f.display)));
            }
            Instruction::Apply(op, ids) => (op, ids),
            Instruction::BlockArgument(_) => unreachable!(),
        };
        let ty = |i: usize| &steps[ids[i]].ty;
        let vars = ids.iter().map(|&id| operand(id)).collect::<Vec<_>>();
        let a = vars.first().map_or("", String::as_str);
        let b = vars.get(1).map_or("", String::as_str);
        let message = |kind, why: &str| quote(&step.runtime_error(kind, why));
        let bad = || {
            unsupported(
                step,
                format_args!(
                    "operation {}",
                    format!("{op:?}").split(['(', ' ', '{']).next().unwrap()
                ),
            )
        };
        Ok(match op {
            Call(f) if matches!(step.ty, Ty::Future(_)) => {
                self.helpers.insert(PENDING);
                let mut args = vec![
                    format!("$task{}", f.index),
                    quote(&step.artifact_location()),
                ];
                args.extend(vars);
                format!("$pending({})", args.join(", "))
            }
            Call(f) => format!("$fn{}({})", f.index, vars.join(", ")),
            Await => format!("await {a}()"),
            Big(op) => self.bigint(step, *op, a, b),
            Nat(op) => self.natural(step, *op, a, b),
            ParseInt | ParseIntParts | ParseUsizeParts | ParseFloat => {
                self.parse_number(step, op, a)
            }
            FormatFixed => folded.unwrap_or_else(|| self.fixed(step, a, b)),
            Hash(op) => self
                .hash(op, ids, steps, buffers.reuse[id])
                .ok_or_else(bad)?,
            Length if matches!(ty(0), Ty::Hash(_)) => format!("BigInt({a}.size)"),
            Print if ty(0).owns_resources() => {
                return Err(unsupported(step, "printing owned resources"));
            }
            Print => {
                let text = folded.unwrap_or_else(|| self.console_value(ty(0), a));
                if mode == Emit::Statement {
                    format!("console.log({text})")
                } else {
                    format!("(console.log({text}), {a})")
                }
            }
            Assert => {
                self.helpers.insert(FAIL);
                assertion(
                    mode,
                    a,
                    &message("AssertionError", "expected true, actual false"),
                )
            }
            AssertAbsDiffEq | AssertRelativeEq | AssertUlpsEq if let Some(error) = folded => {
                self.helpers.insert(FAIL);
                format!("$fail({error})")
            }
            Eq | Ne | AssertEq | AssertNe | Lt | Le | Gt | Ge
                if opaque::contains(ty(0)) || opaque::contains(ty(1)) =>
            {
                return Err(unsupported(step, "comparison of opaque handles"));
            }
            Eq | Ne | Lt | Le | Gt | Ge if matches!(step.ty, Ty::Vector(_)) => self
                .collection(id, op, ids, steps, buffers)
                .ok_or_else(bad)?,
            Eq | Ne if let Some((id, tag)) = tag_test(steps, ids) => {
                let sign = if *op == Eq { "===" } else { "!==" };
                format!("{}.tag {sign} {}", operand(id), quote(tag))
            }
            Eq | Ne | AssertEq | AssertNe if ty(0) == ty(1) => {
                let reflected = if *ty(0) == Ty::Type {
                    Some((
                        reflected(steps, ids[0]).ok_or_else(bad)?,
                        reflected(steps, ids[1]).ok_or_else(bad)?,
                    ))
                } else {
                    None
                };
                let eq = if let Some((x, y)) = reflected {
                    (x == y).to_string()
                } else if matches!(
                    ty(0),
                    Ty::Struct(_) | Ty::Vector(_) | Ty::Enum(_) | Ty::ByteView | Ty::Hash(_)
                ) {
                    self.helpers.insert(EQUAL);
                    format!("$equal({a}, {b})")
                } else {
                    format!("({a} === {b})")
                };
                let test = if matches!(op, Ne | AssertNe) {
                    format!("!{eq}")
                } else {
                    eq
                };
                if matches!(op, Eq | Ne) {
                    test
                } else {
                    self.helpers.insert(FAIL);
                    let prefix = if *op == AssertEq {
                        "expected "
                    } else {
                        "expected a value different from "
                    };
                    let (actual, expected) = match reflected {
                        Some((x, y)) => (quote(&format!("{x:?}")), quote(&format!("{y:?}"))),
                        None => (self.console_value(ty(0), a), self.console_value(ty(1), b)),
                    };
                    let error = format!(
                        r#"{} + {expected} + ", actual " + {actual}"#,
                        message("AssertionError", prefix),
                    );
                    assertion(mode, &test, &error)
                }
            }
            Lt | Le | Gt | Ge
                if ty(0) == ty(1)
                    && (ty(0).numeric()
                        || ty(0).integer_bits().is_some()
                        || matches!(ty(0), Ty::RustNumber(_) | Ty::Char)) =>
            {
                let sign = match op {
                    Lt => "<",
                    Le => "<=",
                    Gt => ">",
                    _ => ">=",
                };
                if *ty(0) == Ty::Char {
                    format!("{a}.codePointAt(0)! {sign} {b}.codePointAt(0)!")
                } else {
                    format!("{a} {sign} {b}")
                }
            }
            Not if *ty(0) == Ty::Bool => format!("!{a}"),
            TypeName => quote(ty(0).r_name()),
            BorrowStr | CopyBorrowed | ReadReferent(_) => a.to_owned(),
            StringRange(_) => {
                self.helpers.insert(STRING_RANGE);
                format!("$stringRange({a}, {b}, {})", vars[2])
            }
            BoxNew(_) => format!("{{ value: {a} }}"),
            BoxRead(t) | BoxTake(t, _) => {
                format!("({a}.value as {})", type_name(t).ok_or_else(bad)?)
            }
            BoxWrite => format!("{{ value: {b} }}"),
            // A plain AirR box lives on the JS heap. No Rust destructor or
            // external handle is involved in moving its checked payload.
            Owners(_) if ids.iter().all(|&id| storage::managed(&steps[id].ty)) => "null".into(),
            Construct(s) if opaque::host(s).is_some() => {
                return Err(unsupported(step, "construction of opaque handles"));
            }
            Vector | Construct(_) | Closure(_) => format!("[{}]", vars.join(", ")),
            Capture(i) => format!("{a}[{i}]"),
            Field(name) if let Ty::Struct(record) = ty(0) => {
                if record.is_borrow() {
                    return if name == "#value" {
                        Ok(a.to_owned())
                    } else {
                        Err(bad())
                    };
                }
                let i = record
                    .0
                    .fields
                    .iter()
                    .position(|f| f.name == *name)
                    .ok_or_else(bad)?;
                format!("{a}[{i}]")
            }
            Length | Index | SetElement | StoreElement | EmptyPrefix | ReserveHint | Append
            | ExtendPrefix | Indices | CopyBytes | Repeat | Filled(_) | Slice | SetRange
            | SliceSlot(_) | SliceFirst(_) => self
                .collection(id, op, ids, steps, buffers)
                .ok_or_else(bad)?,
            Variant(e, i) => variant(e, *i, &vars),
            Discriminant if let Ty::Enum(e) = ty(0) => {
                let tags =
                    e.0.variants
                        .iter()
                        .map(|v| quote(&v.name))
                        .collect::<Vec<_>>();
                format!("BigInt([{}].indexOf({a}.tag))", tags.join(", "))
            }
            Payload(i, slot) if let Ty::Enum(e) = ty(0) => {
                let fields = &e.0.variants[*i].fields;
                let key = payload(e, *i);
                let item = payload_type(fields).ok_or_else(bad)?;
                let ty = type_name(&item).ok_or_else(bad)?;
                let value = format!("({a} as {{ {key}: {ty} }}).{key}");
                if fields.len() == 1 {
                    value
                } else {
                    format!("{value}[{slot}]")
                }
            }
            Unwrap if let Ty::Enum(e) = ty(0) => {
                self.helpers.insert(FAIL);
                let why = if e.0.name == "Result" {
                    "called Result::unwrap on Err"
                } else {
                    "called Option::unwrap on None"
                };
                format!(
                    "{a}.tag === {} ? {a}.value : $fail({})",
                    quote(&e.0.variants[0].name),
                    message("Panic", why)
                )
            }
            CheckResult { diagnostic } if let Ty::Enum(e) = ty(0) => {
                self.helpers.insert(FAIL);
                let error = format!("{a}.error");
                let reason = match diagnostic {
                    ResultDiagnostic::Generic if e.0.arguments[1] == Ty::String => error,
                    ResultDiagnostic::Generic => self.display(&e.0.arguments[1], &error),
                    _ => format!(
                        "{error}[0].replace(/^{}  /, 'propagated from ')",
                        diagnostic.kind()
                    ),
                };
                format!(
                    r#"{a}.tag === "Ok" ? null : $fail({} + {reason})"#,
                    message(diagnostic.kind(), "")
                )
            }
            Format(plan) | PrintFormatted(_, plan) => {
                let text = if let Some(text) = folded {
                    text
                } else {
                    let mut pieces = vec![r#""""#.to_owned()];
                    let mut args = vars.iter().enumerate();
                    for piece in &plan.0 {
                        pieces.push(match piece {
                            FormatPiece::Text(s) => quote(s),
                            FormatPiece::Hole(spec) => {
                                let (i, arg) = args.next().unwrap();
                                self.format_value(step, ty(i), arg, spec).ok_or_else(bad)?
                            }
                        });
                    }
                    pieces.join(" + ")
                };
                if let PrintFormatted(kind, _) = op {
                    if self.bun_args.is_some() {
                        let stream = if kind.stderr() { "stderr" } else { "stdout" };
                        let end = if kind.newline() { r#" + "\n""# } else { "" };
                        format!("(process.{stream}.write({text}{end}), null)")
                    } else if kind.newline() {
                        let method = if kind.stderr() { "error" } else { "log" };
                        format!("(console.{method}({text}), null)")
                    } else {
                        return Err(bad());
                    }
                } else {
                    text
                }
            }
            Paste0 => {
                let parts = vars
                    .iter()
                    .enumerate()
                    .map(|(i, v)| match ty(i) {
                        Ty::String | Ty::Char => v.clone(),
                        t => self.display(t, v),
                    })
                    .collect::<Vec<_>>();
                format!(r#"[{}].join("")"#, parts.join(", "))
            }
            JoinText => format!("{a}.join({b})"),
            StartsWith => format!("{a}.startsWith({b})"),
            StringCmp => {
                self.helpers.insert(STRING_CMP);
                format!("$stringCmp({a}, {b})")
            }
            FloatTotalCmp => {
                self.helpers.extend([numeric::FLOAT_BITS, FLOAT_CMP]);
                format!("$floatCmp({a}, {b})")
            }
            FromUtf8 => {
                self.helpers.extend([UTF8, FAIL]);
                format!("$utf8({a}, {})", message("Utf8Error", ""))
            }
            AsBytes => format!("new TextEncoder().encode({a})"),
            StringLen => format!("BigInt(new TextEncoder().encode({a}).length)"),
            Nchar => {
                let bytes = format!("BigInt(new TextEncoder().encode({a}).length)");
                let chars = format!("BigInt(Array.from({a}).length)");
                if ids.len() == 1 {
                    return Ok(chars);
                }
                if let Instruction::Literal(Value::String(kind)) = &steps[ids[1]].instruction {
                    return Ok(match kind.as_str() {
                        "bytes" => bytes,
                        "chars" => chars,
                        other => {
                            self.helpers.insert(FAIL);
                            format!(
                                "$fail({})",
                                message(
                                    "ArgumentError",
                                    &format!(
                                        "nchar type must be chars or bytes, received {other:?}"
                                    )
                                )
                            )
                        }
                    });
                }
                self.helpers.extend([FAIL, DEBUG_TEXT]);
                format!(
                    r#"{b} === "bytes" ? {bytes} : {b} === "chars" ? {chars} : $fail({} + $debugText({b}, '"'))"#,
                    message(
                        "ArgumentError",
                        "nchar type must be chars or bytes, received "
                    )
                )
            }
            Char(op) => self.character(*op, id, a, b),
            Io(io, _) if let Some(argv) = self.bun_args => match io {
                IoOp::Args => argv.into(),
                IoOp::Stdout => "process.stdout".into(),
                IoOp::Stderr => "process.stderr".into(),
                IoOp::WriteAll if *ty(1) == Ty::ByteView => format!("({a}.write({b}), null)"),
                IoOp::SetExitCode => {
                    self.helpers.insert(FAIL);
                    format!(
                        "{a} < 0n || {a} > 255n ? $fail({}) : (process.exitCode = Number({a}), null)",
                        message("ArgumentError", "exit code must be in 0..=255")
                    )
                }
                _ => return Err(unsupported(step, format_args!("I/O operation {io:?}"))),
            },
            _ => self.numeric(step, op, ids, steps).ok_or_else(bad)?,
        })
    }
}
