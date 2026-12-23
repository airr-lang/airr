use super::*;
use crate::value::{FormatPiece, FormatPlan, FormatSpec};

// Match the host's constant nchar modes without allocating a C++ string or
// emitting a UTF-8 decoder for a byte length alone.
pub(super) fn nchar_unit(p: &Checked, ids: &[usize]) -> Option<&'static str> {
    let Some(&mode) = ids.get(1) else {
        return Some("chars");
    };
    if let Instruction::Literal(Value::String(unit)) = &p.steps[mode].instruction {
        return match unit.as_str() {
            "bytes" => Some("bytes"),
            "chars" => Some("chars"),
            _ => None,
        };
    }
    None
}

// Safe C++ disallows dereferencing even an explicitly checked map iterator.
// Both paths take a snapshot with a single lookup, including nested options.
const GET: &str = r#"template<class M, class K>
static std::optional<typename M::mapped_type> airr_get(const M& map, const K& key) {
#ifdef __SAFE_CXX__
    try { return std::optional<typename M::mapped_type>{std::in_place, map.at(key)}; }
    catch (const std::out_of_range&) { return {}; }
#else
    if (auto it = map.find(key); it != map.end())
        return std::optional<typename M::mapped_type>{std::in_place, it->second};
    return {};
#endif
}"#;

const REMOVE: &str = r#"template<class M, class K>
static bool airr_remove(M& map, const K& key) {
#ifdef __SAFE_CXX__
    if (map.find(key) == map.end()) return false;
    return std::erase_if(map, [&](const auto& entry) {
        if constexpr (requires { entry.first; }) return entry.first == key;
        else return entry == key;
    }) != 0;
#else
    return map.erase(key) != 0;
#endif
}"#;

// A read or last-use write on the same checked map and key can use the
// entry reference. Never keep a reference across a transfer or a join.
pub(super) fn entry_slots(
    p: &Checked,
    blocks: &[Vec<usize>],
    reuse: &[bool],
) -> Vec<Option<usize>> {
    let mut slots = vec![None; p.steps.len()];
    for &id in blocks.iter().flatten() {
        let step = &p.steps[id];
        if let Instruction::Apply(Operator::Hash(op), args) = &step.instruction
            && (*op == HashOp::SlotValue || *op == HashOp::Replace && reuse[id])
            && let map = args[0]
            && reuse[map]
            && p.steps[map].block == step.block
            && let Instruction::Apply(Operator::Hash(HashOp::Ensure), inputs) =
                &p.steps[map].instruction
            && inputs[1] == args[1]
        {
            slots[map] = Some(map);
            slots[id] = Some(map);
        }
    }
    slots
}

impl Emitter {
    fn update(&mut self, pad: &str, id: usize, input: &str, reuse: bool) -> String {
        if reuse {
            return input.into();
        }
        writeln!(self.code, "{pad}auto updated{id} = {input};").unwrap();
        format!("updated{id}")
    }

    pub(super) fn failure(&mut self, pad: &str, message: &str, string: bool) {
        if matches!(self.boundary, Boundary::Cpp | Boundary::Frame) {
            self.includes.insert("stdexcept");
            writeln!(self.code, "{pad}throw std::runtime_error({message});").unwrap();
        } else {
            self.includes.insert("cstdio");
            let suffix = if string { ".c_str()" } else { "" };
            writeln!(
                self.code,
                "{pad}std::fprintf(stderr, \"%s\\n\", {message}{suffix});\n{pad}return 1;"
            )
            .unwrap();
        }
    }

    pub(super) fn guard(
        &mut self,
        pad: &str,
        condition: &str,
        s: &Step,
        kind: &'static str,
        detail: &str,
    ) {
        writeln!(self.code, "{pad}if ({condition}) {{").unwrap();
        self.failure(
            &format!("{pad}    "),
            &quote(&s.runtime_error(kind, detail)),
            false,
        );
        writeln!(self.code, "{pad}}}").unwrap();
    }

    fn print(&mut self, pad: &str, ty: &Ty, value: &str, stream: &str) -> Result<(), String> {
        self.includes.insert("cstdio");
        let text = match ty {
            Ty::I64 => format!("\"%lld\", static_cast<long long>({value})"),
            Ty::U8 | Ty::Usize => format!("\"%llu\", static_cast<unsigned long long>({value})"),
            Ty::Bool => format!("\"%s\", {value} ? \"true\" : \"false\""),
            Ty::F64 => format!("\"%.17g\", {value}"),
            Ty::Null => {
                // The input can be a named value produced by an effectful
                // call, even though its representation is constant.
                writeln!(self.code, "{pad}(void)({value});").unwrap();
                "\"NULL\"".to_string()
            }
            Ty::String => {
                writeln!(self.code,"{pad}for (char ch : {value}) std::fprintf({stream}, \"%c\", static_cast<unsigned char>(ch));").unwrap();
                return Ok(());
            }
            Ty::Struct(record) if record.is_tuple() => {
                self.includes.insert("tuple");
                writeln!(self.code, "{pad}std::fputs(\"(\", {stream});").unwrap();
                for (i, field) in record.0.fields.iter().enumerate() {
                    if i != 0 {
                        writeln!(self.code, "{pad}std::fputs(\", \", {stream});").unwrap();
                    }
                    self.print(pad, &field.ty, &format!("std::get<{i}>({value})"), stream)?;
                }
                writeln!(self.code, "{pad}std::fputs(\")\", {stream});").unwrap();
                return Ok(());
            }
            Ty::Enum(_) if let Some(item) = host::option_item(ty) => {
                writeln!(
                    self.code,
                    "{pad}if (({value}).has_value()) {{\n{pad}    std::fputs(\"Some(\", {stream});"
                )
                .unwrap();
                self.print(&format!("{pad}    "), item, &format!("*({value})"), stream)?;
                writeln!(self.code,"{pad}    std::fputs(\")\", {stream});\n{pad}}} else std::fputs(\"None\", {stream});").unwrap();
                return Ok(());
            }
            Ty::ByteView => {
                return self.print(pad, &Ty::Vector(crate::value::Element::U8), value, stream);
            }
            Ty::Vector(e) => {
                writeln!(self.code,"{pad}{{\n{pad}    std::fputs(\"[\", {stream});\n{pad}    bool first = true;\n{pad}    for (const auto& item : {value}) {{\n{pad}        if (!first) std::fputs(\", \", {stream});\n{pad}        first = false;").unwrap();
                self.print(&format!("{pad}        "), &e.ty(), "item", stream)?;
                writeln!(
                    self.code,
                    "{pad}    }}\n{pad}    std::fputs(\"]\", {stream});\n{pad}}}"
                )
                .unwrap();
                return Ok(());
            }
            _ => return Err(format!("printing {ty:?}")),
        };
        writeln!(self.code, "{pad}std::fprintf({stream}, {text});").unwrap();
        Ok(())
    }

    fn format_string(
        &mut self,
        plan: &FormatPlan,
        types: &[&Ty],
        args: &[&str],
    ) -> Result<String, String> {
        self.includes.insert("string");
        let mut inputs = types.iter().zip(args);
        let mut parts = Vec::new();
        for piece in &plan.0 {
            let FormatPiece::Hole(spec) = piece else {
                if let FormatPiece::Text(t) = piece {
                    parts.push(self.literal(&Value::String(t.clone().into()))?);
                }
                continue;
            };
            let (&ty, &v) = inputs.next().ok_or("missing format argument")?;
            if *spec == FormatSpec::default() && ty != &Ty::F64 {
                parts.push(match ty {
                    Ty::String => v.into(),
                    Ty::Bool => format!("std::string({v} ? \"true\" : \"false\")"),
                    Ty::I64 | Ty::U8 | Ty::Usize => format!("std::to_string({v})"),
                    _ => return Err(format!("formatting {ty:?}")),
                });
                continue;
            }
            let mut field = spec.clone();
            let value = match (ty, field.kind.as_str()) {
                (Ty::I64 | Ty::U8 | Ty::Usize, "b" | "o" | "x" | "X" | "")
                    if field.precision.is_none() =>
                {
                    if ty == &Ty::I64 && !field.kind.is_empty() {
                        self.includes.insert("stdint.h");
                        format!("static_cast<uint64_t>({v})")
                    } else {
                        v.into()
                    }
                }
                (Ty::F64, "" | "e" | "E") => {
                    if field.kind.is_empty() && field.precision.is_some() {
                        field.kind.push('f');
                    }
                    v.into()
                }
                (Ty::String | Ty::Bool, "")
                    if field.sign.is_none()
                        && !field.alternate
                        && !field.zero_pad
                        && (ty == &Ty::String || field.precision.is_none()) =>
                {
                    v.into()
                }
                _ => return Err(format!("formatting {ty:?} with {spec:?}")),
            };
            self.includes.insert("format");
            let template = FormatPlan(vec![FormatPiece::Hole(field)]).template();
            parts.push(format!("std::format({}, {value})", quote(&template)));
        }
        Ok(if parts.is_empty() {
            "std::string{}".into()
        } else {
            parts.join(" + ")
        })
    }

    pub(super) fn expression(
        &mut self,
        p: &Checked,
        id: usize,
        names: &[String],
        moves: &LastUses,
        slot: Option<usize>,
        pad: &str,
    ) -> Result<String, String> {
        use Operator::*;
        let s = &p.steps[id];
        let (op, ids) = match &s.instruction {
            Instruction::BlockArgument(_) => unreachable!(),
            Instruction::Alias(input) => {
                return Ok(self.take(
                    &names[*input],
                    matches!(s.ty, Ty::Future(_)) || moves.step(id, *input),
                ));
            }
            Instruction::Literal(v) => return self.literal(v),
            Instruction::Apply(op, ids) => (op, ids),
            Instruction::RustCall(..) => return Err("Rust calls".into()),
            #[cfg(feature = "ts")]
            Instruction::TsCall(..) => return Err("TypeScript calls".into()),
        };
        let args = ids.iter().map(|&i| names[i].as_str()).collect::<Vec<_>>();
        let types = ids.iter().map(|&i| &p.steps[i].ty).collect::<Vec<_>>();
        let a = args.first().copied().unwrap_or("");
        let b = args.get(1).copied().unwrap_or("");
        let consume = |i: usize| moves.step(id, ids[i]);
        Ok(match op {
            Await => format!("{a}.get()"),
            Print => {
                self.print(pad, types[0], a, "stdout")?;
                writeln!(self.code, "{pad}std::fputs(\"\\n\", stdout);").unwrap();
                a.into()
            }
            Format(plan) => self.format_string(plan, &types, &args)?,
            PrintFormatted(kind, plan) => {
                self.includes.insert("cstdio");
                let stream = if kind.stderr() { "stderr" } else { "stdout" };
                if plan.specs().any(|spec| *spec != FormatSpec::default())
                    || plan
                        .0
                        .iter()
                        .any(|p| matches!(p, FormatPiece::Text(t) if t.contains('\0')))
                {
                    let text = self.format_string(plan, &types, &args)?;
                    self.print(pad, &Ty::String, &text, stream)?;
                } else {
                    let mut inputs = types.iter().zip(&args);
                    for part in &plan.0 {
                        match part {
                            FormatPiece::Text(t) => {
                                writeln!(self.code, "{pad}std::fputs({}, {stream});", quote(t))
                                    .unwrap()
                            }
                            FormatPiece::Hole(_) => {
                                let (ty, value) = inputs.next().ok_or("missing format argument")?;
                                self.print(pad, ty, value, stream)?;
                            }
                        }
                    }
                }
                if kind.newline() {
                    writeln!(self.code, "{pad}std::fputs(\"\\n\", {stream});").unwrap();
                }
                String::new()
            }
            Assert | AssertEq | AssertNe => {
                let test = match op {
                    Assert => format!("!({a})"),
                    AssertEq => format!("{a} != {b}"),
                    _ => format!("{a} == {b}"),
                };
                self.guard(
                    pad,
                    &test,
                    s,
                    "AssertionError",
                    if *op == Assert {
                        "expected true, actual false"
                    } else {
                        "comparison failed"
                    },
                );
                String::new()
            }
            Not => format!("!({a})"),
            Eq | Ne | Gt | Ge | Lt | Le if s.ty == Ty::Bool && types[0] == types[1] => {
                let sign = match op {
                    Eq => "==",
                    Ne => "!=",
                    Lt => "<",
                    Le => "<=",
                    Gt => ">",
                    _ => ">=",
                };
                format!("({a} {sign} {b})")
            }
            Construct(record) if queues::is_queue(record) => self.take(a, true),
            Construct(record) if record.is_borrow() => a.into(),
            Closure(_) | Construct(_) | Vector => {
                let ty = self.ty(&s.ty)?;
                let fields = args
                    .iter()
                    .enumerate()
                    .map(|(i, v)| -> Result<String, String> {
                        if ids[..i].contains(&ids[i]) {
                            // Tuple forwarding constructors take references. Make
                            // repeated inputs distinct values before forwarding.
                            Ok(format!("static_cast<{}>({v})", self.ty(types[i])?))
                        } else {
                            Ok(self.take(v, consume(i)))
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                format!("{ty}{{{}}}", fields.join(", "))
            }
            Capture(index) => {
                self.includes.insert("tuple");
                format!("std::get<{index}>({a})")
            }
            Field(name) if let Ty::Struct(record) = types[0] => {
                if record.is_borrow() {
                    return Ok(a.into());
                }
                let index = record
                    .0
                    .fields
                    .iter()
                    .position(|f| f.name == *name)
                    .ok_or("unknown record field")?;
                self.includes.insert("tuple");
                self.take(&format!("std::get<{index}>({a})"), consume(0))
            }
            CopyBorrowed | ReadReferent(_) => a.into(),
            Variant(e, tag) => {
                let ty = self.ty(&s.ty)?;
                if host::option_item(&s.ty).is_some() {
                    if *tag == 0 {
                        let a = self.take(a, consume(0));
                        format!("{ty}{{{a}}}")
                    } else {
                        format!("{ty}{{}}")
                    }
                } else if host::result_items(&s.ty).is_none() {
                    if e.0.variants.iter().all(|v| v.fields.is_empty()) {
                        format!("int64_t{{{tag}}}")
                    } else {
                        format!(
                            "{ty}{{std::variant_alternative_t<{tag}, {ty}>{{{{{}}}}}}}",
                            args.join(", ")
                        )
                    }
                } else if *tag == 0 {
                    format!("{ty}{{true, {a}, {{}}}}")
                } else {
                    format!("{ty}{{false, {{}}, {a}}}")
                }
            }
            Discriminant => {
                self.includes.insert("stdint.h");
                let field = if host::option_item(types[0]).is_some() {
                    "has_value()"
                } else if host::result_items(types[0]).is_some() {
                    "ok"
                } else if let Ty::Enum(e) = types[0] {
                    if e.0.variants.iter().all(|v| v.fields.is_empty()) {
                        return Ok(a.into());
                    }
                    // The SDK supports holds_alternative but not variant::index.
                    let n = e.0.variants.len();
                    let mut test = format!("int64_t{{{}}}", n - 1);
                    for i in (0..n - 1).rev() {
                        test = format!("{} ? int64_t{{{i}}} : {test}", errors::holds(a, i));
                    }
                    return Ok(format!("({test})"));
                } else {
                    return Err("this enum".into());
                };
                format!("({a}.{field} ? int64_t{{0}} : int64_t{{1}})")
            }
            Payload(tag, 0) if host::result_items(types[0]).is_some() => {
                format!("{a}.{}", if *tag == 0 { "value" } else { "error" })
            }
            Payload(0, 0) | Unwrap if host::option_item(types[0]).is_some() => {
                self.guard(
                    pad,
                    &format!("!{a}.has_value()"),
                    s,
                    "Panic",
                    "called Option::unwrap on None",
                );
                format!("(*{a})")
            }
            Payload(tag, field) => format!("std::get<{field}>(std::get<{tag}>({a}).fields)"),
            Unwrap if host::result_items(types[0]).is_some() => {
                self.guard(
                    pad,
                    &format!("!{a}.ok"),
                    s,
                    "Panic",
                    "called Result::unwrap on Err",
                );
                format!("{a}.value")
            }
            CheckResult { diagnostic } if let Some((_, error)) = host::result_items(types[0]) => {
                self.result_failure(pad, error, a, &s.runtime_error(diagnostic.kind(), ""));
                String::new()
            }
            AsBytes => {
                let ty = self.ty(&s.ty)?;
                format!("{ty}({a}.begin(), {a}.end())")
            }
            // The private byte view owns its snapshot. A final to_vec can
            // hand off that storage without copying it a second time.
            CopyBytes => self.take(a, consume(0)),
            FromUtf8 => {
                self.includes.extend(["stdint.h", "string"]);
                self.helpers.insert(buffers::UTF8);
                let text = format!("text{id}");
                writeln!(
                    self.code,
                    "{pad}std::string {text}({a}.begin(), {a}.end());"
                )
                .unwrap();
                self.guard(
                    pad,
                    &format!("airr_utf8_count({text}) < 0"),
                    s,
                    "Utf8Error",
                    "invalid UTF-8 byte sequence",
                );
                self.take(&text, true)
            }
            Nchar => {
                self.includes.extend(["stdint.h", "string"]);
                let unit = nchar_unit(p, ids);
                let bytes = format!("static_cast<int64_t>({a}.size())");
                if unit == Some("bytes") {
                    return Ok(bytes);
                }
                let input = &p.steps[ids[0]];
                let count = if self.boundary == Boundary::C
                    && input.block == 0
                    && matches!(input.instruction, Instruction::BlockArgument(_))
                {
                    // The C wrapper already counted this immutable input
                    // while checking UTF-8.
                    format!("v{}_chars", ids[0])
                } else {
                    self.helpers.insert(buffers::UTF8);
                    format!("airr_utf8_count({a})")
                };
                if unit == Some("chars") {
                    count
                } else {
                    self.guard(
                        pad,
                        &format!("{b} != \"chars\" && {b} != \"bytes\""),
                        s,
                        "ArgumentError",
                        "nchar type must be chars or bytes",
                    );
                    format!("({b} == \"bytes\" ? {bytes} : {count})")
                }
            }
            Length | StringLen | Hash(HashOp::Len) => {
                self.includes.extend(["iterator", "stdint.h"]);
                format!("static_cast<{}>(std::ssize({a}))", self.ty(&s.ty)?)
            }
            SliceSlot(_) => {
                // A slot records only an index. The checked IR performs any
                // later read or write through the current vector owner.
                self.includes.extend(["stdint.h", "utility"]);
                let ty = self.ty(&s.ty)?;
                format!(
                    "(static_cast<uint64_t>({b}) < {a}.size() ? {ty}{{std::in_place, static_cast<int64_t>({b})}} : std::nullopt)"
                )
            }
            SliceFirst(_) => {
                self.includes.insert("utility");
                let ty = self.ty(&s.ty)?;
                format!("({a}.empty() ? {ty}{{}} : {ty}{{std::in_place, {a}.front()}})")
            }
            Index | SetElement | StoreElement
                if matches!(types[0], Ty::Vector(_) | Ty::ByteView)
                    && matches!(types[1], Ty::I64 | Ty::Usize) =>
            {
                self.includes.insert("stdint.h");
                self.guard(
                    pad,
                    &format!("static_cast<uint64_t>({b}) >= {a}.size()"),
                    s,
                    "IndexError",
                    "vector index out of bounds",
                );
                let index = format!("static_cast<uint64_t>({b})");
                if *op == Index {
                    // Materialize the element, including vector<bool>'s proxy.
                    format!("static_cast<{}>({a}[{index}])", self.ty(&s.ty)?)
                } else {
                    let name = self.update(pad, id, a, consume(0));
                    writeln!(self.code, "{pad}{name}[{index}] = {};", args[2]).unwrap();
                    self.take(&name, true)
                }
            }
            Slice if matches!(types[0], Ty::Vector(_) | Ty::ByteView) => {
                let end = args[2];
                self.includes.insert("stdint.h");
                self.guard(
                    pad,
                    &format!("{b} < 0 || {end} < {b} || static_cast<uint64_t>({end}) > {a}.size()"),
                    s,
                    "IndexError",
                    "slice requires 0 <= start <= end <= vector length",
                );
                if consume(0)
                    && matches!(
                        p.steps[ids[1]].instruction,
                        Instruction::Literal(Value::I64(0))
                    )
                {
                    // Vec::pop drops the last item and keeps its allocation.
                    let input = self.take(a, true);
                    writeln!(self.code, "{pad}auto slice{id} = {input};\n{pad}slice{id}.resize(static_cast<uint64_t>({end}));").unwrap();
                } else {
                    let ty = self.ty(&s.ty)?;
                    let index = if self.paths.is_some() {
                        format!("index{id}")
                    } else {
                        "i".into()
                    };
                    writeln!(self.code, "{pad}{ty} slice{id};\n{pad}for (auto {index} = {b}; {index} < {end}; ++{index}) slice{id}.push_back({a}[static_cast<uint64_t>({index})]);").unwrap();
                }
                self.take(&format!("slice{id}"), true)
            }
            ReserveHint if matches!(types[0], Ty::Vector(_)) => {
                // A failed hint must not alter the program or its error path.
                writeln!(self.code, "{pad}(void){b};").unwrap();
                self.take(a, consume(0))
            }
            EmptyPrefix if matches!(types[0], Ty::Vector(_)) => format!("{}{{}}", self.ty(&s.ty)?),
            Append | ExtendPrefix if matches!(types[0], Ty::Vector(_)) => {
                let name = self.update(pad, id, a, consume(0));
                writeln!(self.code, "{pad}{name}.push_back({b});").unwrap();
                self.take(&name, true)
            }
            Hash(h) => {
                let reuse = !args.is_empty() && consume(0);
                let mut args = args;
                let value;
                if matches!(h, HashOp::Put | HashOp::Replace | HashOp::Ensure) {
                    value = self.take(args[2], consume(2));
                    args[2] = &value;
                }
                if let Some(entry) = slot {
                    match h {
                        HashOp::SlotValue => return Ok(format!("slot{entry}")),
                        HashOp::Ensure => {
                            let insert = format!("{a}.try_emplace({b}, {})", args[2]);
                            writeln!(self.code, "#ifdef __SAFE_CXX__\n{pad}(void){insert};\n{pad}auto& slot{id} = {a}.at({b});\n#else\n{pad}auto& slot{id} = {insert}.first->second;\n#endif").unwrap();
                        }
                        HashOp::Replace => {
                            writeln!(self.code, "{pad}slot{entry} = {};", args[2]).unwrap()
                        }
                        _ => unreachable!(),
                    }
                    return Ok(String::new());
                }
                self.hash(id, h, &s.ty, &types, &args, reuse, pad)?
            }
            _ => self.numeric(s, op, &types, &args, pad)?,
        })
    }

    pub(super) fn change(&mut self, op: &HashOp, name: &str, key: &str) -> String {
        if *op == HashOp::SetInsert {
            format!("{name}.insert({key}).second")
        } else {
            self.helpers.insert(REMOVE);
            format!("airr_remove({name}, {key})")
        }
    }

    fn hash(
        &mut self,
        id: usize,
        op: &HashOp,
        ty: &Ty,
        types: &[&Ty],
        args: &[&str],
        reuse: bool,
        pad: &str,
    ) -> Result<String, String> {
        use HashOp::*;
        if let New(_) = op {
            return Ok(format!("{}{{}}", self.ty(ty)?));
        }
        let Some(Ty::Hash(table)) = types.first() else {
            return Err("this hash operation".into());
        };
        let map = table.value().is_some();
        let a = args[0];
        let b = args.get(1).copied().unwrap_or("");
        if op.needs_key() && *types[1] != *table.key() {
            return Err("non-scalar hash queries".into());
        }
        let found = format!("{a}.find({b}) != {a}.end()");
        Ok(match op {
            Rebind => self.take(a, reuse),
            Entry(..) => b.into(),
            Contains => format!("({found})"),
            Get(..) | Previous(_) | GetOrDefault => {
                self.includes.extend(["optional", "stdexcept"]);
                self.helpers.insert(GET);
                let read = format!("airr_get({a}, {b})");
                if *op == GetOrDefault {
                    format!("{read}.value_or({})", args[2])
                } else {
                    read
                }
            }
            SlotValue => format!("{a}.at({b})"),
            Keys | Entries => {
                let ty = self.ty(ty)?;
                let item = match (op, map) {
                    (Keys, true) => "pair.first",
                    (Keys, false) => "pair",
                    (_, true) => "std::tuple{pair.first, pair.second}",
                    (_, false) => "std::tuple{pair, std::tuple<>{}}",
                };
                self.includes.insert("iterator");
                writeln!(self.code,"{pad}{ty} items{id}{{}};\n{pad}items{id}.reserve(std::size({a}));\n{pad}for (const auto& pair : {a}) items{id}.push_back({item});").unwrap();
                self.take(&format!("items{id}"), true)
            }
            Put | Replace | Remove | SetInsert | SetRemove | Ensure => {
                let name = self.update(pad, id, a, reuse);
                let call = match op {
                    SetInsert | SetRemove | Remove => self.change(op, &name, b),
                    Ensure => format!("{name}.try_emplace({b}, {})", args[2]),
                    _ => format!("{name}[{b}] = {}", args[2]),
                };
                let result = if matches!(op, SetInsert | SetRemove) {
                    self.includes.insert("tuple");
                    writeln!(self.code, "{pad}bool changed{id} = {call};").unwrap();
                    format!("std::tuple{{changed{id}, {}}}", self.take(&name, true))
                } else {
                    writeln!(self.code, "{pad}(void)({call});").unwrap();
                    self.take(&name, true)
                };
                result
            }
            _ => return Err("this hash operation".into()),
        })
    }
}
