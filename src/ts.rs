//! TypeScript emission from checked AirR. No filesystem or runtime dependency.
#[cfg(any(feature = "compiler", target_arch = "wasm32"))]
use crate::aot::source_map::Site;
use crate::{
    cfg::{Cfg, Runtime},
    check::{self, Checked, Instruction, Step, Terminator},
    diagnostic::{Diagnostic, Position},
    value::{EnumType, RustNumber, Ty},
};
use std::{collections::BTreeSet, fmt::Write};

#[cfg(feature = "compiler")]
pub(crate) mod bindings;
mod boundary;
pub(crate) mod callback;
mod collections;
mod contracts;
pub(crate) use exports::check_boundary;
#[cfg(feature = "compiler")]
pub(crate) mod cli;
mod exports;
mod expression;
mod flow;
mod foreign;
mod format;
mod hash;
pub(crate) mod inline;
pub(crate) mod js;
mod locals;
use locals::{Emit, Locals};
mod numeric;
mod opaque;
#[cfg(feature = "compiler")]
pub(crate) mod policy;
mod scalars;
mod storage;
// The standalone scanner and the compiler share token boundaries.
#[doc(hidden)]
pub use inline::block as expression_block_len;
#[cfg(feature = "compiler")]
pub(crate) mod repl;
pub use exports::Module;

#[derive(Clone)]
pub(crate) enum Target {
    Inline {
        body: String,
        lines_before: usize,
        column: usize,
    },
    Callback,
    Queue(js::queues::Op),
    Js {
        name: String,
        fallible: bool,
        callback: Option<Box<crate::parser::TypeName>>,
    },
    #[cfg(feature = "compiler")]
    Binding {
        module: std::path::PathBuf,
        name: String,
        placement: Option<Box<policy::Placement>>,
        pure_callbacks: bool,
        is_async: bool,
        optional: bool,
        callbacks: Vec<Option<crate::parser::TypeName>>,
    },
}

impl Target {
    pub(crate) fn requires_pure_callback(&self) -> bool {
        #[cfg(feature = "compiler")]
        if let Self::Binding { pure_callbacks, .. } = self {
            return *pure_callbacks;
        }
        false
    }

    pub(crate) fn check_value(
        &self,
        project: &crate::modules::Project<'_>,
        ty: &Ty,
        pos: Position,
        caller: Option<&check::InlineSite>,
    ) -> Result<(), Diagnostic> {
        // The private storage never crosses an adapter or public boundary.
        if matches!(self, Self::Queue(_))
            && matches!(ty, Ty::RustObject(crate::value::RustObject::Container))
        {
            return Ok(());
        }
        if let Self::Js { name, .. } = self {
            // Only the owner API may handle a registration. Adapters get
            // the callable, never the ability to forge a release function.
            if name.starts_with("JsCallback::")
                && let Ty::Struct(record) = ty
                && matches!(
                    opaque::host(record),
                    Some(opaque::Host::Standard(opaque::Js::Callback))
                )
            {
                return Ok(());
            }
            return exports::check_value(project, ty, pos, exports::Boundary::Standard)
                .map_err(|error| callback::at_caller(project, caller, error));
        }
        #[cfg(feature = "compiler")]
        if matches!(self, Self::Binding { .. }) {
            return exports::check_value(project, ty, pos, exports::Boundary::Binding);
        }
        check_boundary(project, ty, pos)
    }
}

pub(crate) struct Call {
    pub target: Target,
    pub names: Vec<String>,
    pub callbacks: std::collections::BTreeMap<usize, callback::Body>,
}

/// Generate a portable library without running its top-level code.
pub fn module(source: &str) -> Result<Module, Diagnostic> {
    let mut cfg = Cfg::single_file();
    cfg.runtime = Runtime::Portable;
    crate::frontend::configured_project(source, false, cfg, |project| exports::generate(project))
}

/// Generate a portable ES module from a single script with the embedded standard library.
pub fn transpile(source: &str) -> Result<String, Diagnostic> {
    let mut cfg = Cfg::single_file();
    cfg.runtime = Runtime::Portable;
    crate::frontend::configured_project(source, false, cfg, |project| {
        let program = check::check_file(project, 0, None)?;
        script(program.as_ref(), None)
    })
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn browser(source: &str) -> Result<Module, Diagnostic> {
    let mut cfg = Cfg::single_file();
    cfg.runtime = Runtime::Browser;
    crate::frontend::configured_project(source, false, cfg, |project| {
        let program = check::check_file(project, 0, None)?;
        if program.is_none()
            && project.modules[0]
                .file
                .functions
                .iter()
                .any(|f| f.is_module_export())
        {
            return exports::generate(project);
        }
        script_module(program.as_ref(), None)
    })
}

fn quote(s: &str) -> String {
    serde_json::to_string(s).unwrap()
}

// Templates carry operand IDs until the final write, so source columns
// follow the actual spelling. JSON quoting escapes NUL in user strings and
// embedded TypeScript bodies are emitted separately, outside templates.
fn operand(id: usize) -> String {
    format!("\0{id}\0")
}

fn unsupported(step: &Step, what: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::new(
        "BackendError",
        step.pos,
        format!("TypeScript does not support {what}"),
    )
    .in_file(&step.source)
}

fn payload(e: &EnumType, variant: usize) -> &'static str {
    if e.0.name == "Result" && e.0.arguments.len() == 2 && e.0.variants[variant].name == "Err" {
        "error"
    } else {
        "value"
    }
}

// Keep single-field variants (notably Result and Option) unwrapped. A
// multi-field variant has one tuple payload on both sides of the boundary.
fn payload_type(fields: &[Ty]) -> Option<std::borrow::Cow<'_, Ty>> {
    use std::borrow::Cow;
    match fields {
        [] => None,
        [t] => Some(Cow::Borrowed(t)),
        _ => Some(Cow::Owned(Ty::Struct(crate::value::RecordType::tuple(
            fields.to_vec(),
        )))),
    }
}

// Internal types are structural. Only the public signature introduces exported names.
fn type_name(ty: &Ty) -> Option<String> {
    shape(ty, None)
}

fn external_type(ty: &Ty) -> Option<String> {
    shape(ty, Some(boundary::Direction::IntoJs))
}

// Named records use slots inside checked AirR code and names at JS boundaries.
fn shape(ty: &Ty, direction: Option<boundary::Direction>) -> Option<String> {
    let external = direction.is_some();
    Some(match ty {
        Ty::BigInt
        | Ty::Nat
        | Ty::I64
        | Ty::Usize
        | Ty::RustNumber(
            RustNumber::U64 | RustNumber::Isize | RustNumber::I128 | RustNumber::U128,
        ) => "bigint".into(),
        Ty::Bool => "boolean".into(),
        Ty::String | Ty::Char => "string".into(),
        Ty::Null => "null".into(),
        Ty::U8
        | Ty::F64
        | Ty::RustNumber(
            RustNumber::I8
            | RustNumber::I16
            | RustNumber::I32
            | RustNumber::U16
            | RustNumber::U32
            | RustNumber::F32,
        ) => "number".into(),
        Ty::ByteView => "Uint8Array".into(),
        Ty::Stream(crate::value::Stream::Stdout | crate::value::Stream::Stderr) => {
            "typeof process.stdout".into()
        }
        Ty::Vector(e) => format!("Array<{}>", shape(&e.ty(), direction)?),
        Ty::Hash(table) => hash::shape(table, |t| shape(t, direction))?,
        Ty::RustObject(crate::value::RustObject::Container) if direction.is_none() => {
            "unknown".into()
        }
        Ty::Future(f) if !external => format!("() => Promise<{}>", type_name(&f.0.output)?),
        Ty::Closure(c) => {
            if let crate::value::Code::TsCallback(input, result) = &c.0.code {
                return callback::signature(input, result, external_type);
            }
            if external {
                return None;
            }
            let fields =
                c.0.captures
                    .iter()
                    .map(|f| type_name(&f.ty))
                    .collect::<Option<Vec<_>>>()?;
            format!("[{}]", fields.join(", "))
        }
        Ty::Struct(s) if let Some(host) = opaque::host(s) => {
            // A returned function can have a narrower argument list. Verify
            // callability here without promising it accepts every JS value.
            if direction == Some(boundary::Direction::IntoAirR)
                && matches!(host, opaque::Host::Standard(opaque::Js::Function))
            {
                "((...args: never[]) => unknown)".into()
            } else {
                host.type_name(external)
            }
        }
        // The checker validates loans before lowering. Read-only Ref<T>
        // values can use the referent directly, without the host loan token.
        Ty::Struct(s) if s.is_borrow() && !external => type_name(&s.0.arguments[0])?,
        Ty::Struct(s) if s.is_entry() && !external => type_name(&s.0.arguments[0])?,
        Ty::Struct(s) if s.is_box() && !external && s.object_trait().is_none() => {
            "{ value: unknown }".into()
        }
        Ty::Struct(s) if s.is_box() || s.is_borrow() || s.is_entry() => return None,
        Ty::Struct(s) => {
            let named = external && !s.is_array() && !s.is_tuple();
            let fields =
                s.0.fields
                    .iter()
                    .map(|f| {
                        let t = shape(&f.ty, direction)?;
                        Some(if named {
                            format!("{}: {t}", quote(&f.name))
                        } else {
                            t
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
            if named {
                format!("{{ {} }}", fields.join(", "))
            } else {
                format!("[{}]", fields.join(", "))
            }
        }
        Ty::Enum(e) => {
            let mut cases = vec![];
            for (i, v) in e.0.variants.iter().enumerate() {
                let tag = quote(&v.name);
                cases.push(match payload_type(&v.fields) {
                    None => format!("{{ tag: {tag} }}"),
                    Some(ty) => format!(
                        "{{ tag: {tag}, {}: {} }}",
                        payload(e, i),
                        shape(&ty, direction)?
                    ),
                });
            }
            // An empty enum such as Infallible has no inhabitants.
            if cases.is_empty() {
                "never".into()
            } else {
                cases.join(" | ")
            }
        }
        _ => return None,
    })
}

#[derive(Default)]
struct Emitter {
    types: exports::Types,
    #[cfg(feature = "compiler")]
    imports: Vec<foreign::Import>,
    #[cfg(feature = "compiler")]
    host_imports: bool,
    expressions: String,
    #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
    expression_sites: Vec<Site>,
    bun_args: Option<&'static str>,
    helpers: BTreeSet<&'static str>,
    js_sites: Vec<(String, String)>,
    conversions: Vec<(Ty, boundary::Direction)>,
    callback_count: usize,
    body: String,
    #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
    sites: Vec<Site>,
}

pub(crate) fn script(
    program: Option<&Checked>,
    bun_args: Option<&'static str>,
) -> Result<String, Diagnostic> {
    Ok(script_module(program, bun_args)?.source)
}

// Script statements and REPL cells may suspend without an explicit async main.
fn suspends(program: &Checked) -> bool {
    program.is_async
        || program.steps.iter().any(|s| {
            matches!(
                s.instruction,
                Instruction::Apply(crate::value::Operator::Await, _)
            )
        })
}

pub(crate) fn script_module(
    program: Option<&Checked>,
    bun_args: Option<&'static str>,
) -> Result<Module, Diagnostic> {
    let mut emitter = Emitter {
        bun_args,
        ..Default::default()
    };
    if let Some(program) = program {
        let (header, run) = if suspends(program) {
            (
                "async function $main(): Promise<void> {\n",
                "await $main();",
            )
        } else {
            ("function $main(): void {\n", "$main();")
        };
        emitter.body.push_str(header);
        emitter.function(program, Locals::new(program, false), false, None)?;
        emitter.body.push_str("}\n");
        if bun_args.is_some() {
            emitter.helpers.insert(expression::PROCESS);
            writeln!(emitter.body, "try {{\n  {run}\n}} catch (error) {{\n  console.error(error instanceof Error ? error.message : String(error));\n  process.exitCode = 1;\n}}").unwrap();
        } else {
            writeln!(emitter.body, "{run}").unwrap();
        }
    }
    Ok(emitter.product("", String::new()))
}

impl Emitter {
    fn product(self, header: &str, declarations: String) -> Module {
        let mut code = String::from("// Generated by AirR\nexport {};\n");
        for helper in self.helpers {
            code.push_str(helper);
            code.push('\n');
        }
        code.push_str(header);
        for (i, (call, check)) in self.js_sites.iter().enumerate() {
            writeln!(code, "const $jsSite{i} = [{call}, {check}] as const;").unwrap();
        }
        #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
        let expressions = code.len();
        code.push_str(&self.expressions);
        #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
        let body = code.len();
        code.push_str(&self.body);
        // The two editor panes link lines in the current buffer only. Walk
        // the assembled output once, after inserting helpers and callbacks.
        #[cfg(target_arch = "wasm32")]
        let mappings = {
            let mut rows = Vec::new();
            let (mut offset, mut line) = (0, 1);
            for (base, sites) in [(expressions, &self.expression_sites), (body, &self.sites)] {
                for site in sites
                    .iter()
                    .filter(|s| s.file.as_ref() == crate::frontend::ENTRY)
                {
                    let end = base + site.offset;
                    line += code[offset..end].bytes().filter(|&b| b == b'\n').count();
                    offset = end;
                    rows.push((line, site.pos.line, site.pos.column));
                }
            }
            rows
        };
        #[cfg(feature = "compiler")]
        let locations = {
            let mut locations = crate::aot::source_map::Locations::default();
            let sites = [(expressions, self.expression_sites), (body, self.sites)]
                .into_iter()
                .flat_map(|(base, sites)| {
                    sites.into_iter().map(move |mut site| {
                        site.offset += base;
                        site
                    })
                });
            locations.track(&code, sites);
            locations
        };
        Module {
            source: code,
            declarations,
            #[cfg(target_arch = "wasm32")]
            mappings,
            #[cfg(feature = "compiler")]
            imports: self.imports,
            #[cfg(feature = "compiler")]
            host_imports: self.host_imports || !self.types.imports.is_empty(),
            #[cfg(feature = "compiler")]
            type_imports: self.types.imports,
            #[cfg(feature = "compiler")]
            locations,
        }
    }

    fn mark(&mut self, _file: &std::rc::Rc<str>, _pos: Position) {
        #[cfg(any(feature = "compiler", target_arch = "wasm32"))]
        self.sites.push(Site {
            offset: self.body.len(),
            len: 0,
            file: _file.clone(),
            pos: _pos,
        });
    }

    fn mark_step(&mut self, step: &Step) {
        // A direct binding has no AirR body to step into.
        #[cfg(feature = "compiler")]
        if policy::at_entry(&step.instruction)
            && let Some(site) = &step.caller
        {
            return self.mark(&site.artifact_file, site.pos);
        }
        self.mark(&step.artifact_source, step.pos);
    }

    fn write_expression(&mut self, expr: &str, names: &[String], step: &Step, steps: &[Step]) {
        let mut parts = expr.split('\0');
        self.body.push_str(parts.next().unwrap());
        while let Some(index) = parts.next() {
            let id: usize = index.parse().expect("checked operand");
            let input = &steps[id];
            // An earlier binding holds a value, not the site of its use.
            let same_line = input.pos.line == step.pos.line
                && input.pos != step.pos
                && input.artifact_source == step.artifact_source;
            #[cfg(feature = "compiler")]
            let same_line = same_line && !policy::at_entry(&step.instruction);
            if same_line {
                self.mark(&input.artifact_source, input.pos);
            }
            self.body.push_str(&names[id]);
            if same_line {
                self.mark(&step.artifact_source, step.pos);
            }
            self.body.push_str(parts.next().expect("end of operand"));
        }
    }

    fn definition(
        &mut self,
        p: &Checked,
        name: &str,
        callee: Option<usize>,
    ) -> Result<(), Diagnostic> {
        let locals = Locals::new(p, true);
        let mut params = p.blocks[0]
            .arguments
            .iter()
            .map(|&id| {
                let s = &p.steps[id];
                let ty = type_name(&s.ty).ok_or_else(|| unsupported(s, "this parameter type"))?;
                Ok(format!("{}: {ty}", locals.names[id]))
            })
            .collect::<Result<Vec<_>, Diagnostic>>()?;
        if callee.is_some() && p.is_async {
            params.insert(0, "$site: string".into());
        }
        let params = params.join(", ");
        let result = &p.steps[p.outputs[0]];
        let ty = type_name(&result.ty).ok_or_else(|| unsupported(result, "this result type"))?;
        if p.is_async {
            writeln!(
                self.body,
                "async function {name}({params}): Promise<{ty}> {{"
            )
            .unwrap();
        } else {
            writeln!(self.body, "function {name}({params}): {ty} {{").unwrap();
        }
        self.function(p, locals, true, callee.filter(|_| !p.is_async))?;
        self.body.push_str("}\n");
        Ok(())
    }

    // Keep block-argument transfers parallel. Loops and irregular joins use
    // an explicit program counter, with live values shared across cases.
    fn function(
        &mut self,
        p: &Checked,
        locals: Locals,
        returns: bool,
        callee: Option<usize>,
    ) -> Result<(), Diagnostic> {
        if !p.workers.is_empty() {
            return Err(Diagnostic::new(
                "BackendError",
                Position::START,
                "TypeScript does not support parallel execution yet",
            ));
        }
        // A checked entry owns one flat table of callees. Siblings can call
        // each other and different exports can reuse the same indices.
        for (i, callee) in p.functions.iter().enumerate() {
            let prefix = if callee.is_async { "$task" } else { "$fn" };
            self.definition(callee, &format!("{prefix}{i}"), Some(i))?;
        }
        use crate::value::{CharOp, Operator};
        use flow::Part;
        if p.steps.iter().any(|s| s.ty == Ty::Type) {
            expression::check_reflection(p)?;
        }
        let buffers = storage::Buffers::analyze(p);
        let plan = flow::structured(p);
        let dispatch = plan.is_none();
        let plan = plan.unwrap_or_else(|| (0..p.blocks.len()).map(Part::Block).collect());
        let mut blocks = vec![vec![]; p.blocks.len()];
        let names = &locals.names;
        for (id, s) in p.steps.iter().enumerate() {
            if s.analysis_only || s.ty == Ty::Type || locals.emit[id] == Emit::Skip {
                continue;
            }
            let output = match locals.emit[id] {
                Emit::JsValue { output, .. } => output,
                _ => id,
            };
            let s = &p.steps[output];
            if let Ty::Hash(table) = &s.ty
                && !hash::scalar(table.key())
            {
                return Err(unsupported(
                    s,
                    format_args!(
                        "{} key {:?}. Use a string, char, integer, bool or Null key",
                        table.name(),
                        table.key()
                    ),
                ));
            }
            let ty = if buffers.view[id]
                && let Ty::Vector(e) = &s.ty
            {
                type_name(&e.ty()).map(|ty| format!("$View<{ty}>"))
            } else {
                type_name(&s.ty)
            }
            .ok_or_else(|| unsupported(s, format_args!("type {:?}", s.ty)))?;
            if s.block == 0 && matches!(s.instruction, Instruction::BlockArgument(_)) {
                continue;
            }
            if matches!(
                s.instruction,
                Instruction::Apply(Operator::Char(CharOp::Next), _)
            ) {
                writeln!(self.body, "  const $next{id} = $charCursor();").unwrap();
            }
            if (dispatch && locals.emit[id] != Emit::Print)
                || matches!(s.instruction, Instruction::BlockArgument(_))
            {
                writeln!(self.body, "  let {}!: {ty};", names[output]).unwrap();
            }
            if !matches!(s.instruction, Instruction::BlockArgument(_)) {
                blocks[s.block].push((id, ty));
            }
        }
        let tail = callee.and_then(|index| flow::tail_calls(p, index, &blocks));
        if tail.is_some() {
            self.body.push_str("  $tail: while (true) {\n");
        }
        // Entry-only calls must run once, outside the dispatch loop.
        #[cfg(feature = "compiler")]
        let split_entry = dispatch && p.steps.iter().any(|s| policy::at_entry(&s.instruction));
        #[cfg(not(feature = "compiler"))]
        let split_entry = false;
        let begin_dispatch = "  let block = 0;\n  while (true) {\n    switch (block) {\n";
        if split_entry
            && p.blocks.iter().any(|b| {
                crate::check::graph::successors(b)
                    .into_iter()
                    .any(|i| i == 0)
            })
        {
            return Err(Diagnostic::compiler(
                "an entry-only call cannot be re-entered by a loop",
            ));
        }
        if dispatch && !split_entry {
            self.body.push_str(begin_dispatch);
        }
        let mut pad = if dispatch && !split_entry {
            "        "
        } else {
            "  "
        }
        .to_owned();
        let vars = |ids: &[usize]| {
            ids.iter()
                .map(|&n| names[n].as_str())
                .collect::<Vec<_>>()
                .join(", ")
        };
        'parts: for part in plan {
            let i = match part {
                Part::Block(i) => i,
                Part::Else => {
                    writeln!(self.body, "{}}} else {{", &pad[2..]).unwrap();
                    continue;
                }
                Part::End => {
                    pad.truncate(pad.len() - 2);
                    writeln!(self.body, "{pad}}}").unwrap();
                    continue;
                }
            };
            if dispatch && !(split_entry && i == 0) {
                writeln!(self.body, "      case {i}:").unwrap();
            }
            for &(id, ref ty) in &blocks[i] {
                let s = &p.steps[id];
                if tail.as_ref().is_some_and(|ids| ids.contains(&id)) {
                    let args = s.instruction.inputs();
                    self.mark_step(s);
                    if !args.is_empty() {
                        writeln!(
                            self.body,
                            "{pad}[{}] = [{}];",
                            vars(&p.blocks[0].arguments),
                            vars(args)
                        )
                        .unwrap();
                    }
                    writeln!(self.body, "{pad}continue $tail;").unwrap();
                    continue 'parts;
                }
                let mode = locals.emit[id];
                let expression = self.expression(id, &p.steps, &buffers, mode)?;
                let (expr, annotation) = if matches!(s.ty, Ty::Enum(_))
                    && matches!(
                        s.instruction,
                        Instruction::Apply(crate::value::Operator::Variant(..), _)
                            | Instruction::Literal(_)
                    ) {
                    // A known tag would narrow to one variant in TS. AirR still
                    // checks both match arms, including the unreachable one.
                    self.helpers
                        .insert("function $variant<T>(item: T): T { return item; }");
                    (format!("$variant<{ty}>({expression})"), String::new())
                } else if matches!(mode, Emit::JsValue { .. })
                    || matches!(s.instruction, Instruction::Literal(_)) && s.ty == Ty::String
                {
                    (expression, String::new())
                } else {
                    (expression, format!(": {ty}"))
                };
                self.body.push_str(&pad);
                let output = match mode {
                    Emit::JsValue { output, .. } => output,
                    _ => id,
                };
                self.mark_step(&p.steps[output]);
                if mode != Emit::Print {
                    if dispatch {
                        write!(self.body, "{} = ", names[output]).unwrap();
                    } else {
                        write!(self.body, "const {}{annotation} = ", names[output]).unwrap();
                    }
                }
                self.write_expression(&expr, names, s, &p.steps);
                self.body.push_str(";\n");
            }
            if split_entry && i == 0 {
                self.body.push_str(begin_dispatch);
                self.body.push_str("      case 0:\n");
                pad = "        ".into();
            }
            match &p.blocks[i].end {
                Some(Terminator::Return) => {
                    if returns {
                        writeln!(self.body, "{pad}return {};", names[p.outputs[0]]).unwrap();
                    } else if dispatch || tail.is_some() || i + 1 < p.blocks.len() {
                        writeln!(self.body, "{pad}return;").unwrap();
                    }
                }
                Some(Terminator::Branch { condition, yes, no }) => {
                    let condition = &names[*condition];
                    if dispatch {
                        writeln!(
                            self.body,
                            "{pad}block = {condition} ? {yes} : {no};\n{pad}continue;"
                        )
                        .unwrap();
                    } else {
                        writeln!(self.body, "{pad}if ({condition}) {{").unwrap();
                        pad.push_str("  ");
                    }
                }
                Some(Terminator::Jump { to, args }) => {
                    if let [value] = args.as_slice() {
                        writeln!(
                            self.body,
                            "{pad}{} = {};",
                            names[p.blocks[*to].arguments[0]], names[*value]
                        )
                        .unwrap();
                    } else if !args.is_empty() {
                        writeln!(
                            self.body,
                            "{pad}[{}] = [{}];",
                            vars(&p.blocks[*to].arguments),
                            vars(args)
                        )
                        .unwrap();
                    }
                    if dispatch {
                        writeln!(self.body, "{pad}block = {to};\n{pad}continue;").unwrap();
                    }
                }
                Some(Terminator::Panic(id)) => {
                    self.mark(&p.steps[*id].artifact_source, p.steps[*id].pos);
                    self.helpers.insert(expression::FAIL);
                    let prefix = quote(&p.steps[*id].runtime_error("Panic", ""));
                    writeln!(self.body, "{pad}$fail({prefix} + String({}));", names[*id]).unwrap();
                }
                None => return Err(Diagnostic::compiler("unclosed TypeScript block")),
            }
        }
        if dispatch {
            self.body.push_str("    }\n  }\n");
        }
        if tail.is_some() {
            self.body.push_str("  }\n");
        }
        Ok(())
    }
}
