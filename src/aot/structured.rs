//! Emit source-shaped Rust from checked expressions. A source site identifies
//! the resolved operator or library item even when it was imported under an alias.
//! Operations without an equivalent native representation use the CFG emitter.
mod calls;
mod contracts;
mod cursors;
mod expression;
mod fallback;
#[cfg(feature = "compiler")]
mod float;
#[cfg(feature = "compiler")]
mod integer;
mod airr {
    airr_embed::compiler_modules!();
}
pub(super) use airr::identifier::ident;
mod parallel;
mod places;
mod projections;
mod compat_queues;
mod refinements;
mod python;
mod repl;
mod scalars;
#[cfg(feature = "compiler")]
pub(crate) use repl::{repl_cell, package_cell};

use super::columns::scalar_vector;
use super::host::{option_item, result_items};
use crate::{
    check::{Checked, Instruction, SourceSite, Step, Target},
    diagnostic::{Diagnostic, Position},
    modules::{Item, Project},
    parser::{Access, BindingKind, Closure, Expr, Function, Statement},
    value::{Element, Operator, Ty},
};
use std::fmt::Write;
use std::{
    cell::RefCell,
    collections::{BTreeMap, HashMap, HashSet},
};

type Scope = HashMap<String, Binding>;
type MapSourceLocation<'a> = dyn Fn(&str, Position) -> (String, Position) + 'a;
const RUNTIME_ERROR: &str = "airr_host_std::runtime_error::RuntimeError";

#[derive(Default)]
pub(super) struct DiagnosticFiles(RefCell<indexmap::IndexSet<String>>);

impl DiagnosticFiles {
    pub(super) fn emit(&self, rust: &mut String) {
        let files = self.0.borrow();
        if files.is_empty() {
            return;
        }
        rust.push_str(
            "\n#[allow(dead_code)]\nmod __airr_source_files {\n    use airr_host_std::runtime_error::SourceLocation;\n",
        );
        for (index, file) in files.iter().enumerate() {
            writeln!(
                rust,
                "    pub(super) const fn file_{index}(line: usize, column: usize) -> SourceLocation {{\n        SourceLocation({file:?}, line, column)\n    }}"
            )
            .unwrap();
        }
        rust.push_str("}\n");
    }
}

struct RuntimeDiagnostics<'a> {
    files: &'a DiagnosticFiles,
    messages: RefCell<BTreeMap<String, String>>,
    // Interactive inputs can share one checked script but have different
    // source coordinates. Keep the original positions for emitter lookups.
    locate: Option<&'a MapSourceLocation<'a>>,
}

impl RuntimeDiagnostics<'_> {
    fn location(&self, source: &str, pos: Position) -> (String, Position) {
        self.locate
            .map_or_else(|| (source.to_owned(), pos), |locate| locate(source, pos))
    }

    fn at(&self, mut error: Diagnostic, source: &str) -> String {
        let (file, pos) = self.location(error.file.take().as_deref().unwrap_or(source), error.pos);
        error.pos = pos;
        error.at(&file)
    }
}

#[derive(Default)]
struct Definitions {
    fallback: fallback::Fallback,
    exports: BTreeMap<String, String>,
    imported_records: RefCell<BTreeMap<String, String>>,
    owners: RefCell<HashMap<String, (usize, usize)>>,
    items: RefCell<BTreeMap<String, Option<(String, bool)>>>,
    layouts: RefCell<HashMap<String, Ty>>,
    instances: RefCell<HashMap<String, Vec<Ty>>>,
    recursive_calls: RefCell<HashSet<String>>,
    guarded_by_caller: RefCell<HashSet<String>>,
    fallible: HashSet<String>,
}

impl Definitions {
    // Share a whole group or keep it local. Moving only one helper could
    // leave a call to an entry-specific specialization out of scope.
    fn share_functions(&mut self, project: &Project<'_>, shared: &mut BTreeMap<String, String>) {
        let mut private = Vec::new();
        for (name, item) in self.items.get_mut().iter() {
            let Some((code, fallible)) = item else { continue };
            let Some(&(0, i)) = self.owners.get_mut().get(name) else { return };
            let f = &project.modules[0].file.functions[i];
            if *fallible || f.is_generic() || f.contract.active() || f.is_async
                || f.infer_raises || f.returns.is_none() || f.boxed_sources().is_some()
            {
                return;
            }
            // A concrete public function already has its own export.
            if !f.is_module_export() {
                let Some((site, code)) = code.split_once('\n') else { return };
                let Some(body) = code.strip_prefix("pub(super) ") else { return };
                let definition = format!("{site}\n{body}");
                if shared.get(name).is_some_and(|prior| prior != &definition) {
                    return;
                }
                private.push((name.clone(), definition));
            }
        }
        shared.extend(private);
        self.items.get_mut().clear();
    }
}

#[derive(Clone)]
enum Binding {
    ObjectSelf(Ty, crate::modules::TraitId),
    SliceLoan {
        ty: Ty,
        owner: String,
        writable: bool,
    },
    BorrowingClosure {
        arguments: Vec<String>,
        owners: Vec<String>,
        output: Ty,
    },
    Value(Ty),
    // Rust keeps every loan of a record live until its last use. Save its
    // shared fields separately so a later read keeps only that field live.
    SharedFields(Ty),
    BorrowedStr,
    StaticText,
    Indirect {
        ty: Ty,
        mutable: bool,
    },
    Cursor {
        cursor: Cursor,
        reused: bool,
        stored_type: Option<String>,
    },
    Place {
        owner: String,
        place: Place,
        ty: Ty,
    },
    SlicePlace {
        owner: String,
        ty: Ty,
    },
    Snapshot {
        read: Position,
        saved: String,
    },
}

// Keep a saved subscript separate so a call can borrow disjoint elements
// together without reconstructing their indices from Rust source.
#[derive(Clone)]
enum Place {
    Fixed(String),
    Text(String),
    Element {
        base: String,
        index: String,
        fields: String,
    },
}

impl Place {
    fn code(&self) -> String {
        match self {
            Self::Fixed(code) | Self::Text(code) => code.clone(),
            Self::Element { base, index, fields } => format!("{base}[{index}]{fields}"),
        }
    }

    fn read(&self, ty: Ty) -> Value {
        Value {
            code: self.code(),
            ty,
            local: true,
            fallible: false,
        }
    }
}

// A per-call reborrow must refer to the defining local even if a match arm
// introduces a new local with the same spelling.
fn reborrowed_by_closure(scope: &Scope, name: &str) -> bool {
    scope.values().any(|binding| matches!(binding, Binding::BorrowingClosure { arguments, .. } if arguments.iter().any(|n| n == name)))
}

fn callback_argument(name: &str, captures: &[String], arity: usize, scope: &Scope) -> String {
    if captures.is_empty() {
        return format!("&mut {name}");
    }
    let inputs: Vec<_> = (0..arity)
        .map(|i| {
            let mut local = format!("__airr_arg{i}");
            while scope.contains_key(&local) {
                local.push('_');
            }
            local
        })
        .collect();
    let arguments = inputs
        .iter()
        .cloned()
        .chain(captures.iter().map(|n| format!("&mut {n}")))
        .collect::<Vec<_>>()
        .join(", ");
    format!("|{}| {name}({arguments})", inputs.join(", "))
}

// A statically selected method is emitted as a free function.
fn parameter_name(name: &str) -> Option<&str> {
    if name == "self" {
        Some("__airr_self")
    } else {
        ident(name)
    }
}

impl Binding {
    fn read<'p, 'a>(&self, name: &str, repeated: bool) -> Option<Operand<'p, 'a>> {
        match self {
            Self::ObjectSelf(ty, id) => Some(Operand::ObjectSelf(ty.clone(), *id)),
            Self::Indirect { ty, .. } => Some(Operand::Value(Value { code: format!("(*{})", parameter_name(name)?), ty: ty.clone(), local: true, fallible: false })),
            Self::BorrowingClosure { arguments, .. } => Some(Operand::Callback { name: ident(name)?.into(), captures: arguments.clone() }),
            Self::SliceLoan { ty, owner, writable } => Some(Operand::SliceLoan {
                value: Value::new(ident(name)?, ty.clone()), owner: owner.clone(), writable: *writable,
            }),
            Self::BorrowedStr | Self::StaticText => Some(Operand::BorrowedStr {
                value: Value::new(ident(name)?, Ty::String),
                stable: true,
            }),
            Self::Value(ty) | Self::SharedFields(ty) => Some(Operand::Value(Value {
                code: ident(name)?.into(),
                ty: ty.clone(),
                local: true,
                fallible: false,
            })),
            Self::Place { place: Place::Text(code), .. } => Some(Operand::BorrowedStr {
                value: Value::new(code, Ty::String),
                stable: true,
            }),
            Self::Place { place, ty, .. } => Some(Operand::Alias(place.clone(), ty.clone())),
            Self::SlicePlace { ty, .. } => {
                Some(Operand::BorrowedSlice(Value::new(name, ty.clone())))
            }
            Self::Snapshot { read, saved } => Some(Operand::Snapshot(*read, saved.clone())),
            Self::Cursor { cursor, reused, .. } if !repeated || cursor.lending => Some(if *reused || repeated {
                Operand::CursorPlace(cursor.clone())
            } else {
                Operand::Cursor(cursor.clone())
            }),
            _ => None,
        }
    }
}

#[derive(Clone)]
struct Cursor {
    lending: bool,
    // Rust yields &str until a consumer asks for an owned String.
    borrowed_text: bool,
    loans: Vec<String>,
    // Present only on a fresh iterator over an unmodified borrowed slice.
    whole_slice: Option<String>,
    code: String,
    item: Ty,
    create_fallible: bool,
    item_fallible: bool,
}

struct Emitter<'p, 'a> {
    project: &'p Project<'a>,
    module_types: Option<&'p super::directory::Types>,
    private_contract: bool,
    prefix: Option<crate::check::PrefixRewrite>,
    checked: &'p Checked,
    script_runtime: bool,
    module: usize,
    reads: HashMap<String, usize>,
    writes: HashMap<String, usize>,
    mutable: HashSet<Position>,
    static_mutable: HashSet<Position>,
    definitions: &'p Definitions,
    diagnostics: &'p RuntimeDiagnostics<'p>,
    iteration_locals: RefCell<HashSet<String>>,
    iteration_read: RefCell<Option<(Position, String)>>,
    caller: std::cell::Cell<Option<Position>>,
    loop_tail: std::cell::Cell<Option<Position>>,
    parameters: RefCell<HashSet<String>>,
    propagated: RefCell<Vec<Ty>>,
    error_type: RefCell<Option<Ty>>,
    wrap_success: std::cell::Cell<bool>,
    returns_str: std::cell::Cell<bool>,
    returns: std::cell::Cell<usize>,
    nested_result: std::cell::Cell<bool>,
}

struct Value {
    code: String,
    ty: Ty,
    // A named operand may still be needed by a later statement or loop iteration.
    local: bool,
    fallible: bool,
}

impl Value {
    fn with_setup(mut self, setup: &str) -> Self {
        if !setup.is_empty() {
            self.code = format!("{{\n{}}}", indent(&format!("{setup}{}", self.code)));
        }
        self
    }

    fn new(code: impl Into<String>, ty: Ty) -> Self {
        Self {
            code: code.into(),
            ty,
            local: false,
            fallible: false,
        }
    }

    fn receiver(&self) -> String {
        if self.code.starts_with(['-', '*']) {
            format!("({})", self.code)
        } else {
            self.code.clone()
        }
    }
}

enum Operand<'p, 'a> {
    ObjectSelf(Ty, crate::modules::TraitId),
    Callback {
        name: String,
        captures: Vec<String>,
    },
    SliceLoan {
        value: Value,
        owner: String,
        writable: bool,
    },
    Value(Value),
    Alias(Place, Ty),
    Text(&'p str),
    Cursor(Cursor),
    // A named cursor with later reads can be advanced in place by mutating methods.
    CursorPlace(Cursor),
    PendingCursor(Cursor),
    Closure(&'p Closure<'a>),
    Function(usize, usize),
    Parallel {
        input: Value,
        item: Ty,
        adapters: Vec<String>,
        fallible: bool,
    },
    Range(Value, Value),
    Element {
        base: Value,
        at: Value,
        location: String,
    },
    Slice {
        base: Value,
        range: String,
        location: String,
    },
    Snapshot(Position, String),
    BorrowedSlice(Value),
    // Opaque elements have neither Copy nor Clone. Only the borrowed
    // comparison consumes these places, never Operand::value.
    OrderElement(Value),
    Object(Value),
    BorrowedStr {
        value: Value,
        // A stored Rust reference needs an owner that outlives this expression.
        stable: bool,
    },
    Entry {
        owner: String,
        key: Value,
        ty: Ty,
        fallible: bool,
    },
    Reference {
        owner: String,
        address: String,
        ty: Ty,
        fallible: bool,
    },
    Filled {
        count: Value,
        location: String,
    },
}

impl Operand<'_, '_> {
    fn place_or_value(self) -> Option<Value> {
        match self {
            Self::Alias(place, ty) => Some(place.read(ty)),
            other => other.value(),
        }
    }

    // The checker proved a static source. Converting an owned local with
    // String::as_str would instead produce a borrow of the current stack frame.
    fn static_str(self) -> Option<Value> {
        match self {
            Self::Text(text) => Some(Value::new(format!("{text:?}"), Ty::String)),
            Self::BorrowedStr { value, stable: true } => Some(value),
            _ => None,
        }
    }

    fn str_argument(self) -> Option<(Value, bool)> {
        if let Self::Text(text) = self {
            return Some((Value::new(format!("{text:?}"), Ty::String), true));
        }
        if let Self::BorrowedStr { value, stable } = self {
            return Some((value, stable));
        }
        let value = self.place_or_value()?;
        if matches!(&value.ty, Ty::Struct(s) if s.is_borrow() && s.0.arguments[0] == Ty::String) {
            return Some((value, true));
        }
        if value.ty != Ty::String {
            return None;
        }
        let stable = value.local;
        Some((
            Value {
                code: format!("{}.as_str()", value.receiver()),
                ..value
            },
            stable,
        ))
    }

    // Length does not need ownership, even for an inline range expression.
    fn length_input(self) -> Option<Value> {
        match self {
            Self::BorrowedStr { value, .. } | Self::BorrowedSlice(value) => Some(value),
            Self::Text(s) => Some(Value::new(format!("{s:?}"), Ty::String)),
            Self::Slice {
                base,
                range,
                location,
            } => Some(Value {
                code: format!(
                    "airr_host_std::vector_storage::slice(&{}, {range}, {location})?",
                    base.code
                ),
                ty: base.ty,
                local: false,
                fallible: true,
            }),
            other => other.place_or_value(),
        }
    }

    fn value(self) -> Option<Value> {
        match self {
            Self::ObjectSelf(ty, _) => Some(Value { code: "(*self)".into(), ty, local: true, fallible: false }),
            Self::Value(v) => Some(v),
            Self::Alias(place, ty) if rust_copy(&ty) => Some(place.read(ty)),
            Self::Alias(place, Ty::String) => {
                Some(Value::new(format!("({}).clone()", place.code()), Ty::String))
            }
            Self::Text(text) => Some(Value::new(format!("{text:?}.to_owned()"), Ty::String)),
            Self::BorrowedStr { value, .. } => Some(Value {
                code: format!("{}.to_owned()", value.receiver()),
                local: false,
                ..value
            }),
            Self::BorrowedSlice(v) => Some(Value::new(format!("{}.to_vec()", v.code), v.ty)),
            Self::Slice {
                base,
                range,
                location,
            } => Some(Value {
                code: format!(
                    "airr_host_std::vector_storage::slice(&{}, {range}, {location})?.to_vec()",
                    base.code
                ),
                ty: base.ty,
                fallible: true,
                local: false,
            }),
            Self::Element { base, at, location } => Some(Value {
                code: format!(
                    "airr_host_std::vector_storage::at(&{}, {}, {location})?",
                    base.code, at.code
                ),
                ty: base.ty.vector_element()?,
                fallible: true,
                local: false,
            }),
            Self::Reference {
                address,
                ty,
                fallible,
                ..
            } if rust_copy(&ty) => Some(Value {
                code: format!("(*{address})"),
                ty,
                fallible,
                local: false,
            }),
            Self::Filled { count, location } => Some(vector("filled(0_i64, ", count, &location)),
            _ => None,
        }
    }
}

fn vector(call: &str, count: Value, loc: &str) -> Value {
    let code = format!(
        "airr_host_std::vector_storage::{call}{}).map_err(|e| format!(\"{{}}{{e}}\", {loc}))?",
        count.code
    );
    Value {
        code,
        ty: Ty::Vector(Element::I64),
        local: false,
        fallible: true,
    }
}

fn exits(body: &[Statement<'_>]) -> bool {
    body.iter()
        .any(|s| match s.expression.last().map(|(e, _)| e) {
            Some(Expr::Return | Expr::Raise | Expr::Panic | Expr::Break | Expr::Next) => true,
            Some(Expr::If { yes, no: Some(no) }) => exits(yes) && exits(no),
            Some(Expr::Match(arms)) => arms.iter().all(|arm| exits(&arm.body)),
            _ => false,
        })
}

fn rust_copy(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::I64 | Ty::Usize | Ty::RustNumber(_) | Ty::U8 | Ty::F64 | Ty::Bool | Ty::Char | Ty::Null
    ) || matches!(ty, Ty::Struct(s) if s.is_borrow() || s.marker_kind().is_some())
        || ty.tuple_fields().is_some_and(|fields| fields.iter().all(rust_copy))
        || option_item(ty).is_some_and(rust_copy)
        || result_items(ty).is_some_and(|(ok, err)| rust_copy(ok) && rust_copy(err))
}

fn shared_view(ty: &Ty) -> bool {
    rust_copy(ty) && ty.carries_borrow()
}

fn native_vector(ty: &Ty) -> bool {
    scalar_vector(ty) || matches!(ty, Ty::Vector(Element::String))
        || matches!(ty, Ty::Vector(Element::Struct(s)) if s.is_tuple() && s.0.fields.iter().all(|f| f.ty == Ty::String || rust_copy(&f.ty)))
        || ty.vector_element().is_some_and(|item| result_items(&item).is_some() || option_item(&item).is_some())
}

fn variant_name(name: &str) -> Option<&str> {
    match name {
        "Ok" | "Err" | "Some" | "None" => Some(name),
        _ => ident(name),
    }
}

pub(super) fn indent(code: &str) -> String {
    code.lines()
        .map(|line| {
            if line.is_empty() {
                "\n".to_owned()
            } else {
                format!("    {line}\n")
            }
        })
        .collect()
}

fn checked_callback(parameters: &str, body: &str, unpack: &str) -> String {
    format!(
        "|{parameters}| -> Result<_, {RUNTIME_ERROR}> {{\n{}}}",
        indent(&format!("{unpack}Ok({body})"))
    )
}

fn qualified(name: &str, scope: &Scope) -> String {
    if scope.contains_key(name) {
        format!("self::{name}")
    } else {
        name.into()
    }
}

fn inventory(
    stmts: &[Statement<'_>],
    reads: &mut HashMap<String, usize>,
    writes: &mut HashMap<String, usize>,
) -> HashSet<Position> {
    binding_usage(stmts, reads, writes, None).0
}

fn binding_usage(
    stmts: &[Statement<'_>],
    reads: &mut HashMap<String, usize>,
    writes: &mut HashMap<String, usize>,
    static_update: Option<&dyn Fn(Position) -> bool>,
) -> (HashSet<Position>, HashSet<Position>) {
    let mut usage = Usage {
        reads,
        writes,
        mutable: HashSet::new(),
        static_update,
        static_writes: HashMap::new(),
        static_mutable: HashSet::new(),
    };
    usage.block(stmts);
    (usage.mutable, usage.static_mutable)
}

struct Usage<'a> {
    reads: &'a mut HashMap<String, usize>,
    writes: &'a mut HashMap<String, usize>,
    mutable: HashSet<Position>,
    static_update: Option<&'a dyn Fn(Position) -> bool>,
    static_writes: HashMap<String, usize>,
    static_mutable: HashSet<Position>,
}

fn place_root<'s>(node: &'s Expr<'_>) -> Option<&'s str> {
    match node {
        Expr::Name(name) => Some(name),
        Expr::DottedName { name, .. } => name.split_once("::").map(|(root, _)| root),
        _ => None,
    }
}

fn writes_receiver(method: &str) -> bool {
    matches!(
        method,
        "entry" | "insert" | "remove" | "as_mut" | "get_mut" | "first_mut" | "last_mut" | "windows_mut"
            | "push" | "pop" | "clear" | "sort" | "swap" | "random" | "uniform" | "randrange" | "randint"
            | "push_front" | "push_back" | "pop_front" | "pop_back"
            | "choice" | "sample" | "shuffle" | "extend_from_slice"
    )
}

impl Usage<'_> {
    fn block(&mut self, stmts: &[Statement<'_>]) {
        let mut declarations = Vec::new();
        for s in stmts {
            self.expression(&s.destination);
            self.expression(&s.expression);
            if let Some((name, pos)) = s.binding {
                let count = self.writes.entry(name.into()).or_default();
                *count += 1;
                // Earlier blocks can reuse this name. Only subsequent writes in
                // this scope count, since shadowing a visible local is forbidden.
                if s.reference || s.binding_kind == BindingKind::Declare {
                    let prior = self.static_writes.get(name).copied().unwrap_or(0);
                    declarations.push((s, name, pos, *count, prior));
                } else if s.binding_kind == BindingKind::Update
                    && self.static_update.is_some_and(|check| check(pos))
                {
                    *self.static_writes.entry(name.into()).or_default() += 1;
                }
            }
        }
        // A write to the last alias can make its entire chain mutable.
        for (s, name, pos, initial, prior) in declarations.into_iter().rev() {
            if self.writes[name] > initial {
                self.mutable.insert(pos);
                // A mutable &str binding is sufficient only if every update
                // assigns another static string, including in nested blocks.
                if self.static_writes.get(name)
                    .is_some_and(|&n| n - prior == self.writes[name] - initial)
                {
                    self.static_mutable.insert(pos);
                }
                if s.reference
                    && let Some((node, _)) = s.expression.first()
                    && let Some(base) = place_root(node)
                {
                    *self.writes.entry(base.into()).or_default() += 1;
                }
            }
        }
    }

    fn expression(&mut self, nodes: &[(Expr<'_>, Position)]) {
        for (i, (node, _)) in nodes.iter().enumerate() {
            match node {
                Expr::Call { arguments, .. } | Expr::Method { arguments, .. } | Expr::Invoke(arguments) => {
                    let mut end = i;
                    // A $method receiver is stored as the first ArgumentValue,
                    // outside the explicit argument list.
                    let receiver = match node {
                        Expr::Method { name, .. } if writes_receiver(name) => Some(true),
                        _ => None,
                    };
                    for write in arguments.iter().rev().map(|arg| arg.access == Access::Mut).chain(receiver) {
                        let Some((Expr::ArgumentValue(len), _)) = end.checked_sub(1).and_then(|n| nodes.get(n)) else { break };
                        let Some(start) = end.checked_sub(1 + len) else { break };
                        if write && let Some(name) = place_root(&nodes[start].0) {
                            *self.writes.entry(name.into()).or_default() += 1;
                        }
                        end = start;
                    }
                }
                Expr::Move(n) => *self.reads.entry((*n).to_owned()).or_default() += 1,
                Expr::Name(n) => *self.reads.entry(n.clone()).or_default() += 1,
                Expr::DottedName { projection, .. } => self.expression(projection),
                Expr::Callee {
                    name,
                    dotted: false,
                } => *self.reads.entry(name.to_string()).or_default() += 1,
                Expr::Callee { name, dotted: true } => {
                    if let Some((receiver, method)) = name.split_once("::") {
                        *self.reads.entry(receiver.to_owned()).or_default() += 1;
                        if writes_receiver(method.rsplit("::").next().unwrap()) {
                            *self.writes.entry(receiver.to_owned()).or_default() += 1;
                        }
                    }
                }
                Expr::Logical { rhs, .. } => self.expression(&rhs.expression),
                Expr::If { yes, no } => {
                    self.block(yes);
                    self.block(no.as_deref().unwrap_or(&[]));
                }
                Expr::Match(arms) | Expr::Try { arms, .. } => {
                    if let Expr::Try { body, .. } = node {
                        self.block(body);
                    }
                    for arm in arms {
                        self.block(&arm.body);
                    }
                }
                Expr::RustBlock { inputs, body, .. } => {
                    for (n, write) in crate::parser::rust_operands(inputs.as_deref(), body) {
                        *self.reads.entry(n.into()).or_default() += 1;
                        if write {
                            *self.writes.entry(n.into()).or_default() += 1;
                        }
                    }
                }
                Expr::While { condition, body } => {
                    self.expression(condition);
                    self.block(body);
                }
                Expr::For { body, .. } => self.block(body),
                Expr::Closure(f) => {
                    for p in f.parameters.iter().rev().take(f.writable_captures) {
                        *self.writes.entry(p.name.into()).or_default() += 1;
                    }
                    self.block(&f.body);
                }
                Expr::Expand { input, .. } => {
                    for argument in &input.expressions {
                        self.expression(argument);
                    }
                }
                _ => {}
            }
        }
    }
}

pub(super) struct Source {
    pub(super) mixed: bool,
    name: String,
    rust: String,
    standalone: bool,
    // These impls apply to the module-wide exported types across all entry points.
    shared_impls: Vec<(String, String)>,
    fallible: bool,
}

impl Source {
    pub(super) fn direct_body(&self) -> Option<&str> {
        (self.standalone && !self.fallible).then_some(&self.rust)
    }

    pub(super) fn program(self, script: bool) -> (String, String, bool) {
        if script && self.name == "script" && self.standalone
            && let Some(body) = self.rust.strip_prefix("pub(super) ")
        {
            return (body.to_owned(), self.name, self.fallible);
        }
        let body = indent(&self.rust);
        (
            format!("mod airr {{\n{body}}}\n"),
            format!("airr::{}", self.name),
            self.fallible,
        )
    }

    pub(super) fn module_export(
        mut self,
        index: usize,
        declaration: &str,
        count: usize,
        is_async: bool,
        emitted: &mut std::collections::BTreeSet<String>,
    ) -> String {
        if let Some(body) = self.direct_body() {
            return format!("pub {}", body.strip_prefix("pub(super) ").unwrap());
        }
        for (key, code) in self.shared_impls {
            if emitted.insert(key) {
                self.rust.push_str(&code);
            }
        }
        let args = (0..count)
            .map(|i| format!("arg{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut call = format!("__airr_entry_{index}::{}({args})", self.name);
        if is_async {
            call.push_str(".await");
        }
        if self.fallible {
            call.push_str(".unwrap_or_else(|message| panic!(\"{}\", message))");
        }
        format!(
            "mod __airr_entry_{index} {{\nuse super::*;\n{}\n}}\n{declaration} {{ {call} }}\n",
            self.rust
        )
    }
}

pub(super) fn source(
    project: &Project<'_>,
    checked: &Checked,
    entry: Option<&str>,
    inputs: &[Ty],
    auto: bool,
    exports: BTreeMap<String, String>,
) -> Result<Option<Source>, Diagnostic> {
    let mut definitions = Definitions { exports, ..Default::default() };
    definitions.fallback.auto = auto;
    let source = try_source(project, checked, entry, inputs, &mut definitions);
    if source.is_none() && !auto {
        return Err(definitions.fallback.diagnostic(project));
    }
    Ok(source)
}

fn try_source(
    project: &Project<'_>,
    checked: &Checked,
    entry: Option<&str>,
    inputs: &[Ty],
    definitions: &mut Definitions,
) -> Option<Source> {
    // Borrowed no_alloc calls require rechecking moves and swaps after
    // backend rewrites across the entire caller.
    if let Some(step) = checked.frames().flat_map(|f| &f.steps).find(|s| s.allocation_bound) {
        return definitions.fallback.reject(project, step, "an allocation-bound call");
    }
    if let Some(step) = checked.key_impl_site(project) {
        return definitions.fallback.reject(project, step, "custom equality or hashing");
    }
    // Entry checks live in the checked program, outside the user's main body.
    if let Some(step) = checked.steps.iter().find(|step| {
        matches!(
            step.instruction,
            Instruction::Apply(Operator::CheckResult { .. } | Operator::Tensor(_), _)
        )
    }) {
        let reason = match step.instruction {
            Instruction::Apply(Operator::Tensor(_), _) => "a tensor operation",
            _ => "an entry result check",
        };
        return definitions.fallback.reject(project, step, reason);
    }
    if entry.is_none()
        && let Some(program) = parallel::source(project, checked)
    {
        return Some(program);
    }
    let files = DiagnosticFiles::default();
    let mut source = if entry.is_none()
        && (checked.is_async || super::host::script_awaits(checked) || checked.steps.iter().any(|step| {
            matches!(&step.ty, Ty::Struct(s) if s.0.module == project.modules[0].identity
                && s.0.fields.iter().any(|f| shared_view(&f.ty)))
            || matches!(
                &step.instruction,
                Instruction::Apply(Operator::BoxErase(_), _)
            )
        }))
    {
        let types = super::directory::Types::script(&project.modules[0].file).ok()?;
        let mut source = source_with_types(project, checked, entry, inputs, Some(&types), &files, None, definitions)?;
        source.rust.insert_str(0, &types.declarations);
        for (_, code) in source.shared_impls.drain(..) {
            source.rust.push_str(&code);
        }
        source
    } else if entry.is_none()
        && project.modules[0].file.script.statements.is_empty()
        && project.modules[0]
            .file
            .functions
            .iter()
            .any(|f| f.name == "main")
    {
        // A named main owns its helper declarations, including monomorphized locals.
        source_with_types(project, checked, entry, inputs, Some(&Default::default()), &files, None, definitions)?
    } else {
        source_with_types(project, checked, entry, inputs, None, &files, None, definitions)?
    };
    files.emit(&mut source.rust);
    Some(source)
}

pub(super) fn module_function(
    project: &Project<'_>,
    checked: &Checked,
    entry: &str,
    inputs: &[Ty],
    types: &super::directory::Types,
    files: &DiagnosticFiles,
    shared: &mut BTreeMap<String, String>,
) -> Option<Source> {
    let mut definitions = Definitions::default();
    definitions.fallback.auto = true;
    source_with_types(project, checked, Some(entry), inputs, Some(types), files, Some(shared), &mut definitions)
}

fn source_with_types(
    project: &Project<'_>,
    checked: &Checked,
    entry: Option<&str>,
    inputs: &[Ty],
    types: Option<&super::directory::Types>,
    files: &DiagnosticFiles,
    shared: Option<&mut BTreeMap<String, String>>,
    definitions: &mut Definitions,
) -> Option<Source> {
    let needs_host = |step: &Step| {
        types.is_none() && matches!(step.ty, Ty::Future(_))
            || matches!(&step.ty, Ty::Struct(t) if t.rust_path().is_some())
            || matches!(&step.instruction, Instruction::RustCall(f, _) if f.signature.as_ref().is_ok_and(|s| s.has_writebacks() && s.callable.is_none()))
    };
    for frame in checked.frames() {
        if let Some(step) = frame.steps.iter().find(|s| needs_host(s)) {
            return definitions.fallback.reject(project, step, "a host-only operation");
        }
        if types.is_none() && frame.is_async {
            return None;
        }
    }
    let (module, name, function, body) = if let Some(name) = entry {
        let (Item::Function(m, i), _) = project.direct(0, name)? else {
            return None;
        };
        let f = &project.modules[m].file.functions[i];
        (m, ident(name)?, Some(f), &f.body[..])
    } else {
        let file = &project.modules[0].file;
        if let Some(main) = file.functions.iter().find(|f| f.name == "main")
            && file.script.statements.is_empty()
        {
            (0, "main", Some(main), main.body.as_slice())
        } else {
            (0, "script", None, file.script.statements.as_slice())
        }
    };
    let (entry_code, fallible, diagnostics) = loop {
        let before = definitions.fallback.count();
        let diagnostics = RuntimeDiagnostics {
            files,
            messages: RefCell::default(),
            locate: None,
        };
        definitions.items.borrow_mut().insert(name.to_string(), None);
        let mut emit = Emitter::new(project, checked, module, definitions, &diagnostics, body);
        emit.module_types = types;
        #[cfg(feature = "compiler")]
        if module == 0
            && let Some(f) = function
        {
            emit.prefix = project.contracts.borrow().prefix_plan(f.pos);
        }
        emit.script_runtime = function.is_none() && super::host::script_awaits(checked);
        let output = if entry.is_some() {
            &checked.steps[*checked.outputs.first()?].ty
        } else {
            &Ty::Null
        };
        if entry.is_some()
            && let Some(f) = function
            && (f.infer_raises || f.raises.is_some())
        {
            let declared = project.resolve_type(module, f.returns.as_ref()?, f.pos, None).ok()?;
            emit.wrap_success.set(result_items(output).is_some_and(|(ok, _)| ok == &declared));
        }
        let (code, entry_fails) = emit.function(name, function, inputs, body, output, entry.is_some())?;
        // A failed attempt can have registered nested functions, layouts
        // and diagnostics. Rebuild once with the checked bodies in place.
        if definitions.fallback.count() != before {
            *definitions = Definitions {
                fallback: std::mem::take(&mut definitions.fallback),
                exports: std::mem::take(&mut definitions.exports),
                ..Default::default()
            };
            continue;
        }
        // A program drops the main tail, but an explicit non-unit return
        // still needs the checked control-flow exit.
        if entry.is_none()
            && name == "main"
            && emit.returns.get() > 0
            && checked.steps[*checked.outputs.first()?].ty != Ty::Null
        {
            return None;
        }
        // A recursive cycle needs a diagnostic channel only if a body on it
        // can produce a diagnostic. Replay with the newly discovered callees.
        let mut changed = false;
        for callee in definitions.recursive_calls.get_mut().drain() {
            let fails = if callee == name {
                entry_fails
            } else {
                definitions.items.get_mut().get(&callee)?.as_ref()?.1
            };
            if fails {
                changed |= definitions.fallible.insert(callee);
            }
        }
        if !changed {
            break (code, entry_fails, diagnostics);
        }
        definitions.items.get_mut().clear();
    };
    if let Some(shared) = shared
        && !fallible
        && diagnostics.messages.borrow().is_empty()
    {
        definitions.share_functions(project, shared);
    }
    let mut rust = String::new();
    let mut shared_impls = Vec::new();
    for (key, definition) in std::mem::take(definitions.items.get_mut()) {
        let Some((helper, _)) = definition else { continue };
        if key.starts_with("#shared impl ") {
            shared_impls.push((key, helper));
        } else {
            rust.push_str(&helper);
        }
    }
    let diagnostics = diagnostics.messages.into_inner();
    let standalone = rust.is_empty() && diagnostics.is_empty() && shared_impls.is_empty();
    if entry.is_none()
        && let Some(f) = project.modules[module]
            .file
            .functions
            .iter()
            .find(|f| f.name == name)
    {
        writeln!(
            rust,
            "{}",
            project.source_comment(module, f.pos)
        )
        .ok()?;
    }
    rust.push_str(&entry_code);
    if !diagnostics.is_empty() {
        rust.push_str("\nmod errors {\n");
        for (name, msg) in diagnostics {
            writeln!(rust, "    pub(super) const {name}: &str = {msg:?};").ok()?;
        }
        rust.push_str("}\n");
    }
    Some(Source {
        mixed: definitions.fallback.count() != 0,
        name: name.into(),
        rust,
        standalone,
        shared_impls,
        fallible,
    })
}

impl<'p, 'a> Emitter<'p, 'a> {
    fn rust_type(&self, ty: &Ty) -> Option<String> {
        if let Ty::Struct(s) = ty {
            if let Some(marker) = s.marker_kind() {
                let item = self.rust_type(s.0.arguments.first()?)?;
                if let Some(name) = self.module_types.and_then(|types| types.marker_alias(marker)) {
                    return Some(format!("{name}<{item}>"));
                }
                return Some(marker.rust(&item));
            }
            if let Some(
                kind @ (crate::value::NativeGeneric::Mutex
                | crate::value::NativeGeneric::Arc
                | crate::value::NativeGeneric::MutexGuard),
            ) = s.native_generic()
            {
                let item = self.rust_type(s.0.arguments.first()?)?;
                let lifetime = if s.is_mutex_guard() { "'_, " } else { "" };
                return Some(format!("::{}<{lifetime}{item}>", kind.path()));
            }
            if self.project.std_item(&["sync", "PoisonError"], Position::START).ok().is_some_and(|item|
                matches!(item, Item::Struct(m, i) if s.0.module == self.project.modules[m].identity && s.0.name == self.project.modules[m].file.structs[i].name)) {
                return Some(format!("::std::sync::PoisonError<{}>", self.rust_type(s.0.arguments.first()?)?));
            }
        }
        if let Some(item) = option_item(ty) {
            return Some(format!("Option<{}>", self.rust_type(item)?));
        }
        if let Some((ok, err)) = result_items(ty) {
            return Some(format!(
                "Result<{}, {}>",
                self.rust_type(ok)?,
                self.rust_type(err)?
            ));
        }
        if let Some(types) = self.module_types {
            if let Some(name) = ty.parameter_name() {
                return Some(ident(name)?.into());
            }
            if let Ty::Struct(s) = ty && let Some(item) = s.arena_element() {
                return Some(format!("::{}::Arena<{}>", s.0.name, self.rust_type(item)?));
            }
            let layout = match ty {
                Ty::Struct(s) => Some((&s.0.module, &s.0.name)),
                Ty::Enum(e) => Some((&e.0.module, &e.0.name)),
                _ => None,
            };
            if let Some((module, name)) = layout
                && *module == self.project.modules[0].identity
                && let Some(rust) = types.name(name)
            {
                if let Ty::Struct(s) = ty && !s.0.arguments.is_empty() {
                    let args = s.0.arguments.iter().map(|t| self.rust_type(t)).collect::<Option<Vec<_>>>()?;
                    return types.generic_record(name, &args);
                }
                return Some(rust);
            }
            if let Ty::Vector(e) = ty {
                return Some(format!("Vec<{}>", self.rust_type(&e.ty())?));
            }
        }
        match ty {
            Ty::Nat => Some("airr_host_std::Nat".into()),
            Ty::Enum(e) if self.project.is_std_list(e) => {
                Some(format!("airr_host_std::List<{}>", self.rust_type(e.0.arguments.first()?)?))
            }
            Ty::RustObject(kind) if kind.is_python_adapter() => Some(kind.path().into()),
            Ty::ByteView => Some("airr_host_std::vector_storage::ByteView".into()),
            Ty::I64 | Ty::Usize | Ty::RustNumber(_) | Ty::U8 | Ty::Bool | Ty::F64 | Ty::Char | Ty::Null => super::host::rust_type(ty),
            Ty::Struct(s) if self.project.std_item(&["thread", "Thread"], Position::START).ok().is_some_and(|item|
                matches!(item, Item::Struct(m, i) if s.0.module == self.project.modules[m].identity && s.0.name == self.project.modules[m].file.structs[i].name)) =>
                Some("std::thread::Thread".into()),
            Ty::Struct(s) if s.is_tuple() => {
                let fields = s.0.fields.iter().map(|f| self.rust_type(&f.ty)).collect::<Option<Vec<_>>>()?;
                let comma = if fields.len() == 1 { "," } else { "" };
                Some(format!("({}{comma})", fields.join(", ")))
            }
            Ty::Stream(crate::value::Stream::Stdout | crate::value::Stream::Stderr) => Some("()".into()),
            Ty::Struct(s) if self.project.std_item(&["num", "ParseIntError"], Position::START).ok().is_some_and(|item|
                matches!(item, Item::Struct(m, i) if s.0.module == self.project.modules[m].identity && s.0.name == self.project.modules[m].file.structs[i].name)
            ) => Some("std::num::ParseIntError".into()),
            Ty::Struct(s) if s.0.module == self.project.modules[self.module].identity
                && (crate::check::owns_constant_data(ty) || self.project.proof_record(ty).is_some()
                    || self.project.refinement(ty).is_some() || self.module_copy(ty)) =>
            {
                // A script can wrap a boxed enum in a record. Retain the
                // field names and concrete payload types without deriving Copy.
                let name = ident(&s.0.name)?;
                let Item::Struct(m, i) = self.project.nominal_item(ty)? else { return None };
                let decl = &self.project.modules[m].file.structs[i];
                if self.definitions.layouts.borrow_mut().entry(name.into()).or_insert_with(|| ty.clone()) != ty {
                    return None;
                }
                let key = format!("#record {name}");
                if !self.definitions.items.borrow().contains_key(&key) {
                    let fields = s.0.fields.iter().map(|field| {
                        let ty = self.rust_type(&field.ty)?;
                        Some(if decl.positional { ty } else { format!("r#{}: {ty}", field.name) })
                    }).collect::<Option<Vec<_>>>()?.join(", ");
                    let body = if decl.positional { format!("({fields});") } else { format!("{{ {fields} }}") };
                    let location = self.project.source_comment(m, decl.pos);
                    let attrs = if matches!(decl.refinement, Some(crate::parser::Refinement::Scalar(_))) {
                        "#[repr(transparent)]\n#[derive(Clone, Copy)]\n"
                    } else if decl.refinement.is_some() {
                        "#[repr(transparent)]\n"
                    } else if self.module_copy(ty) {
                        "#[derive(Clone, Copy)]\npub(super) "
                    } else { "" };
                    let structural = decl.structural.rust();
                    let code = format!("{location}\n{structural}{attrs}struct {name} {body}\n");
                    self.definitions.items.borrow_mut().insert(key, Some((code, false)));
                }
                Some(name.into())
            }
            Ty::Struct(s) if self.module_types.is_some() && s.0.module == self.project.modules[self.module].identity && (!self.project.record_dependency_sites || self.module == 0) => {
                let name=ident(&s.0.name)?;
                let (Item::Struct(_,i),_)=self.project.direct(self.module,name)? else{return None;};
                let decl=&self.project.modules[self.module].file.structs[i];
                if !decl.positional || !s.0.fields.iter().all(|f|rust_copy(&f.ty)){return None;}
                if self.definitions.layouts.borrow_mut().insert(name.into(),ty.clone()).is_some_and(|other| other!=*ty){return None;}
                let fields=s.0.fields.iter().map(|f|self.rust_type(&f.ty)).collect::<Option<Vec<_>>>()?;
                self.definitions.items.borrow_mut().insert(format!("#record {name}"),Some((format!("{}\n{}#[derive(Clone, Copy)]\nstruct {name}({});\n",self.project.source_comment(self.module,decl.pos),decl.structural.rust(),fields.join(", ")),false)));
                Some(name.into())
            }
            Ty::Enum(e) if e.0.module == self.project.modules[self.module].identity => {
                let name = ident(&e.0.name)?;
                let view = self.copy_view_enum(ty);
                if self.definitions.layouts.borrow_mut().entry(name.into()).or_insert_with(|| ty.clone()) != ty {
                    return None;
                }
                let key = format!("#enum {name}");
                if !self.definitions.items.borrow().contains_key(&key) {
                    // A field like Box<Nat> resolves back to the same enum.
                    // Reserve its Rust name before expanding the field types.
                    self.definitions.items.borrow_mut().insert(key.clone(), None);
                    let Some(decl) = self.enum_declaration(name, e, view) else {
                        self.definitions.items.borrow_mut().remove(&key);
                        return None;
                    };
                    self.definitions.items.borrow_mut().insert(key, Some((decl, false)));
                }
                Some(if view { format!("{name}<'_>") } else { name.into() })
            }
            Ty::Enum(e) if e.0.name == "Infallible" && e.0.variants.is_empty() => Some("std::convert::Infallible".into()),
            Ty::Struct(_) if self.project.is_overflow_error(ty) => {
                self.definitions.items.borrow_mut().insert("@OverflowError".into(), Some(("#[derive(Clone, Copy, PartialEq, Eq, Debug)]\npub(super) struct OverflowError(pub(super) &'static str);\n".into(),false)));
                Some("OverflowError".into())
            }
            Ty::String => Some("String".into()),
            Ty::Struct(s) if let Some(interface) = s.object_trait() => {
                Some(format!("Box<dyn {} + '_>", ident(&interface.0.name)?))
            }
            Ty::Struct(s) if s.is_box() => {
                let item = self.project.expand_box_key(&s.0.arguments[0], Position::START).ok()?;
                Some(format!("Box<{}>", self.rust_type(&item)?))
            }
            Ty::Hash(map) => {
                let key = self.rust_type(map.key())?;
                Some(match map.value() {
                    Some(v) => format!("std::collections::HashMap<{key}, {}>", self.rust_type(v)?),
                    None => format!("std::collections::HashSet<{key}>"),
                })
            }
            Ty::Struct(s) if s.is_borrow() && s.0.arguments[0] == Ty::String => Some("&str".into()),
            Ty::Struct(s) if s.is_borrow() => Some(format!("&{}", self.rust_type(&s.0.arguments[0])?)),
            Ty::Vector(e) if native_vector(ty) => Some(format!("Vec<{}>", self.rust_type(&e.ty())?)),
            Ty::Struct(s) if self.project.record_dependency_sites && compat_queues::matches(s) => self.compat_queues_type(s),
            Ty::Struct(s) if self.project.record_dependency_sites => self.imported_record(s),
            _ => None,
        }
    }

    // Literals and shared string parameters outlive even a stored character cursor.
    fn shared_text(&self, operand: &Operand<'_, '_>, scope: &Scope) -> Option<String> {
        match operand {
            Operand::Text(text) => Some(format!("{text:?}")),
            Operand::BorrowedStr { value, .. }
                if matches!(scope.get(&value.code), Some(Binding::StaticText))
                    || self.parameters.borrow().contains(&value.code)
                        && matches!(scope.get(&value.code), Some(Binding::BorrowedStr)) =>
            {
                Some(value.code.clone())
            }
            _ => None,
        }
    }

    fn string_range(
        &self,
        source: Operand<'p, 'a>,
        start: Operand<'p, 'a>,
        end: Operand<'p, 'a>,
        step: &Step,
    ) -> Option<Operand<'p, 'a>> {
        let (text, stable) = source.str_argument()?;
        if !stable { return None; }
        let start = start.value()?;
        let end = end.value()?;
        Some(Operand::Value(Value {
            code: format!("{}.get({}..{})", text.receiver(), start.code, end.code),
            ty: step.ty.clone(),
            local: false,
            fallible: text.fallible || start.fallible || end.fallible,
        }))
    }

    fn string_view(&self, operand: Operand<'p, 'a>, step: &Step) -> Option<Operand<'p, 'a>> {
        // Both literals and stable named owners can supply a stored reference.
        let (value, stable) = operand.str_argument()?;
        stable.then(|| {
            Operand::Value(Value {
                ty: step.ty.clone(),
                local: false,
                ..value
            })
        })
    }

    // Private records are emitted inside the entry module. As for public
    // records, copying requires an explicit, checked Copy declaration.
    fn module_copy(&self, ty: &Ty) -> bool {
        if self.derived_record(ty).is_some_and(|s| s.derive_copy) { return true; }
        let Ty::Struct(s) = ty else { return false };
        if self.module_types.is_none() || self.module != 0
            || s.0.module != self.project.modules[0].identity || !s.0.arguments.is_empty() {
            return false;
        }
        matches!(self.project.direct(0, &s.0.name), Some((Item::Struct(0, i), _))
            if !self.project.modules[0].file.structs[i].public
                && self.project.modules[0].file.structs[i].derive_copy)
    }

    fn derived_record(&self, ty: &Ty) -> Option<&crate::parser::Struct<'a>> {
        let Ty::Struct(s) = ty else { return None };
        let module = &self.project.modules[0];
        if s.0.module != module.identity || !self.module_types?.declares(&s.0.name) {
            return None;
        }
        let (Item::Struct(0, index), _) = self.project.direct(0, &s.0.name)? else {
            return None;
        };
        Some(&module.file.structs[index])
    }

    fn enum_declaration(
        &self,
        name: &str,
        e: &crate::value::EnumType,
        view: bool,
    ) -> Option<String> {
        let (Item::Enum(m, i), _) = self.project.direct(self.module, name)? else { return None };
        let location = self.project.source_comment(m, self.project.modules[m].file.enums[i].pos);
        let structural = self.project.modules[m].file.enums[i].structural.rust();
        let mut decl = if view {
            format!("{location}\n{structural}#[derive(Clone, Copy)]\npub(super) enum {name}<'src> {{\n")
        } else {
            format!("{location}\n{structural}pub(super) enum {name} {{\n")
        };
        for variant in &e.0.variants {
            let tag = ident(&variant.name)?;
            let fields = variant.fields.iter().map(|t| {
                let field = self.rust_type(t)?;
                Some(if view { field.replace('&', "&'src ") } else { field })
            }).collect::<Option<Vec<_>>>()?;
            if fields.is_empty() {
                writeln!(decl, "    {tag},").ok()?;
            } else {
                writeln!(decl, "    {tag}({}),", fields.join(", ")).ok()?;
            }
        }
        decl.push_str("}\n");
        Some(decl)
    }

    // A concrete script enum can store a borrowed payload without a heap
    // snapshot. Only the active variant contributes its borrow.
    fn copy_view_enum(&self, ty: &Ty) -> bool {
        let Ty::Enum(e) = ty else { return false };
        e.0.module == self.project.modules[self.module].identity
            && ty.carries_borrow()
            && e.0.variants.iter().all(|v| v.fields.iter().all(rust_copy))
            && matches!(self.project.direct(self.module, &e.0.name),
                Some((Item::Enum(m, i), _)) if self.project.modules[m].file.enums[i].derive_copy)
    }

    fn can_consume(&self, value: &Value, repeated: bool) -> bool {
        !value.local
            || rust_copy(&value.ty)
            || matches!(
                self.project.refinement(&value.ty),
                Some(crate::parser::Refinement::Scalar(_))
            )
            || self.module_copy(&value.ty)
            || self.copy_view_enum(&value.ty)
            || (!repeated || self.iteration_locals.borrow().contains(&value.code))
                && self.reads.get(&value.code) == Some(&1)
    }

    fn new(
        project: &'p Project<'a>,
        checked: &'p Checked,
        module: usize,
        definitions: &'p Definitions,
        diagnostics: &'p RuntimeDiagnostics<'p>,
        body: &[Statement<'_>],
    ) -> Self {
        let mut emit = Self {
            project,
            module_types: None,
            private_contract: false,
            prefix: None,
            checked,
            script_runtime: false,
            module,
            definitions,
            diagnostics,
            iteration_locals: Default::default(),
            iteration_read: Default::default(),
            caller: Default::default(),
            loop_tail: Default::default(),
            parameters: Default::default(),
            propagated: Default::default(),
            error_type: Default::default(),
            wrap_success: Default::default(),
            returns_str: Default::default(),
            returns: Default::default(),
            nested_result: Default::default(),
            reads: HashMap::new(),
            writes: HashMap::new(),
            mutable: HashSet::new(),
            static_mutable: HashSet::new(),
        };
        let mut reads = HashMap::new();
        let mut writes = HashMap::new();
        let static_update = |pos| emit.site(pos).is_some_and(|(_, step)| step.static_text);
        (emit.mutable, emit.static_mutable) =
            binding_usage(body, &mut reads, &mut writes, Some(&static_update));
        emit.reads = reads;
        emit.writes = writes;
        emit
    }

    fn diagnostic(&self, step: &Step, kind: &'static str, text: &str) -> String {
        self.diagnostic_at(step.pos, &step.artifact_source, kind, text)
    }

    fn bounds_location(&self, step: &Step) -> String {
        let (source, pos) = self.diagnostics.location(&step.artifact_source, step.pos);
        let (file, _) = self.diagnostics.files.0.borrow_mut().insert_full(source);
        format!(
            "&const {{ __airr_source_files::file_{file}({}, {}) }}",
            pos.line, pos.column
        )
    }

    fn slice_shape_error(&self, pos: Position) -> String {
        self.diagnostic_at(
            pos,
            &self.project.modules[self.module].artifact_source,
            "ShapeError",
            "replacement must have the same length as the borrowed slice",
        )
    }

    fn diagnostic_at(&self, pos: Position, source: &str, kind: &'static str, text: &str) -> String {
        let msg = self.diagnostics.at(Diagnostic::new(kind, pos, text), source);
        let mut diagnostics = self.diagnostics.messages.borrow_mut();
        let base = format!(
            "{}_{}_{}",
            kind.trim_end_matches("Error").to_ascii_uppercase(),
            pos.line,
            pos.column
        );
        let mut name = base.clone();
        let mut n = 1;
        while diagnostics
            .get(&name)
            .is_some_and(|existing| existing != &msg)
        {
            n += 1;
            name = format!("{base}_{n}");
        }
        diagnostics.entry(name.clone()).or_insert(msg);
        format!("errors::{name}")
    }

    fn function(
        &self,
        name: &str,
        function: Option<&Function<'_>>,
        inputs: &[Ty],
        body: &'p [Statement<'a>],
        output: &Ty,
        tail: bool,
    ) -> Option<(String, bool)> {
        self.caller.set(function.map(|f| f.pos));
        if let Some(f) = function {
            self.mark(f.pos);
        }
        let params = function.map_or(&[][..], |f| f.parameters.as_slice());
        let qualifier = if function.is_some_and(|f| f.is_async) {
            "async "
        } else {
            ""
        };
        let mut scope = Scope::new();
        let mut args = Vec::new();
        for (param, ty) in params.iter().zip(inputs) {
            let name = parameter_name(param.name)?;
            if self.private_contract && let Some(plan) = &self.prefix
                && param.name == plan.limit
            {
                let slice = parameter_name(&plan.slice)?;
                scope.insert(param.name.into(), Binding::Place {
                    owner: slice.into(),
                    place: Place::Fixed(format!("({slice}.len() as i64)")),
                    ty: Ty::I64,
                });
                continue;
            }
            if param.name == "self"
                && (!(param.reference || param.mutable && self.project.record_dependency_sites)
                    || !matches!(ty, Ty::Struct(_))
                    || params.iter().any(|p| p.name == name)
                    || self.reads.contains_key(name)
                    || self.writes.contains_key(name))
            {
                return None;
            }
            self.parameters.borrow_mut().insert(name.into());
            if let Ty::Closure(callback) = ty
                && !param.mutable && !param.reference
            {
                let bound = if function?.return_origins.is_reference() {
                    self.projection_bound(callback)?
                } else {
                    self.borrowed_callback_bound(callback)?
                };
                args.push(format!("{name}: {bound}"));
                scope.insert(name.into(), Binding::Value(ty.clone()));
                continue;
            }
            if self.module_types.is_some() && param.mutable {
                if function?.contract.slices.contains_key(param.name) {
                    let Ty::Vector(e) = ty else {
                        return None;
                    };
                    args.push(format!("{name}: &mut [{}]", self.rust_type(&e.ty())?));
                } else {
                    args.push(format!("{name}: &mut {}", self.rust_type(ty)?));
                }
                scope.insert(
                    param.name.into(),
                    Binding::Indirect {
                        ty: ty.clone(),
                        mutable: true,
                    },
                );
                continue;
            }
            if param.reference {
                if param.mutable {
                    return None;
                }
                let rust = self.shared_type(ty)?;
                args.push(format!("{name}: {rust}"));
                let binding = match ty {
                    Ty::String => Binding::BorrowedStr,
                    Ty::Vector(_) => Binding::SlicePlace {
                        owner: name.into(),
                        ty: ty.clone(),
                    },
                    _ => Binding::Indirect {
                        ty: ty.clone(),
                        mutable: false,
                    },
                };
                scope.insert(param.name.into(), binding);
                continue;
            }
            let mutable = if self.writes.contains_key(name) {
                "mut "
            } else {
                ""
            };
            args.push(format!("{mutable}{name}: {}", self.rust_type(ty)?));
            scope.insert(name.into(), Binding::Value(ty.clone()));
        }
        let mut sized_params = vec![];
        if self.module_types.is_some()
            && let Some(f) = function.filter(|f| {
                !f.contract.slices.is_empty() || super::directory::ordered_sequence(f)
                    || (super::directory::generic_projection(f)
                        && inputs.first().and_then(Ty::parameter_name) == Some(f.generics[0]))
            })
        {
            for name in &f.generics {
                let mut parameter = ident(name)?.to_owned();
                if super::directory::ordered_sequence(f) {
                    if !crate::check::ordered_parameter(self.project, self.module, f, name) {
                        return None;
                    }
                    parameter.push_str(": TotalPreorder");
                }
                sized_params.push(parameter);
            }
        }
        if let Some((n, source)) = function.and_then(|f| f.contract.implicit) {
            scope.insert(
                n.into(),
                Binding::Place {
                    owner: source.into(),
                    place: Place::Fixed(format!("({}.len() as i64)", parameter_name(source)?)),
                    ty: Ty::I64,
                },
            );
        }
        let guards = if self.module_types.is_some()
            && !self.private_contract
            && let Some(f) = function
        {
            contracts::entry(self.project, self.module, f)?
        } else {
            String::new()
        };
        if let Some(f) = function.filter(|f| f.return_origins.is_reference())
            && (self.module_types.is_some() || f.return_origins.is_static())
        {
            let ty = super::directory::reference_type(f, &self.rust_type(output)?);
            let writable = ty.starts_with("&mut ");
            self.returns_str.set(!writable && output == &Ty::String);
            let text = if !writable && self.module_types.is_some()
                && let Some(read) = self.guarded_read(f, body, inputs)
            {
                read
            } else {
                guards + &self.reference_body(body, &mut scope, writable, f.return_origins.is_static())?
            };
            let (name, args, ty) = super::directory::reference_signature(name, args, ty, f.return_origins.parameters());
            let name = super::directory::sized_parameters(name, &sized_params);
            return Some((format!("pub(super) {qualifier}fn {name}({args}) -> {ty} {{\n{}}}\n", indent(&text)), false));
        }
        if tail
            && !self.wrap_success.get()
            && let [stmt] = body
            && stmt.binding.is_none()
            && let [(Expr::RustBlock { inputs: None, .. }, pos)] = &stmt.expression[..]
            && let Some((_, step)) = self.site(*pos)
            && let Instruction::RustCall(f, _) = &step.instruction
            && let Ok(sig) = &f.signature
            && sig.inputs.len() == params.len()
            && sig.output.airr(self.project, *pos).ok().as_ref() == Some(output)
            && sig
                .inputs
                .iter()
                .all(|(n, t)| matches!(scope.get(n), Some(Binding::Value(v)) if t.airr(self.project, *pos).ok().as_ref() == Some(v)))
        {
            let mut raw = String::new();
            for (n, ty) in &sig.inputs {
                match ty {
                    crate::rust_crates::RustType::Str => writeln!(raw, "let r#{n} = r#{n}.as_str();").ok()?,
                    crate::rust_crates::RustType::StringSlice | crate::rust_crates::RustType::Slice(_) => writeln!(raw, "let r#{n} = r#{n}.as_slice();").ok()?,
                    _ => {}
                }
            }
            writeln!(raw, "\0{}\0", f.name).ok()?;
            return Some((
                format!(
                    "pub(super) {qualifier}fn {name}({}) -> {} {{\n{}}}\n",
                    args.join(", "),
                    self.rust_type(output)?,
                    indent(&raw)
                ),
                false,
            ));
        }
        *self.error_type.borrow_mut() = result_items(output).map(|(_, e)| e.clone());
        let original = scope.clone();
        let (mut text, ty, fallible) = self.block(body, &mut scope, tail, false, true)?;
        if fallible
            && (self.wrap_success.get()
                || self.returns.get() > 0
                || !self.propagated.borrow().is_empty())
        {
            self.nested_result.set(true);
            self.propagated.borrow_mut().clear();
            self.iteration_locals.borrow_mut().clear();
            text = self
                .block(body, &mut original.clone(), tail, false, true)?
                .0;
        }
        text.insert_str(0, &guards);
        if self.script_runtime {
            if self.reads.contains_key("__airr_runtime")
                || self.writes.contains_key("__airr_runtime")
            {
                return None;
            }
            text.insert_str(
                0,
                "let mut __airr_runtime = airr_host_std::ScriptRuntime::default();\n",
            );
        }
        let wanted = if self.wrap_success.get() {
            result_items(output)?.0
        } else {
            output
        };
        let diverges = exits(body);
        let object_sources = function.and_then(Function::boxed_sources);
        if object_sources.is_some() {
            let Ty::Struct(boxed) = wanted else {
                return None;
            };
            if !diverges
                && !matches!(&ty, Ty::Struct(s) if boxed.accepts_box(s))
            {
                return None;
            }
            for key in boxed.box_payloads() {
                self.emit_object(boxed, key)?;
            }
        } else if &ty != wanted && !diverges {
            if self.wrap_success.get()
                || self.project.refinement(&ty).is_none()
                    && self.project.refinement(wanted).is_none()
            {
                return None;
            }
            let result = Value::new(format!("{{\n{text}}}"), ty);
            let result = self.refinement_conversion(result, wanted)?;
            if &result.ty != wanted {
                return None;
            }
            text = format!("{}\n", result.code);
        }
        // A runtime diagnostic and a recoverable error have distinct exits.
        for source in self.propagated.borrow().iter() {
            let (_, target) = result_items(output)?;
            if source != target {
                self.emit_from(source, target)?;
            }
        }
        let ty = self.rust_type(output)?;
        let ty = if fallible {
            format!("Result<{ty}, {RUNTIME_ERROR}>")
        } else {
            ty
        };
        let (name, args, ty) = if let Some(f) = function.filter(|f| !f.marker_lifetimes.is_empty()) {
            f.marker_lifetimes.signature(name, args, ty)
        } else if let Some(sources) = object_sources {
            super::directory::object_signature(name, args, ty, &sources)
        } else if let Some(types) = self.module_types
            && let Some(function) = self.project.modules[self.module]
                .file
                .functions
                .iter()
                .find(|f| f.name == name)
            && let Some(fields) = types.field_sources(function, self.checked)
        {
            let (name, args, ty) = fields.signature(name, args, ty);
            // A helper can be specialized with concrete types, or with the
            // caller's type parameters in a different order.
            let mut generics = Vec::new();
            for input in inputs {
                if let Ty::Struct(s) = input {
                    for parameter in s.0.arguments.iter().filter_map(Ty::parameter_name) {
                        if !generics.contains(&parameter) {
                            generics.push(parameter);
                        }
                    }
                }
            }
            generics.sort_by_key(|g| function.generics.iter().position(|p| p == g));
            (super::directory::with_generics(name, generics.into_iter()), args, ty)
        } else {
            super::directory::signature(name, args, ty)
        };
        let name = super::directory::sized_parameters(name, &sized_params);
        let visibility = if self.private_contract {
            ""
        } else {
            "pub(super) "
        };
        Some((
            format!(
                "{visibility}{qualifier}fn {name}({args}) -> {ty} {{\n{}}}\n",
                indent(&text)
            ),
            fallible,
        ))
    }

    fn tail_value(&self, code: String, function: bool, fallible: bool) -> String {
        if !function {
            return code;
        }
        let code = if self.wrap_success.get() {
            format!("Ok({code})")
        } else {
            code
        };
        if self.nested_result.get() || fallible && !self.wrap_success.get() {
            format!("Ok({code})")
        } else {
            code
        }
    }

    fn overflow_expr(&self, checked: String, step: &Step) -> Option<String> {
        let ty = self
            .project
            .resolve_type(
                self.module,
                &crate::parser::TypeName::Named("std::num::OverflowError".into()),
                step.pos,
                None,
            )
            .ok()?;
        let name = self.rust_type(&ty)?;
        let location = self.diagnostic(step, "OverflowError", if step.ty == Ty::Usize { "result outside usize range" } else { "result outside i64 range" });
        let name = format!("{name}({location})");
        self.propagated.borrow_mut().push(ty);
        if self.nested_result.get() {
            Some(format!(
                "match {checked} {{ Some(v) => v, None => return Ok(Err({name}.into())) }}"
            ))
        } else {
            Some(format!("{checked}.ok_or({name})?"))
        }
    }

    fn emit_from(&self, source: &Ty, target: &Ty) -> Option<()> {
        let defining_module = match target {
            Ty::Enum(layout) => &layout.0.module,
            Ty::Struct(layout) if self.module_types.is_some() => &layout.0.module,
            _ => return None,
        };
        if *defining_module != self.project.modules[self.module].identity {
            return None;
        }
        let Item::TraitMethod(tr, slot) = self
            .project
            .std_item(&["convert", "From", "from"], Position::START)
            .ok()?
        else {
            return None;
        };
        let matches = self
            .project
            .candidates(
                tr,
                target,
                Some(std::slice::from_ref(source)),
                Position::START,
            )
            .ok()?;
        let [index] = matches.as_slice() else {
            return None;
        };
        let (owner, f) = self
            .project
            .function(self.project.instance(*index).methods[slot]);
        if owner != self.module || f.parameters.len() != 1 {
            return None;
        }
        let header = format!(
            "impl From<{}> for {}",
            self.rust_type(source)?,
            self.rust_type(target)?
        );
        let shared = |ty: &Ty| match ty {
            Ty::Struct(s) => {
                s.0.module == *defining_module
                    && self.module_types.and_then(|t| t.name(&s.0.name)).is_some()
            }
            Ty::Enum(e) => {
                e.0.module == *defining_module
                    && self.module_types.and_then(|t| t.name(&e.0.name)).is_some()
            }
            Ty::I64 | Ty::Usize | Ty::F64 | Ty::Bool | Ty::Char | Ty::String | Ty::U8 => true,
            _ => false,
        };
        let key = if shared(source) && shared(target) {
            format!("#shared {header}")
        } else {
            header.clone()
        };
        if let Some(done) = self.definitions.items.borrow().get(&key) {
            return done.as_ref().map(|_| ());
        }
        self.definitions.items.borrow_mut().insert(key.clone(), None);
        let mut emit = Emitter::new(
            self.project,
            self.checked,
            owner,
            self.definitions,
            self.diagnostics,
            &f.body,
        );
        emit.module_types = self.module_types;
        let (code, fallible) = emit.function(
            "from",
            Some(f),
            std::slice::from_ref(source),
            &f.body,
            target,
            true,
        )?;
        if fallible {
            return None;
        }
        let code = format!(
            "{header} {{\n{}}}\n",
            indent(code.strip_prefix("pub(super) ")?)
        );
        self.definitions.items
            .borrow_mut()
            .insert(key, Some((code, false)));
        Some(())
    }

    fn emit_object(&self, boxed: &crate::value::RecordType, payload_key: &Ty) -> Option<()> {
        let interface = boxed.object_trait()?;
        if interface.0.module != self.project.modules[self.module].identity {
            return None;
        }
        let pos = Position::START;
        let name = ident(&interface.0.name)?;
        let tr = self.project.object_trait(self.module, name, pos).ok()?;
        let payload = self
            .project
            .expand_box_key(payload_key, pos)
            .ok()?;
        let header = format!("impl {name} for {}", self.rust_type(&payload)?);
        let key = format!("#shared {header}");
        if self.definitions.items.borrow().contains_key(&key) {
            return Some(());
        }
        self.definitions
            .items
            .borrow_mut()
            .insert(key.clone(), None);
        let candidates = self.project.candidates(tr, &payload, Some(&[]), pos).ok()?;
        let [index] = candidates.as_slice() else {
            return None;
        };
        let mut code = format!("{header} {{\n");
        for (slot, &id) in self.project.instance(*index).methods.iter().enumerate() {
            let (owner, f) = self.project.function(id);
            let checked = crate::check::typed_method(self.project, *index, slot).ok()?;
            let mut emit = Emitter::new(
                self.project,
                &checked,
                owner,
                self.definitions,
                self.diagnostics,
                &f.body,
            );
            emit.module_types = self.module_types;
            let mut scope = Scope::new();
            scope.insert("self".into(), Binding::ObjectSelf(payload.clone(), tr));
            let (body, _, false) = emit.block(&f.body, &mut scope, true, false, true)? else {
                return None;
            };
            let result = self.rust_type(&checked.steps[*checked.outputs.first()?].ty)?;
            let method = format!(
                "fn {}(&self) -> {result} {{\n{}}}\n",
                ident(f.name)?,
                indent(&body)
            );
            code.push_str(&indent(&method));
        }
        code.push_str("}\n");
        self.definitions
            .items
            .borrow_mut()
            .insert(key, Some((code, false)));
        Some(())
    }

    fn helper(
        &self,
        m: usize,
        i: usize,
        inputs: &[Ty],
        site: Option<(Position, &Step)>,
    ) -> Option<(String, Ty, bool)> {
        let call = site.map(|(_, step)| step);
        let actual = call.map(|step| &step.ty);
        let f = &self.project.modules[m].file.functions[i];
        // Imported modules often share helper names such as open or parse.
        let qualified;
        let name = if self.project.record_dependency_sites && self.project.is_standard(m)
            && self.project.modules[m].name.starts_with("std.python.") {
            qualified = format!("__airr_python_{m}_{i}");
            qualified.as_str()
        } else {
            ident(f.name)?
        };
        if (m != self.module && !self.project.record_dependency_sites)
            || f.parameters.len() != inputs.len()
            || !f.is_async && !f.return_origins.parameters().is_empty()
        {
            return None;
        }
        let mut bindings = HashMap::new();
        if f.is_generic() {
            if actual.is_none()
                || (self.module_types.is_none()
                    && !inputs.iter().any(|ty| {
                        shared_view(ty) || self.copy_view_enum(ty)
                            || matches!(ty, Ty::Enum(e) if e.0.arguments.len() == 1
                                && crate::check::owns_constant_data(ty))
                    }))
            {
                return None;
            }
            for (p, ty) in f.parameters.iter().zip(inputs) {
                match (p.ty.as_ref()?, ty) {
                    (crate::parser::TypeName::Named(n), ty) if f.generics.contains(&n.as_str()) => {
                        bindings.insert(n.clone(), ty.clone());
                    }
                    (
                        crate::parser::TypeName::Applied {
                            constructor,
                            arguments,
                        },
                        Ty::Vector(el),
                    ) if constructor == "Vec" => {
                        if let [crate::parser::TypeName::Named(n)] = arguments.as_slice()
                            && f.generics.contains(&n.as_str())
                        {
                            bindings.insert(n.clone(), el.ty());
                        }
                    }
                    (crate::parser::TypeName::Applied { arguments, .. }, ty) => {
                        let actuals = match ty {
                            Ty::Struct(record) => &record.0.arguments,
                            Ty::Enum(layout) => &layout.0.arguments,
                            _ => continue,
                        };
                        for (arg, actual) in arguments.iter().zip(actuals) {
                            if let crate::parser::TypeName::Named(n) = arg && f.generics.contains(&n.as_str()) {
                                bindings.insert(n.clone(), actual.clone());
                            }
                        }
                    }
                    _ => {}
                }
            }
            if bindings.len() != f.generics.len()
                || self
                    .definitions
                    .instances
                    .borrow_mut()
                    .insert(name.into(), inputs.to_vec())
                    .is_some_and(|old| old != inputs)
            {
                return None;
            }
        }
        let resolve = |t: &crate::parser::TypeName| {
            self.project.bound_type(m, t, &bindings, None, f.pos).ok()
        };
        for (p, t) in f.parameters.iter().zip(inputs) {
            if (p.mutable && self.module_types.is_none())
                || (p.mutable || p.reference) && actual.is_none()
                || resolve(p.ty.as_ref()?)? != *t
                || (!matches!(t, Ty::Closure(_)) && self.rust_type(t).is_none())
            {
                return None;
            }
        }
        if actual.is_none()
            && (f.infer_raises
                || f.raises.is_some()
                    && self
                        .project
                        .raise_contract(m, f.raises.as_deref()?, &HashMap::new(), f.pos)
                        .ok()?
                        .0
                        .is_some())
        {
            return None;
        }
        let declared = match &f.returns {
            Some(ty) if ty.boxed_trait().is_some() => actual?.clone(),
            Some(ty) => resolve(ty)?,
            None if !f.is_async && !f.infer_raises && f.raises.is_none() => {
                actual.cloned().unwrap_or(Ty::Null)
            }
            None => Ty::Null,
        };
        let actual = if f.is_async {
            let Ty::Future(future) = actual? else {
                return None;
            };
            if !inputs.iter().zip(&f.parameters).all(|(ty, p)| p.reference || rust_copy(ty)) {
                return None;
            }
            Some(&future.0.output)
        } else {
            actual
        };
        let output = actual.cloned().unwrap_or_else(|| declared.clone());
        let wrap = output != declared;
        if wrap
            && !(result_items(&output).is_some_and(|(ok, _)| ok == &declared)
                && (f.infer_raises || f.raises.is_some()))
        {
            return None;
        }
        // REPL helpers share one Rust module. Reject ambiguous exported names.
        if self.definitions.owners.borrow_mut()
            .insert(name.into(), (m, i))
            .is_some_and(|owner| owner != (m, i))
        {
            return None;
        }
        let checked_call = self.module_types.is_some()
            && m == 0
            && self.module == m
            && self
                .caller
                .get()
                .zip(site)
                .is_some_and(|(caller, (at, _))| {
                    self.project.contracts.borrow().checked_call(
                        m,
                        caller,
                        at,
                        crate::modules::FunctionId::Free(m, i),
                    )
                });
        // An exported generic sort also occurs as a concrete helper inside
        // a checked i64 caller. Keep the helper's own symbolic binder so the
        // body and the comparison dictionary agree.
        let concrete_order = checked_call
            && f.is_module_export()
            && super::directory::ordered_sequence(f)
            && inputs
                .iter()
                .any(|ty| matches!(ty, Ty::Vector(e) if e.ty() == Ty::I64));
        let guarded = concrete_order
            || checked_call
                && !f.public
                && !f.is_generic()
                && !f.contract.requires.is_empty()
                && f.parameters.iter().zip(inputs).all(|(p, ty)| {
                    !p.mutable
                        && match ty {
                            Ty::I64 | Ty::Bool | Ty::RustNumber(crate::value::RustNumber::U64) => {
                                !p.reference
                            }
                            Ty::Vector(e) => p.reference && e.ty() == Ty::I64,
                            _ => false,
                        }
                });
        // A callback or an unverified caller cannot share a guard-free body.
        if !guarded && self.definitions.guarded_by_caller.borrow().contains(name) {
            return None;
        }
        if let Some(done) = self.definitions.items.borrow().get(name) {
            if done.is_none()
                && call.is_some_and(|s| {
                    matches!(s.instruction, Instruction::Apply(Operator::Call(_), _))
                })
            {
                self.definitions
                    .recursive_calls
                    .borrow_mut()
                    .insert(name.into());
                return Some((
                    name.to_owned(),
                    output,
                    self.definitions.fallible.contains(name),
                ));
            }
            return Some((name.to_owned(), output, done.as_ref()?.1));
        }
        self.definitions
            .items
            .borrow_mut()
            .insert(name.into(), None);
        // A private direct call has already discharged its preconditions
        // in Compiler::preconditions. Check the helper itself under its
        // own symbolic binder, even when the caller uses another name.
        let generic_contract = concrete_order || self.module_types.is_some()
            && m == 0
            && call.is_some()
            && !f.is_module_export()
            && super::directory::ordered_sequence(f)
            && inputs.iter().any(|ty| matches!(ty, Ty::Vector(e) if e.ty().parameter_name().is_some()));
        if guarded {
            self.definitions.guarded_by_caller.borrow_mut().insert(name.into());
        }
        let private_contract = generic_contract || guarded;
        let symbolic;
        let inputs = if generic_contract {
            let bindings = [(f.generics[0].to_owned(), Ty::type_parameter(f.generics[0]))].into();
            symbolic = f
                .parameters
                .iter()
                .map(|p| {
                    self.project
                        .bound_type(m, p.ty.as_ref()?, &bindings, None, f.pos)
                        .ok()
                })
                .collect::<Option<Vec<_>>>()?;
            symbolic.as_slice()
        } else {
            inputs
        };
        let instance;
        // A reduction's callback indices belong to its own worker table.
        // Rechecking the helper avoids merging indices from distinct calls.
        let checked = if m == 0
            && (f.is_generic()
                || f.boxed_sources().is_some()
                || f.contract.active() && self.project.contracts.borrow().parallel_reduction(m, f)
                || self.module_types.is_some_and(|types| types.independent_output(f)))
        {
            instance = crate::check::typed_entry(self.project, f.name, inputs).ok()?;
            &instance
        } else {
            self.checked
        };
        let lowered = if f.is_generic() && let [input] = inputs {
            crate::check::inductive::count_loop(self.project, crate::modules::FunctionId::Free(m, i), input)
        } else {
            None
        };
        let body = lowered.as_deref().unwrap_or(&f.body);
        let mut emit = Emitter::new(
            self.project,
            checked,
            m,
            self.definitions,
            self.diagnostics,
            body,
        );
        emit.module_types = self.module_types;
        emit.private_contract = private_contract;
        if private_contract
            && let Some(plan) = &self.prefix
            && plan.definition == f.pos
            && plan.helper == f.name
        {
            emit.prefix = Some(plan.clone());
        }
        emit.wrap_success.set(wrap);
        let outer = self.site_before();
        let (code, fallible) = self.cached_helper(m, i)
            .or_else(|| emit.function(name, Some(f), inputs, body, &output, true))
            .or_else(|| self.checked_helper(m, i, name, inputs, &output))?;
        self.restore_site(outer);
        if f.is_async && fallible {
            return None;
        }
        // A script can call its public entry directly when both lowerings
        // agree. Specialized or guarded helpers keep their local definition.
        let code = if m == 0 && self.definitions.exports.get(name) == Some(&code) {
            format!("use super::{name};\n")
        } else {
            format!("{}\n{code}", self.project.source_comment(m, f.pos))
        };
        self.definitions.items
            .borrow_mut()
            .insert(name.into(), Some((code, fallible)));
        Some((name.to_owned(), output, fallible))
    }

    fn site(&self, pos: Position) -> Option<(&'p SourceSite, &'p Step)> {
        let (frame, site) = self.site_in_frame(pos)?;
        Some((site, &frame.steps[site.value]))
    }

    fn site_in_frame(&self, pos: Position) -> Option<(&'p Checked, &'p SourceSite)> {
        let key = (self.module, pos.line, pos.column);
        let mut frames = self
            .checked
            .frames()
            .filter_map(|p| p.sites.get(&key).map(|site| (p, site)));
        let (frame, site) = frames.next()?;
        let site = site.as_ref()?;
        for (next, other) in frames {
            if !site.compatible(&frame.steps, other.as_ref()?, &next.steps) {
                return None;
            }
        }
        Some((frame, site))
    }

    fn block(
        &self,
        body: &'p [Statement<'a>],
        scope: &mut Scope,
        returns: bool,
        repeated: bool,
        function: bool,
    ) -> Option<(String, Ty, bool)> {
        let unit_tail = returns && body.last().is_some_and(Statement::discards_value);
        let returns = returns && !unit_tail;
        let (mut text, mut result, mut fallible) = (String::new(), Ty::Null, false);
        let mut releases = BTreeMap::<usize, Vec<&str>>::new();
        for (i, s) in body.iter().enumerate() {
            if let Some(names) = releases.remove(&i) {
                for name in names {
                    writeln!(text, "::std::mem::drop({name});").ok()?;
                }
            }
            // Erased local proofs leave only a pure unit statement.
            if i + 1 < body.len()
                && s.binding.is_none()
                && matches!(&s.expression[..], [(Expr::Name(n), _)] if n == "NULL")
            {
                continue;
            }
            if let Some(pos) = s.position() {
                self.mark(pos);
                writeln!(text, "{}", self.project.source_comment(self.module, pos)).ok()?;
            }
            if let Some(pat) = &s.pattern {
                let Some(((Expr::Match(arms), _), subject)) = s.expression.split_last() else {
                    return None;
                };
                let [success, fallback] = arms.as_slice() else {
                    return None;
                };
                if !matches!(
                    fallback.body.last()?.expression.as_slice(),
                    [(Expr::RequireExit, _)]
                ) || pat.fields.iter().any(|f| f.2)
                {
                    return None;
                }
                let value = self.expression(subject, scope, true, repeated)?.value()?;
                let Ty::Enum(layout) = &value.ty else {
                    return None;
                };
                let variant = success.variant.rsplit("::").next()?;
                let fields = &layout.0.variants.iter().find(|v| v.name == variant)?.fields;
                let (otherwise, _, fails) = self.block(
                    &fallback.body[..fallback.body.len() - 1],
                    &mut scope.clone(),
                    false,
                    repeated,
                    false,
                )?;
                let pattern = if success.bindings.is_empty() {
                    String::new()
                } else {
                    format!("({})", success.bindings.join(", "))
                };
                writeln!(
                    text,
                    "let {}::{variant}{pattern} = {} else {{\n{}}};",
                    self.rust_type(&value.ty)?.split('<').next()?,
                    value.code,
                    indent(&otherwise)
                )
                .ok()?;
                for (&name, ty) in success.bindings.iter().zip(fields) {
                    if name != "_" {
                        if reborrowed_by_closure(scope, name) { return None; }
                        scope.insert(ident(name)?.into(), Binding::Value(ty.clone()));
                    }
                }
                fallible |= value.fallible || fails;
                if returns && i + 1 == body.len() {
                    writeln!(text, "{}", self.tail_value("()".into(), function, fallible)).ok()?;
                }
                continue;
            }
            let tail = returns && i + 1 == body.len();
            if let [(Expr::Closure(f), _)] = s.expression.as_slice()
                && f.writable_captures > 0
            {
                if tail { return None; }
                let name = ident(s.binding?.0)?;
                self.borrowing_closure(name, f, scope, &body[i + 1..], &mut text)?;
                continue;
            }
            let operand =
                self.expression(&s.expression, scope, tail || s.binding.is_some(), repeated)?;
            if matches!(s.expression.last(), Some((Expr::Panic | Expr::Return, _))) {
                let value = operand.value()?;
                writeln!(text, "{}", value.code).ok()?;
                return Some((text, Ty::Null, fallible || value.fallible));
            }
            if !s.destination.is_empty() {
                if tail {
                    return None;
                }
                let dest = self.expression(&s.destination, scope, true, repeated)?;
                let value = operand.value()?;
                match dest {
                    Operand::Alias(place, ty) if ty == value.ty && self.can_consume(&value, repeated) => {
                        fallible |= value.fallible;
                        writeln!(text, "{} = {};", place.code(), value.code).ok()?;
                        continue;
                    }
                    Operand::Value(field) if field.ty == value.ty
                        && match &s.destination[..] {
                            [(Expr::Name(base), _), (Expr::Field(_), _)] => {
                                field.local && matches!(scope.get(base.as_str()), Some(Binding::Indirect { mutable: true, .. } | Binding::Value(_)))
                            }
                            [(Expr::Name(base), _), (Expr::IndexBase(_), _), .., (Expr::Index { range: false }, pos)] => {
                                matches!(scope.get(base.as_str()), Some(Binding::Indirect { mutable: true, .. }))
                                    && self.site(*pos)?.1.refined_index()
                            }
                            _ => false,
                        }
                        && self.can_consume(&value, repeated) =>
                    {
                        fallible |= field.fallible || value.fallible;
                        writeln!(text, "{} = {};", field.code, value.code).ok()?;
                        continue;
                    }
                    Operand::Element { base, at, location }
                        if base.ty.vector_element()? == value.ty =>
                    {
                        let item = if self.can_consume(&value, repeated) {
                            value.code
                        } else {
                            format!("{}.clone()", value.receiver())
                        };
                        writeln!(text, "airr_host_std::vector_storage::set_at({item}, {}, &mut {}, {location})?;", at.code, base.code).ok()?;
                    }
                    Operand::Slice {
                        base,
                        range,
                        location,
                    } if base.ty == value.ty => {
                        let shape = self.slice_shape_error(s.binding?.1);
                        let items = if value.local && value.code == base.code {
                            format!("{}.clone()", value.code)
                        } else {
                            value.code
                        };
                        writeln!(text, "airr_host_std::vector_storage::set_slice(&{items}, {range}, &mut {}, {location}, {shape})?;", base.code).ok()?;
                    }
                    _ => return None,
                }
                fallible = true;
                continue;
            }
            if s.reference {
                if tail {
                    return None;
                }
                fallible |=
                    self.bind_place(s, operand, scope, &body[i + 1..], &mut text)?;
                continue;
            }
            if let Operand::Slice {
                base,
                range,
                location,
            } = operand
            {
                if tail {
                    return None;
                }
                let name = ident(s.binding?.0)?;
                self.bind_slice(
                    name,
                    base,
                    range,
                    location,
                    scope,
                    &body[i + 1..],
                    &mut text,
                    repeated,
                )?;
                fallible = true;
                continue;
            }
            if !tail && s.binding.is_none()
                && let Operand::Cursor(cursor) | Operand::CursorPlace(cursor) = &operand
            {
                writeln!(text, "let _ = &({});", cursor.code).ok()?;
                fallible |= cursor.create_fallible;
                continue;
            }
            if let Operand::Cursor(mut cursor) = operand {
                let name = ident(s.binding?.0)?;
                if tail || repeated || scope.contains_key(name) || self.writes.get(name) != Some(&1)
                {
                    return None;
                }
                if cursor.loans.iter().any(|owner| !places::can_hold_reference(name, owner, scope, &body[i + 1..])) {
                    return None;
                }
                writeln!(text, "let mut {name} = {};", cursor.code).ok()?;
                fallible |= cursor.create_fallible;
                cursor.whole_slice = None;
                cursor.code = name.into();
                cursor.create_fallible = false;
                scope.insert(
                    name.into(),
                    Binding::Cursor {
                        stored_type: if self.project.record_dependency_sites {
                            self.python_cursor_type(s, &cursor.item)
                        } else {
                            None
                        },
                        cursor,
                        reused: self.reads.get(name) != Some(&1),
                    },
                );
                continue;
            }
            if let Operand::SliceLoan { value, owner, writable } = operand {
                let (name, _) = s.binding?;
                if tail || scope.contains_key(name)
                    || self.reads.get(name) != Some(&1)
                    || !places::can_hold_reference(name, &owner, scope, &body[i + 1..]) {
                    return None;
                }
                writeln!(text, "let {} = {};", ident(name)?, value.code).ok()?;
                fallible |= value.fallible;
                scope.insert(name.into(), Binding::SliceLoan { ty: value.ty, owner, writable });
                continue;
            }
            if let Some((name, pos)) = s.binding
                && !tail
                && s.annotation.is_none()
                && matches!(scope.get(name), None | Some(Binding::StaticText))
                && (!self.mutable.contains(&pos) || self.static_mutable.contains(&pos))
                && (matches!(operand, Operand::Text(_))
                    || matches!(&operand, Operand::BorrowedStr { value, .. }
                        if matches!(scope.get(&value.code), Some(Binding::StaticText))
                            || self.site(s.expression.last()?.1).is_some_and(|(_, step)| step.static_text)))
            {
                let name = ident(name)?;
                let literal = operand.static_str()?;
                fallible |= literal.fallible;
                if scope.contains_key(name) {
                    writeln!(text, "{name} = {};", literal.code).ok()?;
                } else {
                    let mutable = if self.mutable.contains(&pos) { "mut " } else { "" };
                    writeln!(text, "let {mutable}{name}: &str = {};", literal.code).ok()?;
                    scope.insert(name.into(), Binding::StaticText);
                }
                continue;
            }
            let mut value = operand.value()?;
            if let Some((name, pos)) = s.binding
                && matches!(value.ty, Ty::I64 | Ty::F64 | Ty::Struct(_))
            {
                let expected = match scope.get(name) {
                    Some(Binding::Value(old)) => Some(old.clone()),
                    _ => s
                        .annotation
                        .as_ref()
                        .and_then(|t| self.project.resolve_type(self.module, t, pos, None).ok()),
                };
                if let Some(ty) = expected {
                    value = self.refinement_conversion(value, &ty)?;
                }
            }
            if let Some((name, pos)) = s.binding
                && let Some(Binding::SlicePlace { ty, .. }) = scope.get(name)
            {
                if tail || value.ty != *ty {
                    return None;
                }
                let loc = self.slice_shape_error(pos);
                writeln!(
                    text,
                    "airr_host_std::vector_storage::replace_slice(&{}, {name}, {loc})?;",
                    value.code
                )
                .ok()?;
                fallible = true;
                continue;
            }
            if let Some((name, _)) = s.binding && let Some(Binding::Indirect { mutable: true, .. }) = scope.get(name) {
                if tail || value.local && !self.can_consume(&value, repeated) { return None; }
                writeln!(text, "*{name} = {};", value.code).ok()?;
                fallible |= value.fallible;
                continue;
            }
            if (s.binding.is_some() || tail && function)
                && let Some((Expr::Call { .. }, pos)) = s.expression.last()
                && self.site(*pos).is_some_and(|(site, _)| {
                    matches!(site.target, Some(Target::Item(Item::Variant(..))))
                })
                && (option_item(&value.ty).is_some() || result_items(&value.ty).is_some())
                && let Some(variant) = value
                    .code
                    .strip_prefix(&format!("<{}>::", self.rust_type(&value.ty)?))
            {
                // Rust has the concrete enum type from the binding or return signature.
                value.code = variant.into();
            }
            if (tail && function || s.binding.is_some())
                && value.ty == Ty::I64
                && s.expression.iter().all(|(node, _)| {
                    matches!(
                        node,
                        Expr::Number { .. }
                            | Expr::Binary(Operator::Add | Operator::Sub | Operator::Mul)
                            | Expr::Unary(Operator::Neg)
                    )
                })
                && !value.code.contains('.')
            {
                // In a typed binding or return, Rust infers the integer literals.
                value.code = value
                    .code
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(&value.code)
                    .replace("_i64", "");
            }
            if tail
                && !function
                && !rust_copy(&value.ty)
                && (s.binding.is_some() || !self.can_consume(&value, repeated))
            {
                return None;
            }
            fallible |= value.fallible;
            if let Some((name, pos)) = s.binding {
                let name = ident(name)?;
                if !self.private_contract && let Some(plan) = &self.prefix && name == plan.counter {
                    // This local now holds the reborrow. Ordinary counter
                    // reads still produce an i64, including short-circuit tests.
                    if pos == plan.initialize {
                        let xs = parameter_name(&plan.buffer)?;
                        writeln!(text, "let mut {name} = {xs}.as_mut_slice();").ok()?;
                        scope.insert(name.into(), Binding::Place {
                            owner: xs.into(),
                            place: Place::Fixed(format!("({name}.len() as i64)")),
                            ty: Ty::I64,
                        });
                    } else if pos == plan.update {
                        writeln!(text, "{name} = {name}.split_at_mut(({}) as usize).0;", value.code).ok()?;
                    } else {
                        return None;
                    }
                    continue;
                }
                // In `a = b; b = c` a plain local b is reinitialized before
                // its next use, even on a loop back edge. Other uses need
                // the value semantics of Nat despite its owned magnitude.
                if value.ty == Ty::Nat && !self.can_consume(&value, repeated) {
                    let reinitialized = matches!(&s.expression[..], [(Expr::Name(n), _)] if n == &value.code)
                        && matches!(scope.get(&value.code), Some(Binding::Value(Ty::Nat)))
                        && body.get(i + 1).is_some_and(|next| {
                            next.binding_kind == BindingKind::Update
                                && next.binding.is_some_and(|(n, _)| n == value.code)
                                && next.destination.is_empty()
                                && !next.reference
                                && matches!(&next.expression[..], [(Expr::Name(other), _)]
                                    if other != &value.code && matches!(scope.get(other), Some(Binding::Value(Ty::Nat))))
                        });
                    if !reinitialized {
                        value.code = format!("({}).clone()", value.code);
                    }
                    value.local = false;
                }
                if !self.can_consume(&value, repeated)
                    && !matches!(&s.expression[..], [(Expr::Name(_), pos)] if self.site(*pos).is_some_and(|(_, step)| step.ty == value.ty))
                {
                    return None;
                }
                let declared = match scope.get(name) {
                    Some(Binding::Value(old)) if *old == value.ty => String::new(),
                    Some(Binding::Place { place, ty, .. }) if *ty == value.ty => place.code(),
                    Some(_) => return None,
                    None => {
                        if repeated {
                            self.iteration_locals.borrow_mut().insert(name.into());
                        }
                        // An unused cold Future must release its captures
                        // before a later statement can replace their owners.
                        if matches!(value.ty, Ty::Future(_)) && !self.reads.contains_key(name)
                            && !self.mutable.contains(&pos) {
                            releases.entry(i + 1).or_default().push(name);
                        } else if matches!(&value.ty, Ty::Struct(s) if s.object_trait().is_some())
                            && let Some(end) = places::object_end(name, &body[i + 1..]) {
                            releases.entry(i + 1 + end).or_default().push(name);
                        }
                        scope.insert(name.to_owned(), Binding::Value(value.ty.clone()));
                        let mutable = match s.binding_kind {
                            BindingKind::Declare => self.mutable.contains(&pos),
                            BindingKind::Let => false,
                            BindingKind::Update => return None,
                        };
                        let mutable = if mutable { "mut " } else { "" };
                        if matches!(value.ty, Ty::Future(_)) {
                            format!("let {mutable}{name}")
                        } else { format!("let {mutable}{name}: {}", self.rust_type(&value.ty)?) }
                    }
                };
                let lhs = if declared.is_empty() { name } else { &declared };
                writeln!(text, "{lhs} = {};", value.code).ok()?;
                if s.binding_kind != BindingKind::Update
                    && !self.mutable.contains(&pos)
                    && let Ty::Struct(record) = &value.ty
                    && !record.is_tuple() && !record.is_borrow()
                    && record.0.fields.iter().filter(|f| shared_view(&f.ty)).count() > 1
                {
                    for (index, field) in record.0.fields.iter().enumerate() {
                        if !shared_view(&field.ty) {
                            continue;
                        }
                        let local = format!("__airr_{name}_{index}");
                        if scope.contains_key(&local)
                            || self.writes.contains_key(&local)
                            || self.reads.contains_key(&local)
                        {
                            return None;
                        }
                        let key = if field.name.bytes().all(|c| c.is_ascii_digit()) {
                            field.name.clone()
                        } else {
                            format!("r#{}", ident(&field.name)?)
                        };
                        writeln!(text, "let {local} = {name}.{key};").ok()?;
                    }
                    scope.insert(name.into(), Binding::SharedFields(value.ty.clone()));
                }
                if tail {
                    let bound = scope.get(name)?.read(name, repeated)?.value()?;
                    writeln!(text, "{}", self.tail_value(bound.code, function, fallible)).ok()?;
                    result = value.ty;
                }
            } else if tail {
                writeln!(text, "{}", self.tail_value(value.code, function, fallible)).ok()?;
                result = value.ty;
            } else {
                writeln!(text, "{};", value.code).ok()?;
            }
        }
        if unit_tail && function {
            writeln!(text, "{}", self.tail_value("()".into(), true, fallible)).ok()?;
        } else if function && fallible && !returns {
            text.push_str("Ok(())\n");
        }
        Some((text, result, fallible))
    }
}
