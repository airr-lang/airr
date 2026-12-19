//! Native scopes borrow disjoint scalar slices directly. Only closed programs
//! whose reachable definitions have a single Rust signature use this lowering.
use super::{ident, indent, inventory};
use crate::{
    check::{Checked, Instruction, Target},
    diagnostic::Position,
    modules::{Item, Project},
    parser::{Access, Argument, Closure, Expr, Function, Parameter, Statement},
    value::{Code, Operator, ThreadOp, Ty},
};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;

mod checks;
use checks::{Check, Checks};
mod chunks;
mod expressions;
mod methods;

#[derive(Clone, PartialEq)]
enum Storage {
    Value,
    Vector,
    Slice,
    SliceMut,
    ElementMut,
    Split,
    Chunks { slice: String, width: usize },
    Array(usize),
    EnumeratedMut,
    Scope,
    Callback,
    Iterator(Box<Storage>),
    Pair(Box<Storage>, Box<Storage>),
    Handle,
    OptionalHandle,
}

#[derive(Clone)]
struct Value {
    code: String,
    storage: Storage,
}

impl Value {
    fn new(code: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            storage: Storage::Value,
        }
    }
    fn with(code: impl Into<String>, storage: Storage) -> Self {
        Self {
            code: code.into(),
            storage,
        }
    }
}

enum Operand<'p, 'a> {
    Value(Value),
    Closure(&'p Closure<'a>),
}

impl Operand<'_, '_> {
    fn value(self) -> Option<Value> {
        if let Self::Value(v) = self {
            Some(v)
        } else {
            None
        }
    }
}

type Scope = HashMap<String, Value>;

struct Program<'p, 'a> {
    project: &'p Project<'a>,
    checked: &'p Checked,
    // Source order also makes the generated file convenient to compare.
    definitions: BTreeMap<(usize, usize), String>,
    checks: Checks,
    fallible_callbacks: bool,
    active: HashSet<(usize, usize)>,
    fallible: HashMap<(usize, usize), bool>,
}

fn key(p: Position) -> (usize, usize) {
    (p.line, p.column)
}

pub(super) fn source(project: &Project<'_>, checked: &Checked) -> Option<super::Source> {
    let file = &project.modules[0].file;
    if !file.script.statements.is_empty()
        || checked.is_async
        || !checked.steps.iter().any(|s| {
            matches!(
                s.instruction,
                Instruction::Apply(Operator::Thread(ThreadOp::Scope(_)), _)
            )
        })
        || checked.workers.iter().any(|w| {
            !w.workers.is_empty()
                || w.blocks
                    .iter()
                    .any(|b| matches!(b.end, Some(crate::check::Terminator::Panic(_))))
        })
    {
        return None;
    }
    if project.direct(0, "airr_checks").is_some() {
        return None;
    }
    let main = file.functions.iter().find(|f| f.name == "main")?;
    // The entire call graph must agree on the callback ABI. Keep an ordinary
    // Fn signature when every possible coefficient is infallible.
    [false, true]
        .into_iter()
        .find_map(|fallible_callbacks| emit_program(project, checked, main, fallible_callbacks))
}

fn emit_program<'p, 'a>(
    project: &'p Project<'a>,
    checked: &'p Checked,
    main: &'p Function<'a>,
    fallible_callbacks: bool,
) -> Option<super::Source> {
    let mut program = Program {
        project,
        checked,
        fallible_callbacks,
        checks: Checks::default(),
        definitions: BTreeMap::new(),
        active: HashSet::new(),
        fallible: HashMap::new(),
    };
    let fails = program.function(main, None)?;
    let mut rust: String = program.definitions.into_values().collect();
    program.checks.emit(&mut rust, &project.modules[0].artifact_source);
    Some(super::Source {
        name: "main".into(),
        rust,
        #[cfg(feature = "compiler")]
        standalone: false,
        shared_impls: vec![],
        fallible: fails,
    })
}

impl<'p, 'a> Program<'p, 'a> {
    fn comment(&self, pos: Position) -> String {
        self.project.source_comment(0, pos)
    }
    fn sites(&self, pos: Position) -> impl Iterator<Item = (&Checked, &crate::check::SourceSite)> {
        self.checked
            .frames()
            .filter_map(move |f| Some((f, f.sites.get(&(0, pos.line, pos.column))?.as_ref()?)))
    }

    fn target(&self, pos: Position) -> Option<Target> {
        let mut items = self.sites(pos).map(|(_, s)| s.target.clone());
        let target = items.next()??;
        items.all(|t| t.as_ref() == Some(&target)).then_some(target)
    }

    fn result(&self, pos: Position) -> Option<Ty> {
        let mut types = self.sites(pos).map(|(f, s)| &f.steps[s.value].ty);
        let ty = types.next()?;
        types.all(|t| t == ty).then(|| ty.clone())
    }

    fn storage(ty: &Ty) -> Storage {
        match ty {
            Ty::Vector(_) => Storage::Vector,
            Ty::Closure(_) => Storage::Callback,
            Ty::Struct(s) if s.is_thread_scope() => Storage::Scope,
            Ty::Struct(s) if s.is_scoped_handle() => Storage::Handle,
            ty if super::option_item(ty)
                .is_some_and(|t| matches!(t,Ty::Struct(s) if s.is_scoped_handle())) =>
            {
                Storage::OptionalHandle
            }
            _ => Storage::Value,
        }
    }

    fn calls(&self, pos: Position) -> impl Iterator<Item = (Vec<&Ty>, &Ty)> {
        self.checked.frames().flat_map(move |f| {
            f.native_calls
                .iter()
                .filter(move |c| c.module == 0 && c.definition == pos)
                .map(move |c| {
                    (
                        c.inputs.iter().map(|&id| &f.steps[id].ty).collect(),
                        &f.steps[c.output].ty,
                    )
                })
        })
    }

    fn plain_type(&self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::I64 | Ty::Usize | Ty::F64 | Ty::Bool | Ty::Null => {
                super::super::host::rust_type(ty)
            }
            Ty::Struct(record)
                if record.0.module == self.project.modules[0].identity
                    && record.0.arguments.is_empty()
                    && record
                        .0
                        .fields
                        .iter()
                        .all(|f| matches!(f.ty, Ty::I64 | Ty::Usize | Ty::F64 | Ty::Bool)) =>
            {
                Some(ident(&record.0.name)?.into())
            }
            _ => None,
        }
    }

    fn callback(&self, ty: &Ty) -> Option<(Vec<String>, String)> {
        let Ty::Closure(c) = ty else {
            return None;
        };
        if !c.0.captures.is_empty() || c.0.module != self.project.modules[0].identity {
            return None;
        }
        let pos = match &c.0.code {
            Code::Named(n) => {
                let (Item::Function(0, i), _) = self.project.direct(0, n)? else {
                    return None;
                };
                self.project.modules[0].file.functions[i].pos
            }
            Code::Lambda(_, line, column) => Position {
                line: *line,
                column: *column,
            },
            _ => return None,
        };
        let mut signatures = self.calls(pos).map(|(inputs, out)| {
            Some((
                inputs
                    .into_iter()
                    .map(|t| self.plain_type(t))
                    .collect::<Option<Vec<_>>>()?,
                self.plain_type(out)?,
            ))
        });
        let signature = signatures.next()??;
        signatures
            .all(|s| s.as_ref() == Some(&signature))
            .then_some(signature)
    }

    fn parameter(&self, p: &Parameter<'_>, ty: &Ty, scoped: bool) -> Option<(String, Storage)> {
        let life = if scoped { "'scope " } else { "" };
        Some(match Self::storage(ty) {
            Storage::Callback => {
                let (args, ret) = self.callback(ty)?;
                let ret = if self.fallible_callbacks {
                    format!("Result<{ret}, airr_checks::Error>")
                } else {
                    ret
                };
                (
                    format!(
                        "impl Fn({}) -> {ret} + Copy + Send + Sync{}",
                        args.join(", "),
                        if scoped { " + 'scope" } else { "" }
                    ),
                    Storage::Callback,
                )
            }
            Storage::Scope => (
                "&'scope std::thread::Scope<'scope, 'env>".into(),
                Storage::Scope,
            ),
            Storage::Vector => {
                let elem = self.plain_type(&ty.vector_element()?)?;
                if p.mutable {
                    (format!("&{life}mut [{elem}]"), Storage::SliceMut)
                } else if p.reference {
                    (format!("&{life}[{elem}]"), Storage::Slice)
                } else {
                    return None;
                }
            }
            Storage::Value if !p.mutable && !p.reference => (self.plain_type(ty)?, Storage::Value),
            _ => return None,
        })
    }

    fn signature(&self, f: &Function<'_>) -> Option<(Vec<(String, Storage)>, String, bool)> {
        let mut signatures = self.calls(f.pos).map(|(args, out)| {
            if args.len() != f.parameters.len() {
                return None;
            }
            let scoped = args.iter().any(|t| Self::storage(t) == Storage::Scope);
            let inputs = f
                .parameters
                .iter()
                .zip(args)
                .map(|(p, t)| self.parameter(p, t, scoped))
                .collect::<Option<_>>()?;
            let result = match Self::storage(out) {
                Storage::OptionalHandle if scoped => {
                    let Ty::Struct(h) = super::option_item(out)? else {
                        return None;
                    };
                    format!(
                        "Option<std::thread::ScopedJoinHandle<'scope, Result<{}, airr_checks::Error>>>",
                        self.plain_type(&h.0.arguments[0])?
                    )
                }
                Storage::Value => self.plain_type(out)?,
                _ => return None,
            };
            Some((inputs, result, scoped))
        });
        let signature = signatures.next()??;
        signatures
            .all(|s| s.as_ref() == Some(&signature))
            .then_some(signature)
    }

    fn record(&mut self, i: usize) -> Option<()> {
        let s = &self.project.modules[0].file.structs[i];
        if !s.parameters.is_empty() || !s.positional {
            return None;
        }
        if self.definitions.contains_key(&key(s.pos)) {
            return Some(());
        }
        let fields = s
            .fields
            .iter()
            .map(|(_, t, _)| {
                let ty = self.project.resolve_type(0, t, s.pos, None).ok()?;
                matches!(ty, Ty::I64 | Ty::Usize | Ty::F64 | Ty::Bool)
                    .then(|| self.plain_type(&ty))
                    .flatten()
            })
            .collect::<Option<Vec<_>>>()?;
        let name = ident(s.name)?;
        self.definitions.insert(
            key(s.pos),
            format!(
                "{}\n#[derive(Clone, Copy)]\nstruct {name}({});\n\n",
                self.comment(s.pos),
                fields.join(", ")
            ),
        );
        Some(())
    }

    fn function(
        &mut self,
        f: &'p Function<'a>,
        implementation: Option<(&str, &str)>,
    ) -> Option<bool> {
        if let Some(&known) = self.fallible.get(&key(f.pos)) {
            return Some(known);
        }
        if f.is_async || f.raises.is_some() || f.infer_raises || !self.active.insert(key(f.pos)) {
            return None;
        }
        let (params, ret, scoped) = self.signature(f)?;
        let mut scope = Scope::new();
        let mut args = vec![];
        let mut writes = HashMap::new();
        inventory(&f.body, &mut HashMap::new(), &mut writes);
        for (p, (ty, storage)) in f.parameters.iter().zip(params) {
            let name = if p.name == "self" && implementation.is_some() {
                "self"
            } else {
                ident(p.name)?
            };
            let mutable = if writes.contains_key(name) && storage == Storage::Value {
                "mut "
            } else {
                ""
            };
            scope.insert(name.into(), Value::with(name, storage));
            args.push(if name == "self" {
                format!("{mutable}self")
            } else {
                format!("{mutable}{name}: {ty}")
            });
        }
        let mut fail = false;
        let body = self.block(&f.body, &mut scope, &mut fail, true)?;
        if matches!(body.storage, Storage::OptionalHandle)
            != ret.starts_with("Option<std::thread::ScopedJoinHandle")
            || scope
                .values()
                .any(|v| matches!(v.storage, Storage::Handle | Storage::OptionalHandle))
        {
            return None;
        }
        let ty = if fail {
            format!("Result<{ret}, airr_checks::Error>")
        } else {
            ret.clone()
        };
        let body = if fail { wrap_tail(body) } else { body.text };
        let name = ident(f.name)?;
        let generics = if scoped { "<'scope, 'env: 'scope>" } else { "" };
        let signature = format!("fn {name}{generics}({}) -> {ty}", args.join(", "));
        let signature = if signature.len() > 96 {
            format!(
                "fn {name}{generics}(\n    {},\n) -> {ty}",
                args.join(",\n    ")
            )
        } else {
            signature
        };
        let code = if let Some((header, receiver)) = implementation {
            let output = if header.starts_with("From<") {
                String::new()
            } else {
                format!("    type Output = {ty};\n")
            };
            format!(
                "impl {header} for {receiver} {{\n{output}    {signature} {{\n{}    }}\n}}",
                indent(&indent(&body))
            )
        } else {
            let vis = if name == "main" { "pub(super) " } else { "" };
            format!("{vis}{signature} {{\n{}}}", indent(&body))
        };
        self.definitions
            .insert(key(f.pos), format!("{}\n{code}\n\n", self.comment(f.pos)));
        self.fallible.insert(key(f.pos), fail);
        self.active.remove(&key(f.pos));
        Some(fail)
    }
}

// The tail starts after the last statement's source comment.
struct Body {
    text: String,
    tail: usize,
    storage: Storage,
}
fn wrap_tail(mut b: Body) -> String {
    let tail = b.text.split_off(b.tail);
    let tail = tail.trim_end();
    if tail.starts_with("std::thread::scope(")
        && let Some(call) = tail.strip_suffix('?')
    {
        writeln!(b.text, "{call}").unwrap();
        return b.text;
    }
    writeln!(b.text, "Ok({tail})").unwrap();
    b.text
}

impl<'p, 'a> Program<'p, 'a> {
    fn block(
        &mut self,
        body: &'p [Statement<'a>],
        scope: &mut Scope,
        fail: &mut bool,
        tail: bool,
    ) -> Option<Body> {
        let mut text = String::new();
        let mut last = 0;
        let mut storage = Storage::Value;
        for (i, s) in body.iter().enumerate() {
            if s.reference || !s.destination.is_empty() {
                return None;
            }
            let end = tail && i + 1 == body.len();
            writeln!(text, "{}", self.comment(s.position()?)).ok()?;
            last = text.len();
            let value = self.expression(&s.expression, scope, fail)?;
            if let Some((name, _)) = s.binding {
                let name = ident(name)?;
                if matches!(
                    value.storage,
                    Storage::Iterator(_)
                        | Storage::EnumeratedMut
                        | Storage::Chunks { .. }
                        | Storage::Array(_)
                        | Storage::Split
                        | Storage::SliceMut
                        | Storage::Slice
                        | Storage::ElementMut
                ) {
                    return None;
                }
                if let Some(old) = scope.get(name) {
                    if !matches!(old.storage, Storage::Value | Storage::ElementMut) {
                        return None;
                    }
                    writeln!(text, "{} = {};", old.code, value.code).ok()?;
                } else {
                    if value.storage == Storage::Vector
                        && scope.values().any(|v| v.code == value.code)
                    {
                        return None;
                    }
                    let mut writes = HashMap::new();
                    inventory(&body[i + 1..], &mut HashMap::new(), &mut writes);
                    // A Vec passed to a mutable parameter is reborrowed.
                    let mutable = if s.binding_kind != crate::parser::BindingKind::Let
                        && (writes.contains_key(name) || value.storage == Storage::Vector)
                    {
                        "mut "
                    } else {
                        ""
                    };
                    scope.insert(name.into(), Value::with(name, value.storage));
                    writeln!(text, "let {mutable}{name} = {};", value.code).ok()?;
                }
                if end {
                    return None;
                }
            } else if let Some(pat) = &s.pattern {
                let prefix = match (&pat.constructor, &value.storage) {
                    (Some(n), Storage::Value)
                        if matches!(self.project.direct(0, n), Some((Item::Struct(0, _), _))) =>
                    {
                        ident(n)?
                    }
                    (None, Storage::Split) if pat.fields.len() == 2 => "",
                    _ => return None,
                };
                let mut names = vec![];
                for &(n, _, by_ref) in &pat.fields {
                    if by_ref != (value.storage == Storage::Split) {
                        return None;
                    }
                    names.push(if n == "_" { "_" } else { ident(n)? });
                    if n != "_" {
                        if scope.contains_key(n) {
                            return None;
                        }
                        scope.insert(
                            n.into(),
                            Value::with(
                                n,
                                if by_ref {
                                    Storage::SliceMut
                                } else {
                                    Storage::Value
                                },
                            ),
                        );
                    }
                }
                writeln!(text, "let {prefix}({}) = {};", names.join(", "), value.code).ok()?;
                if end {
                    return None;
                }
            } else {
                if matches!(value.storage, Storage::Handle | Storage::OptionalHandle) && !end {
                    return None;
                }
                storage = value.storage;
                writeln!(text, "{}{}", value.code, if end { "" } else { ";" }).ok()?;
            }
        }
        if body.is_empty() && tail {
            text.push_str("()\n");
        }
        Some(Body {
            text,
            tail: last,
            storage,
        })
    }
}
