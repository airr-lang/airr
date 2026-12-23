//! Build a read-only index while the checked project is still available.
//! Typing in the editor must never run Cargo, user code or a startup script.
mod columns;
use super::{help, table};
use crate::{check::ReplScope, diagnostic::Position, modules::Project, value::Ty};
use airr_lexer::Kind;
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet, HashMap};

type Names = BTreeSet<String>;

#[derive(Clone, Default)]
pub(super) struct Completions {
    names: Names,
    members: BTreeMap<String, Names>,
    fields: BTreeMap<String, Names>,
    types: BTreeMap<String, String>,
    aliases: BTreeMap<String, String>,
    functions: BTreeMap<String, String>,
    pub(super) tables: BTreeMap<String, std::rc::Rc<table::Schema>>,
    frames: Names,
}

pub(crate) const FLOAT_CONSTANTS: &[&str] = &["INFINITY", "NEG_INFINITY", "NAN", "MAX", "MIN"];

pub(crate) const BUILTINS: &[&str] = &[
    "NULL",
    "NaN",
    "Inf",
    "true",
    "false",
    "fn",
    "let",
    "mut",
    "ref",
    "pub",
    "const",
    "if",
    "else",
    "for",
    "in",
    "while",
    "match",
    "return",
    "break",
    "next",
    "use",
    "library",
    "mod",
    "struct",
    "enum",
    "trait",
    "impl",
    "async",
    "move",
    "try",
    "catch",
    "raise",
    "raises",
    "print",
    "println!",
    "format!",
    "assert",
    "debug_assert",
    "assert_eq",
    "assert_ne",
    "length",
    "c",
    "vec!",
    "Vec",
    "Option",
    "Result",
    "Some",
    "None",
    "Ok",
    "Err",
    "String",
    "Null",
    "bool",
    "char",
    "i64",
    "usize",
    "f32",
    "f64",
    "std",
];

// These operations have dedicated checker paths outside normal trait lookup.
const VECTOR_OPS: &[&str] = &[
    "get",
    "get_mut",
    "first",
    "first_mut",
    "last",
    "last_mut",
    "iter_mut",
    "split_at_mut",
    "windows_mut",
];

// An unfinished expression may not have a checked receiver type yet.
pub(crate) fn common_methods(hint: &str) -> Option<impl Iterator<Item = &'static str>> {
    let (ops, methods): (&[&str], &[&str]) = match hint {
        "Vec" | "c" | "vec" | "[" => (
            VECTOR_OPS,
            &[
                "len",
                "is_empty",
                "push",
                "pop",
                "clear",
                "sort",
                "iter",
                "into_iter",
                "clone",
                "to_vec",
            ],
        ),
        "String" => (
            &[],
            &[
                "len",
                "chars",
                "as_str",
                "as_bytes",
                "starts_with",
                "parse",
                "clone",
            ],
        ),
        "i64" | "usize" => (&[], &["wrapping_add", "wrapping_sub", "wrapping_mul"]),
        "f64" => (&[], &["sqrt"]),
        _ => return None,
    };
    Some(ops.iter().chain(methods).copied())
}

fn members(project: &Project<'_>, ty: &Ty) -> Names {
    let mut names = Names::new();
    let extra: &[&str] = match ty {
        Ty::Vector(_) => VECTOR_OPS,
        Ty::String => &["parse"],
        Ty::F64 => &["sqrt"],
        Ty::Future(_) => &["await"],
        _ => &[],
    };
    names.extend(extra.iter().map(|s| s.to_string()));
    names.extend(project.visible_inherent_methods(0, ty).map(str::to_owned));
    for id in project.visible_traits(0, None) {
        let tr = project.trait_decl(id);
        let hints = vec![None; tr.parameters.len()];
        if project
            .matching(id, ty, &hints, Position::START)
            .is_ok_and(|v| !v.is_empty())
        {
            for method in &tr.methods {
                let f = &method.function;
                if f.parameters.first().is_some_and(|p| p.name == "self") {
                    names.insert(f.name.to_owned());
                }
            }
        }
    }
    names
}

impl Completions {
    pub(super) fn capture(
        &self,
        project: &Project<'_>,
        has_binding: impl Fn(&str) -> bool,
        scope: ReplScope,
    ) -> Self {
        let mut index = Self::default();
        let file = &project.modules[0].file;
        let globals = file
            .functions
            .iter()
            .map(|f| f.name)
            .chain(file.constants.iter().map(|c| c.name))
            .chain(file.structs.iter().map(|s| s.name))
            .chain(file.enums.iter().map(|e| e.name))
            .chain(file.traits.iter().map(|t| t.name))
            .chain(file.imports.iter().map(|i| i.alias).filter(|&s| s != "*"))
            .chain(project.prelude_names())
            .chain(project.wildcard_names(0));
        index.names.extend(globals.map(str::to_owned));
        if !file.functions.is_empty() {
            let lines: Vec<_> = project.modules[0].source_text.lines().collect();
            for f in &file.functions {
                index
                    .functions
                    .insert(f.name.into(), help::signature(&lines, f));
            }
        }
        for import in &file.imports {
            let path = import.path.join(".");
            if !path.starts_with("std.python.") && path != "std.python" {
                continue;
            }
            if let Some(module) = path.strip_suffix(".*") {
                if let Some(names) = help::catalog().members.get(module) {
                    for name in names {
                        let key = help::catalog().canonical(&format!("{module}.{name}"));
                        index.aliases.insert(name.clone(), key);
                        index.names.insert(name.clone());
                    }
                }
            } else {
                index
                    .aliases
                    .insert(import.alias.into(), help::catalog().canonical(&path));
            }
        }
        for record in &file.structs {
            index.fields.insert(
                record.name.into(),
                record
                    .fields
                    .iter()
                    .map(|(name, ..)| name.clone())
                    .collect(),
            );
        }
        let mut by_type = HashMap::new();
        for (name, ty) in scope.types {
            if !scope.moved.contains(&name) && has_binding(&name) {
                if let Ty::Struct(record) = &ty {
                    index.fields.insert(
                        name.clone(),
                        record
                            .0
                            .fields
                            .iter()
                            .map(|field| field.name.clone())
                            .collect(),
                    );
                }
                index.types.insert(name.clone(), format!("{ty:?}"));
                if let Some(crate::modules::Item::Struct(owner, i)) = project.nominal_item(&ty) {
                    let module = &project.modules[owner];
                    if !module.owned
                        && module.package_name.as_deref() == Some("airr_dataframe")
                        && matches!(module.file.structs[i].name, "Table" | "Query")
                    {
                        index.frames.insert(name.clone());
                        if let Some(schema) = self.tables.get(&name) {
                            index.tables.insert(name.clone(), schema.clone());
                        }
                    }
                    if module.name.starts_with("std.python.") {
                        index.aliases.insert(
                            name.clone(),
                            format!("{}.{}", module.name, module.file.structs[i].name),
                        );
                    }
                }
                let items = by_type
                    .entry(ty.clone())
                    .or_insert_with(|| members(project, &ty));
                index.names.insert(name.clone());
                index.members.insert(name, items.clone());
            }
        }
        index
    }

    pub(super) fn variables(&self) -> String {
        self.types
            .iter()
            .map(|(name, ty)| match self.tables.get(name) {
                Some(table) => format!("{name}: {ty} ({})\n", table.shape),
                None => format!("{name}: {ty}\n"),
            })
            .collect()
    }

    pub(super) fn is_frame(&self, name: &str) -> bool {
        self.frames.contains(name)
    }

    pub(super) fn remove_frame(&mut self, name: &str) {
        self.names.remove(name);
        self.frames.remove(name);
        self.tables.remove(name);
        self.types.remove(name);
        self.members.remove(name);
        self.fields.remove(name);
    }

    pub(super) fn binding_type(&self, name: &str) -> Result<&str> {
        ensure!(!name.is_empty(), "usage: :type NAME");
        self.types
            .get(name)
            .map(String::as_str)
            .with_context(|| format!("no live binding named {name}"))
    }

    fn key(&self, name: &str) -> String {
        let path = name.replace("::", ".");
        let (first, rest) = path.split_once('.').unwrap_or((&path, ""));
        match self.aliases.get(first) {
            Some(target) if rest.is_empty() => target.clone(),
            Some(target) => help::catalog().canonical(&format!("{target}.{rest}")),
            None => help::catalog().canonical(&path),
        }
    }

    fn public_members(&self, name: &str, offline: bool) -> Option<Names> {
        let mut names = self.members.get(name).cloned();
        let root = name.split('.').next()?;
        if (offline && !self.types.contains_key(root))
            || root == "std"
            || self.aliases.contains_key(root)
        {
            if let Some(items) = help::catalog().members.get(&self.key(name)) {
                names
                    .get_or_insert_with(Names::new)
                    .extend(items.iter().cloned());
            }
        }
        names
    }

    pub(super) fn directory(&self, name: &str) -> Result<String> {
        let items = if name.is_empty() {
            self.names
                .iter()
                .cloned()
                .chain(BUILTINS.iter().map(|s| s.to_string()))
                .collect()
        } else {
            self.public_members(name, true)
                .with_context(|| format!("unknown module or binding {name}"))?
        };
        Ok(format!(
            "{}\n",
            items.into_iter().collect::<Vec<_>>().join("  ")
        ))
    }

    pub(super) fn help(&self, name: &str) -> Result<String> {
        if let Some(signature) = self.functions.get(name) {
            return Ok(format!("{signature}\n"));
        }
        let key = self.key(name);
        let catalog = help::catalog();
        if let Some(signature) = catalog.entries.get(&key) {
            return Ok(format!("{key}\n{signature}\n"));
        }
        self.directory(name)
    }

    pub(super) fn complete(&self, before: &str) -> (usize, Vec<String>) {
        let none = || (before.len(), Vec::new());
        let input = before.trim_start();
        if input.starts_with(':')
            && !input.contains(char::is_whitespace)
            && !input.starts_with("::")
        {
            let commands = [
                ":clear",
                ":deps",
                ":dir",
                ":display",
                ":drop",
                ":exit",
                ":help",
                ":load",
                ":profile",
                ":quit",
                ":reset",
                ":time",
                ":timeit",
                ":toolchain",
                ":type",
                ":vars",
            ];
            return (
                before.len() - input.len(),
                commands
                    .into_iter()
                    .filter(|s| s.starts_with(input))
                    .map(str::to_owned)
                    .collect(),
            );
        }
        let Ok((_, body)) = rust_repl::split_header(before) else {
            return none();
        };
        let Some((tokens, prefix)) = completion_prefix(body) else {
            return none();
        };
        let start = before.len() - prefix.len();
        if before[..start].trim() == ":display" {
            return (
                start,
                ["cols", "reset", "rows", "width"]
                    .into_iter()
                    .filter(|s| s.starts_with(prefix))
                    .map(str::to_owned)
                    .collect(),
            );
        }
        if before[..start].trim() == ":drop" {
            return (
                start,
                self.frames
                    .iter()
                    .filter(|n| n.starts_with(prefix))
                    .cloned()
                    .collect(),
            );
        }
        if before[..start].trim() == ":type" {
            return (
                start,
                self.types
                    .keys()
                    .filter(|n| n.starts_with(prefix))
                    .cloned()
                    .collect(),
            );
        }
        let locals = locals(&tokens);
        let mut candidates = BTreeSet::new();
        let module_members;
        if let [.., (Kind::Name, receiver), (_, "$")] = tokens.as_slice() {
            let key = locals.get(receiver).copied().unwrap_or(receiver);
            if let Some(fields) = self.fields.get(key) {
                candidates.extend(fields.iter().map(String::as_str));
            }
        } else if let [.., (Kind::Name, "f32" | "f64"), (_, "::")] = tokens.as_slice() {
            candidates.extend(FLOAT_CONSTANTS);
        } else if let [.., (Kind::Name, receiver), (_, ".")] = tokens.as_slice() {
            let mut path = receiver.to_string();
            let mut at = tokens.len() - 2;
            while at >= 2 && tokens[at - 1].1 == "." && tokens[at - 2].0 == Kind::Name {
                path = format!("{}.{path}", tokens[at - 2].1);
                at -= 2;
            }
            if path == *receiver {
                let key = locals.get(receiver).copied().unwrap_or(receiver);
                if let Some(fields) = self.fields.get(key) {
                    candidates.extend(fields.iter().map(String::as_str));
                }
            }
            module_members = self.public_members(&path, before.trim_start().starts_with(':'));
            if let Some(items) = &module_members {
                candidates.extend(items.iter().map(String::as_str));
            } else if let Some(&hint) = locals.get(receiver) {
                if let Some(methods) = common_methods(hint) {
                    for method in methods {
                        candidates.insert(method);
                    }
                } else if let Some(items) = self.members.get(hint) {
                    candidates.extend(items.iter().map(String::as_str));
                }
            }
        } else if let [context @ .., (_, ".")] = tokens.as_slice() {
            if let Some(names) = columns::infer(context, |name| {
                if locals.contains_key(name) {
                    return None;
                }
                self.tables.get(name).map(|t| t.names.as_slice())
            }) {
                candidates.extend(names);
            }
        } else if matches!(tokens.last(), Some((_, ".." | "::" | "$"))) {
            return none();
        } else if matches!(before[..start].trim(), ":help" | ":dir") {
            let catalog = help::catalog();
            for key in ["std.python", "std.python.prelude"] {
                if let Some(items) = catalog.members.get(key) {
                    candidates.extend(items.iter().map(String::as_str));
                }
            }
            candidates.extend(self.types.keys().map(String::as_str));
            candidates.extend(self.functions.keys().map(String::as_str));
        } else {
            candidates.extend(self.names.iter().map(String::as_str));
            candidates.extend(BUILTINS);
            candidates.extend(locals.keys().copied());
        }
        (
            start,
            candidates
                .into_iter()
                .filter(|s| s.starts_with(prefix))
                .map(str::to_owned)
                .collect(),
        )
    }
}

// Use the seed lexer even when the last statement is syntactically unfinished.
pub(crate) fn completion_prefix(body: &str) -> Option<(Vec<(Kind, &str)>, &str)> {
    let mut text = body;
    let mut result = Vec::new();
    while !text.is_empty() {
        let (kind, token) = super::syntax::next_token(&mut text);
        match kind {
            Kind::Skip if token.starts_with(['#', '/']) && text.is_empty() => return None,
            Kind::Skip => continue,
            Kind::Symbol if token.starts_with(['"', '\'']) => return None,
            _ => result.push((kind, token)),
        }
    }
    let prefix = match result.last() {
        Some(&(Kind::Name, word)) if body.ends_with(word) => {
            result.pop();
            word
        }
        _ => "",
    };
    Some((result, prefix))
}

fn locals<'a>(tokens: &[(Kind, &'a str)]) -> BTreeMap<&'a str, &'a str> {
    let mut scopes = vec![BTreeMap::new()];
    for (i, &(kind, word)) in tokens.iter().enumerate() {
        match word {
            "{" => scopes.push(BTreeMap::new()),
            "}" if scopes.len() > 1 => {
                scopes.pop();
            }
            _ if kind == Kind::Name && word != "_" => {
                let hint = match &tokens[i + 1..] {
                    [(_, ":="), (Kind::Text, _), ..]
                    | [(_, ":="), (_, "s" | "f"), (Kind::Text, _), ..] => "String",
                    [(_, ":=" | ":"), (_, value), ..] => *value,
                    _ if i > 0
                        && matches!(
                            tokens[i - 1].1,
                            "fn" | "let" | "const" | "struct" | "enum"
                        ) =>
                    {
                        ""
                    }
                    _ => continue,
                };
                scopes.last_mut().unwrap().insert(word, hint);
            }
            _ => {}
        }
    }
    scopes.into_iter().flatten().collect()
}
