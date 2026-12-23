//! Complete the current buffer, including the unfinished expression at the cursor.
use super::{Document, Inputs, Value, json};
use crate::{
    analysis::{
        Index, Workspace,
        bindings::{imports, simple_type},
        traits,
    },
    cfg::Cfg,
    modules::bundled,
    parser::{self, Kind},
    repl::completion::{BUILTINS, FLOAT_CONSTANTS, common_methods, completion_prefix},
};
use std::{collections::BTreeMap, path::Path};

// LSP CompletionItemKind differs from the SymbolKind used by the outline.
#[derive(Clone, Copy)]
enum KindOfItem {
    Method = 2,
    Function = 3,
    Field = 5,
    Variable = 6,
    Interface = 8,
    Module = 9,
    Enum = 13,
    Keyword = 14,
    Constant = 21,
    Struct = 22,
}

use KindOfItem::*;
type Candidates = BTreeMap<String, (KindOfItem, Option<usize>)>;

fn builtin(name: &str) -> KindOfItem {
    match name {
        "print" | "assert" | "debug_assert" | "assert_eq" | "assert_ne" | "length" | "c"
        | "Some" | "Ok" | "Err" => Function,
        "true" | "false" | "Inf" | "NaN" | "NULL" | "None" => Constant,
        "std" => Module,
        "Vec" | "Option" | "Result" | "String" | "Null" | "bool" | "char" | "i64" | "usize"
        | "f32" | "f64" => Struct,
        _ if name.ends_with('!') => Function,
        _ => Keyword,
    }
}

fn standard(path: &[&str], out: &mut Candidates) {
    let ["std", rest @ ..] = path else { return };
    // Include the optional backends available in this compiler. Some of
    // their namespaces live inline, and the JS interface is built in memory.
    #[cfg(feature = "ts")]
    if rest.is_empty() {
        out.insert("js".into(), (Module, None));
    }
    #[cfg(feature = "cpp")]
    if rest.is_empty() {
        out.insert("cpp".into(), (Module, None));
    }
    #[cfg(not(feature = "cpp"))]
    if rest.first() == Some(&"cpp") {
        return;
    }
    #[cfg(feature = "ts")]
    let js;
    let (source, inline): (&str, &[&str]) = match rest {
        #[cfg(feature = "ts")]
        ["js", nested @ ..] => {
            js = crate::ts::js::interface_source();
            (js.as_str(), nested)
        }
        #[cfg(feature = "cpp")]
        ["cpp", nested @ ..] => {
            let Some(source) = bundled::source(Path::new("std/src/cpp.airr")) else {
                return;
            };
            (source, nested)
        }
        _ => {
            let base = if rest.is_empty() {
                "std/src/lib".into()
            } else {
                format!("std/src/{}", rest.join("/"))
            };
            let Some(source) = bundled::source(Path::new(&format!("{base}.airr")))
                .or_else(|| bundled::source(Path::new(&format!("{base}/mod.airr"))))
            else {
                return;
            };
            (source, &[])
        }
    };
    let Ok(file) = parser::parse_from_line(source, 1, &Cfg::editor(), false) else {
        return;
    };
    let mut file = &file;
    for &part in inline {
        let Some(child) = file
            .modules
            .iter()
            .find(|m| m.public && m.name == part)
            .and_then(|m| m.inline.as_ref())
        else {
            return;
        };
        file = child;
    }
    let mut add = |name: &str, kind| {
        if name != "*" {
            out.insert(name.into(), (kind, None));
        }
    };
    for m in file.modules.iter().filter(|m| m.public) {
        add(m.name, Module);
    }
    for f in file.functions.iter().filter(|f| f.public) {
        add(f.name, Function);
    }
    for c in file.constants.iter().filter(|c| c.public) {
        add(c.name, Constant);
    }
    for s in file.structs.iter().filter(|s| s.public) {
        add(s.name, Struct);
    }
    for e in file.enums.iter().filter(|e| e.public) {
        add(e.name, Enum);
    }
    for t in file.traits.iter().filter(|t| t.public) {
        add(t.name, Interface);
    }
    for i in file.imports.iter().filter(|i| i.public) {
        add(i.alias, Function);
    }
}

fn members(
    server: &Workspace,
    doc: &Document,
    index: &Index,
    binding: usize,
    fields_only: bool,
    out: &mut Candidates,
) {
    let ty = simple_type(doc, index, binding);
    if !fields_only {
        if let Some(methods) = common_methods(ty) {
            for name in methods {
                out.insert(name.into(), (Method, None));
            }
        }
        for (name, token) in traits::methods(server, doc, index, binding) {
            out.insert(name, (Method, token));
        }
    }
    for s in &index.symbols {
        if s.kind == "struct"
            && &doc.text[index.tokens[s.name].range.clone()] == ty
            && let Ok(file) =
                parser::parse_from_line(&doc.text[s.span.clone()], 1, &Cfg::editor(), false)
            && let Some(record) = file.structs.first()
        {
            for (field, ..) in &record.fields {
                out.entry(field.clone()).or_insert((Field, None));
            }
        }
    }
}

pub(super) fn items(
    server: &Workspace,
    doc: &Document,
    byte: usize,
    context: &Value,
    inputs: &Inputs<'_>,
) -> Value {
    let line = doc.text[..byte].rsplit(['\r', '\n']).next().unwrap();
    // ':' also starts type annotations and ':='. Trigger only after '::'.
    if context["triggerCharacter"] == ":" && !line.ends_with("::") {
        return json!([]);
    }
    let Some((tokens, prefix)) = completion_prefix(line) else {
        return json!([]);
    };
    if matches!(tokens.last(), Some((_, "..")))
        || matches!(tokens.last(), Some((Kind::Text | Kind::Number, t)) if line.ends_with(t))
    {
        return json!([]);
    }
    let start = byte - prefix.len();
    let index = inputs.cache.index(doc.key, &doc.path, &doc.text, inputs);
    let name = |i: usize| &doc.text[index.tokens[i].range.clone()];
    let locals: BTreeMap<_, _> = index
        .bindings
        .iter()
        .filter(|&&(i, end)| index.tokens[i].range.end <= start && start <= end)
        .map(|&(i, _)| (name(i), i))
        .collect();
    let imports = imports(&doc.text, &index, start);
    let mut out = Candidates::new();
    if let Some(path) = imports.group {
        standard(&path, &mut out);
    } else if let [before @ .., (_, separator @ ("." | "::" | "$"))] = tokens.as_slice() {
        let [rest @ .., (Kind::Name, receiver)] = before else {
            return json!([]);
        };
        let mut rest = rest;
        let mut path = vec![*receiver];
        while let [earlier @ .., (Kind::Name, part), (_, "." | "::")] = rest {
            path.push(*part);
            rest = earlier;
        }
        path.reverse();
        if let Some(&binding) = locals.get(path[0]) {
            if path.len() == 1 && *separator != "::" {
                members(server, doc, &index, binding, *separator == "$", &mut out);
            }
        } else if *separator != "$" {
            if *separator == "::" && path.len() == 1 {
                if matches!(*receiver, "f32" | "f64") {
                    for &name in FLOAT_CONSTANTS {
                        out.insert(name.into(), (Constant, None));
                    }
                }
                for (name, token) in traits::associated(server, doc, &index, receiver) {
                    out.insert(name, (Method, token));
                }
            }
            if let Some(alias) = imports.names.get(path[0]) {
                path.splice(..1, alias.iter().copied());
            }
            standard(&path, &mut out);
        }
    } else {
        for &word in BUILTINS {
            out.insert(word.into(), (builtin(word), None));
        }
        for alias in imports.names.into_keys() {
            out.insert(alias.into(), (Module, None));
        }
        for s in &index.symbols {
            let kind = match s.kind {
                "function" => Function,
                "struct" => Struct,
                "enum" => Enum,
                "constant" => Constant,
                "interface" => Interface,
                "module" if name(s.name - 1) == "mod" => Module,
                _ => continue,
            };
            out.insert(name(s.name).into(), (kind, Some(s.name)));
        }
        for (word, i) in locals {
            out.insert(word.into(), (Variable, Some(i)));
        }
    }
    // Replacing a name in the middle must not leave the old suffix behind.
    let end = index
        .token_at(start)
        .filter(|&i| index.tokens[i].kind == Kind::Name && index.tokens[i].range.start == start)
        .map_or(byte, |i| index.tokens[i].range.end);
    let range = doc.range(&(start..end));
    let mut items = Vec::new();
    for (label, (kind, token)) in out {
        if !label.starts_with(prefix) {
            continue;
        }
        let rank = if matches!(kind, Variable) {
            0
        } else if token.is_some() {
            1
        } else {
            2
        };
        let insert = if doc.text[end..].starts_with('!') {
            label.trim_end_matches('!')
        } else {
            &label
        };
        let mut item = json!({"label":label,"kind":kind as u8,"sortText":format!("{rank}{label}"),
            "textEdit":{"range":range,"newText":insert}});
        if let Some(detail) = token
            .and_then(|i| index.hover_at(i))
            .and_then(|s| s.lines().next())
        {
            item["detail"] = json!(detail);
        }
        items.push(item);
    }
    Value::Array(items)
}
