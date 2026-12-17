use super::{Document, Index};
use crate::{
    cfg::Cfg,
    parser::{self, Kind},
};
use std::collections::BTreeMap;

#[derive(Default)]
pub(crate) struct Imports<'a> {
    pub(crate) names: BTreeMap<&'a str, Vec<&'a str>>,
    pub(crate) group: Option<Vec<&'a str>>,
}

// Parse individual imports so a trailing dot in the script cannot hide them.
pub(crate) fn imports<'a>(text: &'a str, index: &Index, cursor: usize) -> Imports<'a> {
    let mut result = Imports::default();
    for (i, token) in index.tokens.iter().enumerate() {
        if &text[token.range.clone()] != "use" {
            continue;
        }
        let rest = &index.tokens[i + 1..];
        let header = rest
            .iter()
            .take_while(|t| t.pos.line == token.pos.line && &text[t.range.clone()] != ";");
        let mut end = header.clone().last().unwrap_or(token).range.end;
        if let Some(open) = header.clone().find(|t| &text[t.range.clone()] == "{") {
            let close = rest.iter().find(|t| &text[t.range.clone()] == "}");
            if cursor >= open.range.end && close.is_none_or(|t| cursor <= t.range.start) {
                result.group = Some(
                    header
                        .take_while(|t| t.range.start < open.range.start)
                        .filter(|t| t.kind == Kind::Name)
                        .map(|t| &text[t.range.clone()])
                        .collect(),
                );
                break;
            }
            let Some(close) = close else { continue };
            end = close.range.end;
        }
        let line = &text[token.range.start..end];
        if let Ok(file) = parser::parse_from_line(line, 1, &Cfg::editor(), false) {
            for import in file.imports {
                if import.alias != "*" {
                    result.names.insert(import.alias, import.path);
                }
            }
        }
    }
    result
}

pub(crate) fn simple_type<'a>(doc: &'a Document, index: &Index, binding: usize) -> &'a str {
    let word = |i| {
        index
            .tokens
            .get(i)
            .map(|t: &parser::TokenSpan| &doc.text[t.range.clone()])
            .unwrap_or("")
    };
    match (word(binding + 1), word(binding + 2)) {
        (":", ty) => ty,
        (":=", "true" | "false") => "bool",
        (":=", _) => match index.tokens.get(binding + 2).map(|t| t.kind) {
            Some(Kind::Text) => "String",
            Some(Kind::Number) if word(binding + 2).contains(['.', 'e', 'E']) => "f64",
            Some(Kind::Number) => "i64",
            _ if matches!(word(binding + 2), "s" | "f") && word(binding + 3).starts_with('"') => {
                "String"
            }
            _ => word(binding + 2),
        },
        _ => "",
    }
}
