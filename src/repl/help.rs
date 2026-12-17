//! Read only the bundled, public std.python declarations. This index can
//! answer a first-cell query without creating a project or a Rust session.
use crate::{cfg::Cfg, modules::bundled, parser};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    sync::OnceLock,
};

#[derive(Default)]
pub(super) struct Catalog {
    pub(super) members: BTreeMap<String, BTreeSet<String>>,
    pub(super) entries: BTreeMap<String, String>,
    aliases: BTreeMap<String, String>,
}

pub(super) fn catalog() -> &'static Catalog {
    static CATALOG: OnceLock<Catalog> = OnceLock::new();
    CATALOG.get_or_init(|| {
        let mut catalog = Catalog::default();
        catalog.module("std.python", "std/src/python");
        for &factory in bundled::PATH_FACTORIES {
            let path = "std.python.pathlib.Path";
            catalog
                .members
                .entry(path.into())
                .or_default()
                .insert(factory.into());
            catalog.aliases.insert(
                format!("{path}.{factory}"),
                format!("std.python.pathlib.{factory}"),
            );
        }
        catalog
    })
}

fn append_docs(signature: &mut String, prior: &[&str]) {
    let count = prior
        .iter()
        .rev()
        .take_while(|s| s.trim_start().starts_with("///"))
        .count();
    for doc in &prior[prior.len() - count..] {
        signature.push('\n');
        signature.push_str(doc.trim_start()[3..].trim());
    }
}

pub(super) fn signature(lines: &[&str], function: &parser::Function<'_>) -> String {
    let line = function.pos.line.saturating_sub(1);
    let (prior, rest) = lines.split_at(line.min(lines.len()));
    let Some((&head, tail)) = rest.split_first() else {
        return function.name.to_owned();
    };
    // A previous declaration or the opening of an impl may share this line.
    let column = head
        .char_indices()
        .nth(function.pos.column.saturating_sub(1))
        .map_or(0, |(at, _)| at);
    let start = head[..column].rfind(['}', '{', ';']).map_or(0, |i| i + 1);
    let mut signature = String::new();
    for line in std::iter::once(&head[start..]).chain(tail.iter().copied()) {
        let (part, end) = line
            .split_once('{')
            .map_or((line, false), |(head, _)| (head, true));
        if !signature.is_empty() {
            signature.push(' ');
        }
        signature.push_str(part.trim());
        if end {
            break;
        }
    }
    if start == 0 {
        append_docs(&mut signature, prior);
    }
    signature
}

impl Catalog {
    fn module(&mut self, module: &str, path: &str) {
        let source = bundled::source(Path::new(&format!("{path}.airr")))
            .or_else(|| bundled::source(Path::new(&format!("{path}/mod.airr"))))
            .expect("bundled Python module source");
        let file = parser::parse_from_line(source, 1, &Cfg::default(), false)
            .expect("valid bundled Python module");
        let lines: Vec<_> = source.lines().collect();
        let mut names = BTreeSet::new();
        for m in file.modules.iter().filter(|m| m.public) {
            names.insert(m.name.into());
            self.module(
                &format!("{module}.{}", m.name),
                &format!("{path}/{}", m.name),
            );
        }
        for f in file.functions.iter().filter(|f| f.public) {
            names.insert(f.name.into());
            self.entries
                .insert(format!("{module}.{}", f.name), signature(&lines, f));
        }
        for c in file.constants.iter().filter(|c| c.public) {
            names.insert(c.name.into());
            let mut signature = format!("pub const {}: {}", c.name, c.ty);
            // Show literal values without invoking constant evaluation in a query.
            if let [(parser::Expr::Number { digits, negative }, _)] = c.expression.as_slice() {
                signature.push_str(if *negative { " = -" } else { " = " });
                signature.push_str(digits);
            }
            append_docs(&mut signature, &lines[..c.pos.line.saturating_sub(1)]);
            self.entries
                .insert(format!("{module}.{}", c.name), signature);
        }
        for s in file.structs.iter().filter(|s| s.public) {
            names.insert(s.name.into());
            let owner = format!("{module}.{}", s.name);
            let methods = self.members.entry(owner.clone()).or_default();
            for block in file.inherent.iter().filter(|b| {
                matches!(&b.receiver,
                    parser::TypeName::Named(name) | parser::TypeName::Applied {constructor:name,..}
                        if name == s.name)
            }) {
                for f in block.methods.iter().filter(|f| f.public) {
                    methods.insert(f.name.into());
                    self.entries
                        .insert(format!("{owner}.{}", f.name), signature(&lines, f));
                }
            }
        }
        for tr in file.traits.iter().filter(|tr| tr.public) {
            names.insert(tr.name.into());
            self.entries.insert(
                format!("{module}.{}", tr.name),
                format!("pub trait {}", tr.name),
            );
        }
        for import in file.imports.iter().filter(|i| i.public) {
            if let ["crate", "python", tail @ ..] = import.path.as_slice() {
                names.insert(import.alias.into());
                self.aliases.insert(
                    format!("{module}.{}", import.alias),
                    format!("std.python.{}", tail.join(".")),
                );
            }
        }
        self.members.insert(module.into(), names);
    }

    pub(super) fn canonical(&self, name: &str) -> String {
        let qualified = name == "std" || name.starts_with("std.");
        let mut path = if qualified {
            name.to_owned()
        } else {
            format!("std.python.{name}")
        };
        // Resolve the re-export before the rest of the path, e.g.
        // std.python.prelude.os.path.isfile and the shorthand os.path.isfile.
        let short = path
            .strip_prefix("std.python.prelude.")
            .or_else(|| (!qualified).then_some(name));
        if let Some(short) = short {
            let (first, suffix) = short.split_at(short.find('.').unwrap_or(short.len()));
            if let Some(target) = self.aliases.get(&format!("std.python.prelude.{first}")) {
                path = format!("{target}{suffix}");
            }
        }
        self.aliases.get(&path).cloned().unwrap_or(path)
    }
}

/// Generate the same offline name index for scripts and the REPL worker.
/// Only builds importing pydoc compile the table into their executable.
pub(crate) fn python_docs() -> &'static str {
    static DOCS: OnceLock<String> = OnceLock::new();
    DOCS.get_or_init(build_python_docs)
}

fn build_python_docs() -> String {
    use std::fmt::Write;
    let catalog = catalog();
    let mut entries = BTreeMap::new();
    for (path, members) in &catalog.members {
        let names = members
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>()
            .join(", ");
        entries.insert(path, format!("{path}\n{names}\n"));
    }
    for (path, signature) in &catalog.entries {
        entries.insert(path, format!("{path}\n{signature}\n"));
    }
    for (alias, target) in &catalog.aliases {
        if let Some(doc) = entries.get(target).cloned() {
            entries.insert(alias, doc);
        }
    }
    let mut code = String::from(
        r#"
#[cfg(feature="pydoc")]
pub fn python_doc(name: &str) -> Result<String, String> {
    let path = name.replace("::", ".");
    let key = path.strip_prefix("std.python.").unwrap_or(&path);
    Ok(match key {
"#,
    );
    for (path, doc) in entries {
        let key = path.strip_prefix("std.python.").unwrap_or(path);
        writeln!(code, "        {key:?} => {doc:?},").unwrap();
    }
    code.push_str(
        r#"        _ => return Err(format!("no documentation for {name}")),
    }.to_owned())
}
"#,
    );
    code
}
