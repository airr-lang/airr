//! Select reachable public spellings before emitting any bodies. The same
//! selection drives the combined translation unit and the split build.
use super::{Item, Project, names};
use crate::diagnostic::Diagnostic;
use std::{collections::HashMap, path::Path};

#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[cfg_attr(
    feature = "lsp",
    derive(serde::Deserialize),
    serde(rename_all = "kebab-case")
)]
pub(in crate::aot) enum Layout {
    #[default]
    Headers,
    Single,
    #[cfg_attr(not(feature = "cpp"), allow(dead_code))]
    SingleHeaders,
    Split,
}

pub(super) struct Entry<'a> {
    pub name: &'a str,
    pub owner: usize,
    pub index: usize,
}

pub(super) struct Group<'a> {
    #[cfg(feature = "lsp")]
    pub module: usize,
    pub path: String,
    pub namespace: String,
    pub entries: Vec<Entry<'a>>,
}

fn crate_name(project: &Project<'_>) -> String {
    let root = &project.modules[0];
    if let Some(name) = root.file.declared_name.or(root.package_name.as_deref()) {
        return name.replace('-', "_");
    }
    // A manifest-free src/lib.airr still has a crate directory. Loose
    // scripts have no implicit namespace derived from their output path.
    let path = Path::new(&*root.source);
    if path.ends_with("src/lib.airr")
        && let Ok(path) = std::path::absolute(path)
        && let Some(name) = path
            .ancestors()
            .nth(2)
            .and_then(Path::file_name)
            .and_then(|n| n.to_str())
    {
        let name = name.replace('-', "_");
        if names::check(&name).is_ok() {
            return name;
        }
    }
    String::new()
}

pub(super) fn groups<'a>(
    project: &'a Project<'_>,
    layout: Layout,
    entry: Option<&str>,
) -> Result<Vec<Group<'a>>, String> {
    let nested = layout != Layout::Headers;
    let root = if nested {
        crate_name(project)
    } else {
        String::new()
    };
    let mut groups = Vec::new();
    let mut c_symbols = HashMap::new();
    let mut pending = vec![(0, String::new(), Vec::new())];
    let selected = entry.map(|name| {
        let name = if nested {
            name.strip_prefix("crate::")
                .or_else(|| {
                    name.strip_prefix(&root)?
                        .strip_prefix("::")
                        .filter(|_| !root.is_empty() && project.direct(0, &root).is_none())
                })
                .unwrap_or(name)
        } else {
            name
        };
        name.rsplit_once("::").unwrap_or(("", name))
    });
    while let Some((id, path, mut parents)) = pending.pop() {
        let module = &project.modules[id];
        if nested {
            if parents.contains(&id) {
                return Err(format!("AbiError  cyclic public module at {path}"));
            }
            parents.push(id);
            for (name, child) in project.public_modules(id).into_iter().rev() {
                let next = if path.is_empty() {
                    name.to_owned()
                } else {
                    format!("{path}::{name}")
                };
                if selected.is_none_or(|(prefix, _)| {
                    prefix == next
                        || prefix
                            .strip_prefix(&next)
                            .is_some_and(|s| s.starts_with("::"))
                }) {
                    pending.push((child, next, parents.clone()));
                }
            }
        }
        if selected.is_some_and(|(prefix, _)| prefix != path) {
            continue;
        }
        let namespace = match (root.is_empty(), path.is_empty()) {
            (true, _) => path.clone(),
            (_, true) => root.clone(),
            _ => format!("{root}::{path}"),
        };
        let mut entries = Vec::new();
        let functions = module
            .file
            .functions
            .iter()
            .filter(|f| f.is_module_export())
            .map(|f| f.name);
        let aliases = module
            .file
            .imports
            .iter()
            .filter(|i| i.public)
            .map(|i| i.alias);
        let mut seen = std::collections::HashSet::new();
        for name in functions.chain(aliases) {
            if name == "main"
                || selected.is_some_and(|(_, item)| item != name)
                || !seen.insert(name)
            {
                continue;
            }
            let Some((Item::Function(owner, index), true)) = project.direct(id, name) else {
                continue;
            };
            let origin = &project.modules[owner];
            let f = &origin.file.functions[index];
            if !f.is_module_export() {
                continue;
            }
            let error = |why: String| {
                let (pos, source) = module
                    .file
                    .imports
                    .iter()
                    .find(|i| i.public && i.alias == name)
                    .map_or((f.pos, &origin.source), |i| (i.pos, &module.source));
                Diagnostic::new("AbiError", pos, why).at(source)
            };
            names::check(name).map_err(error)?;
            if f.extern_c
                && let Some(previous) = c_symbols.insert(name, (owner, index))
            {
                if previous == (owner, index) {
                    continue;
                }
                return Err(error(format!("duplicate C symbol {name} across modules")));
            }
            entries.push(Entry { name, owner, index });
        }
        if entries.is_empty() {
            continue;
        }
        for part in std::iter::once(root.as_str())
            .chain(path.split("::"))
            .filter(|p| !p.is_empty())
        {
            names::check(part)
                .map_err(|why| format!("AbiError  invalid C++ namespace {namespace}: {why}"))?;
        }
        // C symbols must stay at global scope, even when declared in a child.
        if !namespace.is_empty() {
            entries.sort_by_key(|e| !project.modules[e.owner].file.functions[e.index].extern_c);
        }
        groups.push(Group {
            #[cfg(feature = "lsp")]
            module: id,
            path,
            namespace,
            entries,
        });
    }
    if let Some(name) = entry
        && groups.is_empty()
    {
        return Err(format!("AbiError  expected a public function named {name}"));
    }
    for group in &groups {
        let top = group.namespace.split("::").next().unwrap();
        if top.is_empty()
            && let Some(entry) = group.entries.iter().find(|e| {
                c_symbols.contains_key(e.name)
                    && !project.modules[e.owner].file.functions[e.index].extern_c
            })
        {
            return Err(format!(
                "AbiError  C symbol {} conflicts with a global C++ function",
                entry.name
            ));
        }
        if !top.is_empty()
            && c_symbols.contains_key(top)
            && group
                .entries
                .iter()
                .any(|e| !project.modules[e.owner].file.functions[e.index].extern_c)
        {
            return Err(format!(
                "AbiError  C symbol {top} conflicts with C++ namespace {top}"
            ));
        }
    }
    Ok(groups)
}
