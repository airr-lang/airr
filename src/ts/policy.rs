//! Declarative binding constraints. Only imported adapters can define export
//! groups. The root manifest explicitly selects the functions in each group.
use super::{Diagnostic, Instruction, Position, Target, bindings, exports};
use crate::{
    modules::{FunctionId, Item, Project},
    parser::{Expr, SourceFile},
};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[derive(Default, PartialEq, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(super) struct Profile {
    #[serde(skip)]
    source: Option<PathBuf>,
    pub object: Option<String>,
    host_only: bool,
    pub direct_return: bool,
    pub implementation_prefix: Option<String>,
    call_prefix: Option<String>,
    at_entry: Vec<String>,
    outside: Vec<String>,
}

#[derive(Clone)]
pub(crate) enum Placement {
    Entry {
        group: String,
        prefix: Option<String>,
    },
    Outside(String),
}

impl Target {
    fn placement(&self) -> Option<&Placement> {
        match self {
            Self::Binding { placement, .. } => placement.as_deref(),
            _ => None,
        }
    }
}

#[derive(Default)]
pub(crate) struct Exports {
    profiles: BTreeMap<String, Profile>,
    selected: BTreeMap<String, String>,
    constrained: bool,
}

impl Exports {
    pub(super) fn register(
        &mut self,
        api: &Path,
        file: &SourceFile<'_>,
        spec: &toml::Value,
    ) -> Result<BTreeMap<String, Placement>, String> {
        let mut rules = BTreeMap::new();
        let Some(groups) = spec.get("exports") else {
            return Ok(rules);
        };
        let groups: BTreeMap<String, Profile> = groups
            .clone()
            .try_into()
            .map_err(|e| format!("invalid exports: {e}"))?;
        for (group, mut profile) in groups {
            if !exports::identifier(&group)
                || matches!(group.as_str(), "bindings" | "object_parameters")
            {
                return Err(format!("invalid export group {group}"));
            }
            for name in [
                &profile.object,
                &profile.implementation_prefix,
                &profile.call_prefix,
            ]
            .into_iter()
            .flatten()
            {
                if !exports::identifier(name) {
                    return Err(format!("invalid identifier {name} in exports.{group}"));
                }
            }
            let mut add = |name: &str, key: &str, rule| {
                if !file.functions.iter().any(|f| f.name == name) {
                    return Err(format!("unknown function in exports.{group}.{key}: {name}"));
                }
                if rules.insert(name.to_owned(), rule).is_some() {
                    return Err(format!("duplicate placement constraint for {name}"));
                }
                Ok(())
            };
            for name in &profile.at_entry {
                add(
                    name,
                    "at_entry",
                    Placement::Entry {
                        group: group.clone(),
                        prefix: profile.call_prefix.clone(),
                    },
                )?;
            }
            for name in &profile.outside {
                add(name, "outside", Placement::Outside(group.clone()))?;
            }
            // Re-exports may reach the same API more than once. Two adapters
            // must never grant each other access via a shared group name.
            profile.source = Some(api.to_owned());
            self.constrained |= profile.host_only || !rules.is_empty();
            if let Some(previous) = self.profiles.get(&group) {
                if previous != &profile {
                    return Err(format!("conflicting export group ts.{group}"));
                }
            } else {
                self.profiles.insert(group, profile);
            }
        }
        Ok(rules)
    }

    pub(crate) fn select(&mut self, dir: &Path, ts: &toml::Value) -> Result<(), Diagnostic> {
        let bad = |message| {
            Diagnostic::new("PackageError", Position::START, message)
                .in_file(&dir.join("AirR.toml").to_string_lossy())
        };
        let table = ts
            .as_table()
            .ok_or_else(|| bad("expected a ts table".to_string()))?;
        for group in table.keys().filter(|s| *s != "bindings") {
            if group == "object_parameters" {
                self.profiles.insert(
                    group.clone(),
                    Profile {
                        object: Some("options".into()),
                        ..Default::default()
                    },
                );
            }
            for name in bindings::names(dir, ts, group)? {
                if let Some(other) = self.selected.insert(name.clone(), group.clone()) {
                    return Err(bad(format!(
                        "{name} belongs to both ts.{group} and ts.{other}"
                    )));
                }
            }
        }
        Ok(())
    }

    pub(super) fn profile(&self, name: &str) -> Option<&Profile> {
        self.profiles.get(self.selected.get(name)?)
    }

    pub(super) fn check_names(&self, file: &SourceFile<'_>) -> Result<(), Diagnostic> {
        // A script in the same project may not import the library's adapters.
        // Require the selected groups only when publishing the library.
        for group in self.selected.values() {
            if !self.profiles.contains_key(group) {
                return Err(Diagnostic::new(
                    "PackageError",
                    Position::START,
                    format!("no imported binding defines ts.{group}"),
                ));
            }
        }
        for (name, group) in &self.selected {
            if !file
                .functions
                .iter()
                .any(|f| f.name == name && f.is_module_export())
            {
                return Err(Diagnostic::new(
                    "PackageError",
                    Position::START,
                    format!("ts.{group} expects a public entry function, found {name}"),
                ));
            }
        }
        Ok(())
    }

    pub(crate) fn has_constraints(&self) -> bool {
        self.constrained
    }
}

pub(crate) fn validate(
    project: &Project<'_>,
    definition: FunctionId,
    module: usize,
    pos: Position,
    mut frames: impl Iterator<Item = Option<FunctionId>>,
    block: usize,
    local: impl Fn(&str) -> bool,
) -> Result<(), Diagnostic> {
    let (_, f) = project.function(definition);
    let fail = |group: &str, why: &str| {
        Diagnostic::new(
            "BindingError",
            pos,
            format!("{} (ts.{group}): {why}", f.name),
        )
        .in_file(&project.modules[module].source)
    };
    let exports = &project.ts_exports;
    let group_of = |id| {
        let FunctionId::Free(0, i) = id else {
            return None;
        };
        exports
            .selected
            .get(project.modules[0].file.functions[i].name)
    };
    if let Some(group) = group_of(definition)
        && exports.profiles.get(group).is_some_and(|p| p.host_only)
    {
        return Err(fail(group, "only the host can call this entry"));
    }
    let Some((Expr::TsCall { target, .. }, _)) = f.body.first().and_then(|s| s.expression.first())
    else {
        return Ok(());
    };
    match target.placement() {
        None => (),
        Some(Placement::Outside(group)) => {
            if frames.flatten().any(|id| group_of(id) == Some(group)) {
                return Err(fail(group, "call forbidden while this entry is active"));
            }
        }
        Some(Placement::Entry { group, .. }) => {
            let Some(Some(caller)) = frames.next() else {
                return Err(fail(group, "expected a direct call in a public entry"));
            };
            let (_, function) = project.function(caller);
            if group_of(caller) != Some(group)
                || !function.is_module_export()
                || frames.next().is_some()
                || module != 0
            {
                return Err(fail(group, "expected a direct call in a public entry"));
            }
            // Check the resolved item again to exclude indirect calls via
            // local variables, while allowing renamed imports and re-exports.
            let direct = function.body.iter().any(|statement| {
                let Some((Expr::Call { name, .. }, at)) = statement.expression.last() else {
                    return false;
                };
                *at == pos
                    && !local(name)
                    && matches!(project.resolve_item(module, name, pos, None),
                    Ok(Some(Item::Function(m, i))) if definition == FunctionId::Free(m, i))
            });
            if !direct || block != 0 {
                return Err(fail(
                    group,
                    "bind the result at the top level before branches, loops or early returns",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn at_entry(instruction: &Instruction) -> bool {
    matches!(instruction, Instruction::TsCall(call, _)
        if matches!(call.target.placement(), Some(Placement::Entry { .. })))
}
