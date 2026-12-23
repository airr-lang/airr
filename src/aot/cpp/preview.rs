//! Resolve a declaration by namespace as well as name. Two modules may
//! expose the same function name, even in the same translation unit.
use super::{Generated, Project, layout::Group};
use crate::diagnostic::Position;
use serde_json::{Value, json};
use std::{collections::HashMap, path::Path};

#[derive(Default)]
pub(super) struct Origins(HashMap<String, HashMap<String, (usize, Position)>>);

impl Origins {
    pub(super) fn collect(project: &Project<'_>, groups: &[Group<'_>]) -> Self {
        let mut origins = Self::default();
        if project.cfg.editor {
            for group in groups {
                let module = &project.modules[group.module];
                for entry in &group.entries {
                    let f = &project.modules[entry.owner].file.functions[entry.index];
                    let scope = if f.extern_c { "" } else { &group.namespace };
                    let pos = module
                        .file
                        .imports
                        .iter()
                        .find(|i| i.public && i.alias == entry.name)
                        .map_or(f.pos, |i| i.pos);
                    origins
                        .0
                        .entry(scope.to_owned())
                        .or_default()
                        .insert(entry.name.to_owned(), (group.module, pos));
                }
            }
        }
        origins
    }

    fn file(&self, project: &Project<'_>, source: &str, sites: &[(usize, usize, usize)]) -> Value {
        let mut mappings: Vec<_> = sites.iter().map(|s| json!(s)).collect();
        let mut scope = "";
        for (i, line) in source.lines().enumerate() {
            if let Some(name) = line
                .strip_prefix("namespace ")
                .and_then(|l| l.strip_suffix(" {"))
            {
                if name != "airr" {
                    scope = name;
                }
            } else if line.starts_with("} // namespace ") {
                scope = "";
            } else if !line.starts_with(char::is_whitespace)
                && let Some((prefix, _)) = line.split_once('(')
                && let Some(name) = prefix.split_whitespace().last()
                && let Some(&(id, pos)) = self.0.get(scope).and_then(|items| items.get(name))
            {
                let file = &project.modules[id].source;
                let mut point = vec![json!(i + 1), json!(pos.line), json!(pos.column)];
                if file != &project.modules[0].source {
                    point.push(json!(file.as_ref()));
                }
                mappings.push(Value::Array(point));
            }
        }
        mappings.sort_by_key(|point| point[0].as_u64());
        json!({"source": source, "mappings": mappings})
    }
}

impl Generated {
    pub(in crate::aot) fn preview(
        &self,
        project: &Project<'_>,
        output: &Path,
    ) -> Result<Value, String> {
        let mut files = json!({"cpp": self.origins.file(project, &self.source, &self.mappings)});
        let prefix = format!("{}.", output.file_stem().unwrap().to_string_lossy());
        for (path, source) in &self.files {
            let suffix = path
                .file_name()
                .and_then(|s| s.to_str())
                .and_then(|s| s.strip_prefix(&prefix))
                .ok_or("invalid C++ output filename")?;
            files[suffix] = self.origins.file(project, source, &[]);
        }
        Ok(json!({"files":files,"output":output}))
    }
}
