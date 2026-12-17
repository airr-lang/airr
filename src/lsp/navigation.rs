use super::{Document, INVALID, Response, Server, Value, file_uri, imported_location, json, path};
use crate::analysis::{
    Imported, Index, Symbol,
    navigation::{airr_file, function_at, site, target},
};
use std::{collections::BTreeMap, path::Path};

fn item(doc: &Document, index: &Index, symbol: Option<&Symbol>) -> Value {
    let uri = file_uri(&doc.path.to_string_lossy());
    if let Some(s) = symbol {
        let selection = &index.tokens[s.name].range;
        json!({"uri":uri,"kind":Document::kind(s),"name":doc.text[selection.clone()],
            "range":doc.range(&s.span),"selectionRange":doc.range(selection)})
    } else {
        // Calls at file scope belong to the script, not to the nearest fn.
        json!({"uri":uri,"kind":2,"name":doc.path.file_name().unwrap_or_default().to_string_lossy(),
            "range":doc.range(&(0..doc.text.len())),"selectionRange":doc.range(&(0..0))})
    }
}

impl Server {
    pub(super) fn change_roots(&mut self, removed: &Value, added: &Value) {
        for (folders, add) in [(removed, false), (added, true)] {
            for entry in folders.as_array().into_iter().flatten() {
                if let Some(root) = entry["uri"]
                    .as_str()
                    .and_then(path)
                    .filter(|p| p.is_absolute())
                {
                    if add {
                        self.workspace.roots.insert(root);
                    } else {
                        self.workspace.roots.remove(&root);
                    }
                }
            }
        }
    }

    pub(super) fn workspace_symbols(&self, query: &str) -> Response {
        let mut results = Vec::new();
        self.workspace.search(query, |doc, index, s, parent, rank| {
            let range = &index.tokens[s.name].range;
            let name = &doc.text[range.clone()];
            results.push((
                rank,
                json!({"name":name,"kind":Document::kind(s),"containerName":parent,
                "location":{"uri":file_uri(&doc.path.to_string_lossy()),"range":doc.range(range)}}),
            ));
        });
        results.sort_by_key(|(rank, _)| *rank);
        Ok(Value::Array(
            results.into_iter().map(|(_, item)| item).collect(),
        ))
    }

    // Only locations from a checked call or a local definition reach here.
    fn declaration(&self, target: &Imported) -> Option<Value> {
        let doc = self.workspace.source(Path::new(target.path.as_ref()))?;
        let index = self.workspace.cache.outline(&doc.text);
        let byte = doc.offset(&json!({"line":target.line,"character":target.column}))?;
        let s = function_at(&index.symbols, byte)?;
        (site(&doc, &index, s.name) == *target).then(|| item(&doc, &index, Some(s)))
    }

    pub(super) fn prepare_hierarchy(
        &self,
        doc: &Document,
        index: &Index,
        token: Option<usize>,
    ) -> Response {
        let selection = token
            .and_then(|i| target(doc, index, i))
            .and_then(|target| self.declaration(&target));
        Ok(Value::Array(selection.into_iter().collect()))
    }

    pub(super) fn function_references(&self, target: &Imported, include: bool) -> Response {
        let mut results = Vec::new();
        if include {
            results.push(imported_location(target));
        }
        self.workspace.incoming(target, |doc, index, i| {
            results.push(imported_location(&site(doc, index, i)))
        });
        Ok(Value::Array(results))
    }

    pub(super) fn hierarchy(&self, method: &str, request: &Value) -> Response {
        let file = request["uri"]
            .as_str()
            .and_then(path)
            .ok_or_else(|| (INVALID, "Expected call hierarchy item".into()))?;
        if !self.workspace.documents.values().any(|d| d.path == file) {
            // Hierarchy items come back from the client, potentially after
            // the workspace has changed. Only re-open ordinary project files.
            if !airr_file(&file)
                || !file.canonicalize().is_ok_and(|p| {
                    self.workspace
                        .roots
                        .iter()
                        .any(|root| root.canonicalize().is_ok_and(|r| p.starts_with(r)))
                })
            {
                return Ok(json!([]));
            }
        }
        let Some(doc) = self.workspace.source(&file) else {
            return Ok(json!([]));
        };
        let index = self.workspace.checked(&doc);
        let start = &request["selectionRange"]["start"];
        let script = request["kind"] == 2;
        let function = if script {
            None
        } else {
            let Some(s) = doc
                .offset(start)
                .and_then(|byte| function_at(&index.symbols, byte))
            else {
                return Ok(json!([]));
            };
            let range = &index.tokens[s.name].range;
            if doc.position(range.start) != *start || request["name"] != doc.text[range.clone()] {
                return Ok(json!([]));
            }
            Some(s.name)
        };
        let mut results = Vec::new();
        if method == "callHierarchy/incomingCalls" {
            let Some(name) = function else {
                return Ok(json!([]));
            };
            let mut groups = BTreeMap::new();
            self.workspace
                .incoming(&site(&doc, &index, name), |source, idx, i| {
                    if !idx.calls.contains(&i) {
                        return;
                    }
                    let range = &idx.tokens[i].range;
                    let caller = function_at(&idx.symbols, range.start);
                    let key = (source.path.clone(), caller.map(|s| s.name));
                    let (_, ranges) = groups
                        .entry(key)
                        .or_insert_with(|| (item(source, idx, caller), Vec::new()));
                    ranges.push(source.range(range));
                });
            for (from, ranges) in groups.into_values() {
                results.push(json!({"from":from,"fromRanges":ranges}));
            }
        } else {
            let mut groups = BTreeMap::<Imported, Vec<Value>>::new();
            for &i in &index.calls {
                let range = &index.tokens[i].range;
                if function_at(&index.symbols, range.start).map(|s| s.name) == function
                    && let Some(to) = target(&doc, &index, i)
                {
                    groups.entry(to).or_default().push(doc.range(range));
                }
            }
            for (target, ranges) in groups {
                if let Some(to) = self.declaration(&target) {
                    results.push(json!({"to":to,"fromRanges":ranges}));
                }
            }
        }
        Ok(Value::Array(results))
    }
}
