use super::{Action, Request, Target};
use crate::{
    analysis::{Document, Imported, Index, Symbol, Workspace, navigation, traits},
    parser::{self, Kind},
    workspace::Cache,
};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    rc::Rc,
};

#[derive(Default)]
pub(super) struct Results {
    pub(super) rows: Vec<Value>,
    candidates: bool,
    pub(super) incomplete: bool,
    pub(super) truncated: bool,
}

impl Results {
    pub(super) fn finish(self, action: Action) -> Value {
        let status = if self.rows.is_empty() {
            if self.incomplete {
                "incomplete"
            } else {
                "not_found"
            }
        } else if self.candidates {
            "candidates"
        } else {
            "ok"
        };
        json!({"version":1,"query":action,"status":status,"incomplete":self.incomplete,
            "truncated":self.truncated,"results":self.rows})
    }
}

// Read only the header, even when a body spans thousands of lines.
fn header<'a>(doc: &'a Document, symbol: &Symbol) -> &'a str {
    let source = &doc.text[symbol.span.clone()];
    let end = parser::spans(source, 1)
        .find(|t| matches!(&source[t.range.clone()], "{" | ";"))
        .map_or(source.len(), |t| t.range.start);
    source[..end].trim()
}

impl Request {
    pub(crate) fn execute(&self, cache: Rc<Cache>) -> Result<Value, String> {
        let ws = Workspace {
            cache,
            roots: [self.root.clone()].into(),
            ..Workspace::default()
        };
        let mut out = Results::default();
        let (path, position) = match &self.target {
            Target::File(path) => (path.clone(), None),
            Target::Position(path, line, col) => (path.clone(), Some((*line, *col))),
            Target::Name(name) => {
                let Some(hit) = self.find(&ws, name, &mut out) else {
                    return Ok(out.finish(self.action));
                };
                (hit.0, Some(hit.1))
            }
        };
        let doc = ws
            .source(&path)
            .ok_or_else(|| format!("Cannot read AirR source {}", path.display()))?;
        if self.action == Action::Goal {
            let mut output = if let Some((line, col)) = position {
                doc.source_byte(line, col)
                    .ok_or_else(|| format!("Position outside {}: {line}:{col}", path.display()))?;
                self.goals(&ws.cache, &doc, line, col)
            } else if let Some(name) = self.plan_target.as_deref() {
                self.target_goal(&ws.cache, &doc, name)
            } else {
                return Err("goal requires a position or --target NAME".into());
            };
            if self.brief {
                self.brief_goal(&doc, &mut output);
            }
            return Ok(output);
        }
        if let Some((line, col)) = position {
            let at = doc
                .source_byte(line, col)
                .ok_or_else(|| format!("Position outside {}: {line}:{col}", path.display()))?;
            if self.action.proof_search() {
                return Ok(self.search_proof(&ws.cache, &doc, line, col));
            }
            if self.action == Action::Try && self.steps.len() > 1 {
                return Ok(self.try_steps(&ws.cache, &doc, line, col));
            }
            if matches!(self.action, Action::Try | Action::Trace) {
                return Ok(self.goals(&ws.cache, &doc, line, col));
            }
            let index = ws.checked(&doc);
            out.incomplete = !index.complete;
            if let Some(i) = index.token_at(at).filter(|&i| {
                index.tokens[i].kind == Kind::Name && index.tokens[i].range.contains(&at)
            }) {
                self.inspect(&ws, &doc, &index, i, &mut out);
            }
        } else if self.action == Action::Trace {
            return Ok(self.goals(&ws.cache, &doc, 0, 0));
        } else {
            let index = ws.cache.outline(&doc.text);
            navigation::symbols(&index.symbols, "", &doc, &index, &mut |s, parent| {
                if out.rows.len() < self.limit {
                    out.rows.push(self.symbol(&doc, &index, s, parent));
                } else {
                    out.truncated = true;
                }
            });
        }
        Ok(out.finish(self.action))
    }

    fn location(&self, doc: &Document, index: &Index, i: usize) -> Value {
        let span = &index.tokens[i].range;
        let (line, column) = doc.source_position(span.start);
        let file = doc.path.strip_prefix(&self.cwd).unwrap_or(&doc.path);
        let kind = index.classes.get(&i).copied().unwrap_or("name");
        json!({"file":file,"name":doc.text[span.clone()],"kind":kind,
            "line":line,"column":column,"byte_start":span.start,"byte_end":span.end})
    }

    fn symbol(&self, doc: &Document, index: &Index, s: &Symbol, parent: &str) -> Value {
        let mut row = self.location(doc, index, s.name);
        let source = &doc.text[s.span.clone()];
        row["kind"] = json!(if source.starts_with("impl") {
            "implementation"
        } else {
            s.kind
        });
        if !parent.is_empty() {
            row["container"] = json!(parent);
        }
        if matches!(
            s.kind,
            "function" | "method" | "interface" | "struct" | "enum"
        ) || source.starts_with("impl")
        {
            row["signature"] = json!(header(doc, s));
        }
        row
    }

    // Keep at most limit rows, but disambiguate before limiting. A limit of
    // one must never silently select the first of several matching symbols.
    fn find(
        &self,
        ws: &Workspace,
        name: &str,
        out: &mut Results,
    ) -> Option<(PathBuf, (usize, usize))> {
        let mut hits = BTreeMap::new();
        let mut count = 0usize;
        let search = self.action == Action::Search;
        ws.search(name, |doc, index, s, parent, rank| {
            let span = &index.tokens[s.name].range;
            if !search
                && (&doc.text[span.clone()] != name || doc.text[s.span.clone()].starts_with("impl"))
            {
                return;
            }
            count += 1;
            let key = (rank, count);
            if hits.len() == self.limit {
                if hits.last_key_value().is_some_and(|(last, _)| last <= &key) {
                    return;
                }
                hits.pop_last();
            }
            hits.insert(
                key,
                (
                    doc.path.clone(),
                    doc.source_position(span.start),
                    self.symbol(doc, index, s, parent),
                ),
            );
        });
        if !search && count == 1 {
            let (_, (path, pos, _)) = hits.pop_first()?;
            return Some((path, pos));
        }
        out.candidates = !search && count > 1;
        out.truncated = count > self.limit;
        out.rows.extend(hits.into_values().map(|(_, _, row)| row));
        None
    }

    fn resolve(
        &self,
        ws: &Workspace,
        doc: &Document,
        index: &Index,
        target: &Imported,
    ) -> Option<Value> {
        let path = Path::new(target.path.as_ref());
        let other;
        let checked;
        let (source, idx) = if doc.path == path {
            (doc, index)
        } else {
            other = ws.source(path)?;
            checked = ws.cache.outline(&other.text);
            (&*other, checked.as_ref())
        };
        let offset = source.byte_at(target.line, target.column)?;
        let i = idx.token_at(offset)?;
        if navigation::site(source, idx, i) != *target {
            return None;
        }
        let mut row = self.location(source, idx, i);
        let mut implementation = None;
        let mut list = &idx.symbols;
        while let Some(s) = list.iter().find(|s| s.span.contains(&offset)) {
            if s.name == i {
                let parent = row.get("container").and_then(Value::as_str).unwrap_or("");
                let mut symbol = self.symbol(source, idx, s, parent);
                if let Some(header) = implementation {
                    symbol["implementation"] = json!(header);
                }
                return Some(symbol);
            }
            if source.text[s.span.clone()].starts_with("impl") {
                implementation = Some(header(source, s));
            }
            row["container"] = json!(source.text[idx.tokens[s.name].range.clone()]);
            list = &s.children;
        }
        Some(row)
    }

    fn inspect(&self, ws: &Workspace, doc: &Document, index: &Index, i: usize, out: &mut Results) {
        if self.action == Action::Refs {
            let mut add = |file: &Document, idx: &Index, j: usize| {
                out.incomplete |= !idx.complete;
                if out.rows.len() < self.limit {
                    out.rows.push(self.location(file, idx, j));
                } else {
                    out.truncated = true;
                }
            };
            if let Some(target) = navigation::target(doc, index, i) {
                ws.incoming(&target, &mut add);
            } else {
                for j in index.references(i, false, false) {
                    add(doc, index, j);
                }
            }
            return;
        }
        let mut row = self.location(doc, index, i);
        let definition = ws
            .definition(doc, index, i)
            .and_then(|d| self.resolve(ws, doc, index, &d));
        if self.action == Action::Def {
            out.rows.extend(definition);
            return;
        }
        if matches!(self.action, Action::Impl | Action::Inspect) {
            let hits = traits::implementations(ws, doc, index, i);
            out.truncated = hits.sites.len() > self.limit;
            out.candidates = hits.candidates || hits.sites.len() > 1;
            let mut sites = vec![];
            for site in hits.sites.iter().take(self.limit) {
                if let Some(location) = self.resolve(ws, doc, index, site) {
                    sites.push(location);
                } else {
                    out.incomplete = true;
                }
            }
            if self.action == Action::Impl {
                out.rows = sites;
                return;
            }
            if !sites.is_empty() {
                row["implementations"] = Value::Array(sites);
            }
            let bounds = traits::bounds(ws, doc, index, i);
            if !bounds.is_empty() {
                row["bounds"] = json!(bounds);
            }
        }
        let binding = index.definitions.get(&i).copied().unwrap_or(i);
        if let Some(types) = index.types.get(&i).or_else(|| index.types.get(&binding)) {
            row["types"] = json!(types);
        }
        if let Some(hover) = index.hover_at(i) {
            let signatures: Vec<_> = hover.lines().filter(|s| s.starts_with("fn ")).collect();
            if !signatures.is_empty() {
                row["signature"] = json!(signatures.join(" | "));
            }
        }
        if let Some(def) = definition {
            if row["kind"] == "name" {
                row["kind"] = def["kind"].clone();
            }
            if row["signature"].is_null() && def["signature"].is_string() {
                row["signature"] = def["signature"].clone();
            }
            if self.action == Action::Inspect {
                row["definition"] = def;
            }
        }
        if self.action == Action::Type && row["types"].is_null() && row["signature"].is_null() {
            return;
        }
        if self.action == Action::Inspect
            && row["definition"].is_null()
            && row["types"].is_null()
            && row["implementations"].is_null()
        {
            out.incomplete = true;
        }
        out.rows.push(row);
    }
}
