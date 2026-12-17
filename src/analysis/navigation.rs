//! Workspace queries share cached outlines. Only checked cross-file calls
//! are used for references and the call hierarchy.
use super::{Document, Imported, Index, Symbol};
use crate::workspace::{Cache, Inputs};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    path::{Path, PathBuf},
    rc::Rc,
};

#[derive(Default)]
pub(crate) struct Workspace {
    pub cache: Rc<Cache>,
    pub documents: HashMap<String, Document>,
    pub roots: BTreeSet<PathBuf>,
}

pub(crate) fn airr_file(path: &Path) -> bool {
    path.file_name().is_some_and(|name| name == ".airrrc")
        || path
            .extension()
            .is_some_and(|ext| matches!(ext.to_str(), Some("airr" | "airrrc")))
}

pub(crate) fn site(doc: &Document, index: &Index, i: usize) -> Imported {
    let span = &index.tokens[i].range;
    let (line, column) = doc.coordinate(span.start);
    Imported {
        path: doc.path.to_string_lossy().as_ref().into(),
        line,
        column,
        length: doc.text[span.clone()].encode_utf16().count(),
    }
}

pub(crate) fn target(doc: &Document, index: &Index, i: usize) -> Option<Imported> {
    if let Some(target) = index.imported.get(&i) {
        return Some(target.clone());
    }
    let def = *index.definitions.get(&i)?;
    matches!(index.classes.get(&def), Some(&"function" | &"method")).then(|| site(doc, index, def))
}

pub(crate) fn function_at(symbols: &[Symbol], byte: usize) -> Option<&Symbol> {
    let symbol = symbols.iter().find(|s| s.span.contains(&byte))?;
    function_at(&symbol.children, byte)
        .or_else(|| matches!(symbol.kind, "function" | "method").then_some(symbol))
}

pub(crate) fn symbols(
    list: &[Symbol],
    parent: &str,
    doc: &Document,
    index: &Index,
    visit: &mut impl FnMut(&Symbol, &str),
) {
    for s in list {
        visit(s, parent);
        let name = &doc.text[index.tokens[s.name].range.clone()];
        symbols(&s.children, name, doc, index, visit);
    }
}

impl Workspace {
    fn sources(&self) -> BTreeSet<PathBuf> {
        let mut files: BTreeSet<_> = self.documents.values().map(|d| d.path.clone()).collect();
        for root in &self.roots {
            let mut walk = ignore::WalkBuilder::new(root);
            walk.require_git(false).hidden(false).filter_entry(|e| {
                let name = e.file_name().to_string_lossy();
                e.depth() == 0
                    || name == ".airrrc"
                    || (!name.starts_with('.') && !matches!(&*name, "target" | "node_modules"))
            });
            for entry in walk.build().flatten() {
                if entry.file_type().is_some_and(|ty| ty.is_file()) && airr_file(entry.path()) {
                    files.insert(entry.into_path());
                }
            }
        }
        files
    }

    pub(crate) fn source(&self, path: &Path) -> Option<Cow<'_, Document>> {
        if let Some(doc) = self.documents.values().find(|d| d.path == path) {
            return Some(Cow::Borrowed(doc));
        }
        if !path.is_file() {
            return None;
        }
        let text = fs::read_to_string(path).ok()?;
        Some(Cow::Owned(Document::new(path.into(), text, 0, 0)))
    }

    pub(crate) fn checked(&self, doc: &Document) -> Rc<Index> {
        let inputs = Inputs::new(
            &self.cache,
            self.documents
                .values()
                .map(|d| (d.path.as_path(), d.text.as_str())),
        );
        self.cache.index(doc.key, &doc.path, &doc.text, &inputs)
    }

    pub(crate) fn search(
        &self,
        query: &str,
        mut visit: impl FnMut(&Document, &Index, &Symbol, &str, u8),
    ) {
        let query = query.trim().to_lowercase();
        for file in self.sources() {
            let Some(doc) = self.source(&file) else {
                continue;
            };
            let index = self.cache.outline(&doc.text);
            symbols(&index.symbols, "", &doc, &index, &mut |s, parent| {
                let name = &doc.text[index.tokens[s.name].range.clone()];
                let lower = name.to_lowercase();
                let rank = if lower == query {
                    0
                } else if lower.starts_with(&query) {
                    1
                } else if lower.contains(&query) {
                    2
                } else {
                    3
                };
                let mut chars = lower.chars();
                if rank < 3 || query.chars().all(|c| chars.any(|x| x == c)) {
                    visit(&doc, &index, s, parent, rank);
                }
            });
        }
    }

    pub(super) fn candidates(
        &self,
        target: &Imported,
        trait_name: Option<&str>,
    ) -> BTreeSet<PathBuf> {
        let files = self.sources().into_iter().collect::<Vec<_>>();
        let mut candidates = BTreeSet::from([PathBuf::from(target.path.as_ref())]);
        let name = match trait_name {
            Some(name) => name.to_owned(),
            None => {
                let Some(doc) = self.source(Path::new(target.path.as_ref())) else {
                    return candidates;
                };
                let idx = self.cache.outline(&doc.text);
                let Some(symbol) = doc
                    .byte_at(target.line, target.column)
                    .and_then(|b| function_at(&idx.symbols, b))
                else {
                    return candidates;
                };
                if site(&doc, &idx, symbol.name) != *target {
                    return candidates;
                }
                doc.text[idx.tokens[symbol.name].range.clone()].to_owned()
            }
        };
        let mut reverse = BTreeMap::<String, Vec<usize>>::new();
        let mut aliases = BTreeMap::<String, Vec<String>>::new();
        for (i, file) in files.iter().enumerate() {
            // A reverse lookup needs names only. Avoid building a UTF-16
            // line index for every file in every workspace folder.
            let disk;
            let text = if let Some(doc) = self.documents.values().find(|doc| doc.path == *file) {
                &doc.text
            } else {
                let Ok(source) = fs::read_to_string(file) else {
                    continue;
                };
                disk = source;
                &disk
            };
            if trait_name.is_some()
                && !text.contains("impl")
                && !(text.contains("use") && text.contains("as"))
            {
                continue;
            }
            let outline = self.cache.outline(text);
            let names = if trait_name.is_some() {
                &outline.impl_names
            } else {
                &outline.call_names
            };
            for name in names {
                reverse.entry(name.clone()).or_default().push(i);
            }
            for (name, alias) in &outline.renames {
                aliases.entry(name.clone()).or_default().push(alias.clone());
            }
        }
        // Follow alias chains, including public re-exports. Removing each
        // bucket as we go also terminates cycles in incomplete sources.
        let mut names = vec![name];
        while let Some(name) = names.pop() {
            for i in reverse.remove(&name).unwrap_or_default() {
                candidates.insert(files[i].clone());
            }
            names.extend(aliases.remove(&name).unwrap_or_default());
        }
        candidates
    }

    pub(crate) fn incoming(
        &self,
        target: &Imported,
        mut visit: impl FnMut(&Document, &Index, usize),
    ) {
        for file in self.candidates(target, None) {
            let Some(doc) = self.source(&file) else {
                continue;
            };
            if file == Path::new(target.path.as_ref()) {
                let index = self.checked(&doc);
                let Some(at) = doc
                    .byte_at(target.line, target.column)
                    .and_then(|byte| index.token_at(byte))
                else {
                    continue;
                };
                for i in index.references(at, false, false) {
                    visit(&doc, &index, i);
                }
            } else {
                let index = self.checked(&doc);
                let mut sites: Vec<_> = index
                    .imported
                    .iter()
                    .filter_map(|(&i, t)| (t == target).then_some(i))
                    .collect();
                sites.sort_unstable();
                for i in sites {
                    visit(&doc, &index, i);
                }
            }
        }
    }

    pub(crate) fn definition(&self, doc: &Document, index: &Index, i: usize) -> Option<Imported> {
        index
            .imported
            .get(&i)
            .cloned()
            .or_else(|| index.definitions.get(&i).map(|&id| site(doc, index, id)))
            .or_else(|| super::traits::definition(self, doc, index, i))
    }
}
