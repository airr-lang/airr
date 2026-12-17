//! Trait navigation and completion share the same receiver and declaration
//! lookup. A candidate is never recorded as a checked call or reference.
use super::{
    Document, Workspace, bindings,
    navigation::{site, target},
};
use crate::{
    analysis::{Imported, Index, Symbol},
    parser::{self, Kind},
};
use std::{borrow::Cow, collections::BTreeSet, path::Path};

struct View<'a> {
    server: &'a Workspace,
    doc: &'a Document,
    index: &'a Index,
}

struct Method {
    name: String,
    site: Imported,
    local: Option<usize>,
    instance: bool,
    provided: bool,
}

struct Declaration {
    name: String,
    site: Imported,
    methods: Vec<Method>,
}

struct Block<'a> {
    symbol: &'a Symbol,
    interface: Option<String>,
    receiver: usize,
}

#[derive(Default)]
struct Bound {
    name: String,
    #[cfg(feature = "query")]
    spelling: String,
    equalities: Vec<(String, String)>,
}

fn symbols(list: &[Symbol]) -> impl Iterator<Item = &Symbol> {
    let mut stack: Vec<_> = list.iter().rev().collect();
    std::iter::from_fn(move || {
        let s = stack.pop()?;
        stack.extend(s.children.iter().rev());
        Some(s)
    })
}

impl<'a> View<'a> {
    fn word(&self, i: usize) -> &'a str {
        self.index
            .tokens
            .get(i)
            .map_or("", |t| &self.doc.text[t.range.clone()])
    }

    fn path(&self, mut i: usize) -> (String, usize) {
        let mut name = self.word(i).to_owned();
        while self.word(i + 1) == "::" {
            name.push_str("::");
            name.push_str(self.word(i + 2));
            i += 2;
        }
        (name, i + 1)
    }

    fn blocks(&self) -> impl Iterator<Item = Block<'a>> + '_ {
        symbols(&self.index.symbols).filter_map(|s| {
            if s.kind != "module" || !self.doc.text[s.span.clone()].starts_with("impl") {
                return None;
            }
            let (name, start) = self.path(s.name);
            let for_token = (start..self.index.tokens.len())
                .take_while(|&i| {
                    self.index.tokens[i].range.start < s.span.end && self.word(i) != "{"
                })
                .find(|&i| self.word(i) == "for");
            Some(Block {
                symbol: s,
                interface: for_token.map(|_| name),
                receiver: for_token.map_or(s.name, |i| i + 1),
            })
        })
    }

    // Outlines of closed modules keep only declaration tokens. Read a
    // method's signature from its span without checking the module again.
    fn method_list(&self, s: &Symbol, local: bool) -> Vec<Method> {
        s.children
            .iter()
            .filter(|m| m.kind == "method")
            .map(|m| {
                let text = &self.doc.text[m.span.clone()];
                let mut words = parser::spans(text, 1)
                    .filter(|t| t.kind != Kind::Newline)
                    .map(|t| &text[t.range]);
                let instance = words.by_ref().any(|w| w == "(")
                    && words.find(|w| !matches!(*w, "ref" | "mut")) == Some("self");
                Method {
                    name: self.word(m.name).into(),
                    site: site(self.doc, self.index, m.name),
                    local: local.then_some(m.name),
                    instance,
                    provided: text.ends_with('}'),
                }
            })
            .collect()
    }

    fn describe(&self, s: &Symbol, local: bool) -> Declaration {
        Declaration {
            name: self.word(s.name).into(),
            site: site(self.doc, self.index, s.name),
            methods: self.method_list(s, local),
        }
    }

    // A trailing dot can make the whole project unparseable. Only follow
    // direct paths through explicitly declared modules in this fallback.
    fn import<'n>(&'n self, name: &'n str) -> Option<(&'n Symbol, &'n str)> {
        let imports = bindings::imports(&self.doc.text, self.index, usize::MAX);
        let (module, item) = match imports.names.get(name).map(Vec::as_slice) {
            Some(&[module, item]) => (module, item),
            None => name.split_once("::")?,
            _ => return None,
        };
        let parent = self.index.symbols.iter().find(|s| {
            s.kind == "module" && self.word(s.name) == module && self.word(s.name - 1) == "mod"
        })?;
        Some((parent, item))
    }

    fn sibling(&self, parent: &Symbol) -> Option<Cow<'_, Document>> {
        let base = self.doc.path.parent()?.join(self.word(parent.name));
        match (
            self.server.source(&base.with_extension("airr")),
            self.server.source(&base.join("mod.airr")),
        ) {
            (Some(doc), None) | (None, Some(doc)) => Some(doc),
            _ => None,
        }
    }

    fn declaration(&self, name: &str) -> Option<Declaration> {
        if let Some(s) = self
            .index
            .symbols
            .iter()
            .find(|s| s.kind == "interface" && self.word(s.name) == name)
        {
            return Some(self.describe(s, true));
        }
        let origin = self.index.trait_origins.get(name);
        let doc;
        let wanted;
        if let Some(origin) = origin {
            if self.doc.path == Path::new(origin.path.as_ref()) {
                let tr = symbols(&self.index.symbols).find(|s| {
                    s.kind == "interface" && &site(self.doc, self.index, s.name) == origin
                })?;
                return Some(self.describe(tr, true));
            }
            doc = self.server.source(Path::new(origin.path.as_ref()))?;
            wanted = None;
        } else {
            let (parent, item) = self.import(name)?;
            if self.word(parent.name + 1) == "{" {
                let tr = parent
                    .children
                    .iter()
                    .find(|s| s.kind == "interface" && self.word(s.name) == item)?;
                return Some(self.describe(tr, true));
            }
            doc = self.sibling(parent)?;
            wanted = Some(item);
        }
        let index = self.server.cache.outline(&doc.text);
        let view = View {
            server: self.server,
            doc: &doc,
            index: &index,
        };
        let s = if let Some(name) = wanted {
            index
                .symbols
                .iter()
                .find(|s| s.kind == "interface" && view.word(s.name) == name)?
        } else {
            symbols(&index.symbols)
                .find(|s| s.kind == "interface" && origin == Some(&site(&doc, &index, s.name)))?
        };
        Some(view.describe(s, false))
    }

    fn bound(&self, i: usize) -> (Bound, usize) {
        let (name, mut j) = self.path(i);
        let mut bound = Bound {
            name,
            ..Bound::default()
        };
        if self.word(j) == "<" {
            let mut depth = 1;
            j += 1;
            while depth > 0 && !matches!(self.word(j), "" | "{" | "}" | ";") {
                match self.word(j) {
                    "<" => depth += 1,
                    ">" => depth -= 1,
                    "=" if depth == 1 && matches!(self.word(j + 2), "," | ">") => {
                        bound
                            .equalities
                            .push((self.word(j - 1).into(), self.word(j + 1).into()));
                    }
                    _ => {}
                }
                j += 1;
            }
        }
        #[cfg(feature = "query")]
        if let (Some(first), Some(last)) = (self.index.tokens.get(i), self.index.tokens.get(j - 1))
        {
            bound.spelling = self.doc.text[first.range.start..last.range.end].into();
        }
        (bound, j)
    }

    // Only inspect the enclosing signature. Another function's T can have
    // completely different bounds, even while the body is unfinished.
    fn receiver(&self, binding: usize) -> (&'a str, Vec<Bound>) {
        let byte = self.index.tokens[binding].range.start;
        if self.word(binding) == "self" {
            if let Some(block) = self.blocks().find(|b| b.symbol.span.contains(&byte)) {
                return (self.word(block.receiver), vec![]);
            }
            if let Some(s) = symbols(&self.index.symbols)
                .find(|s| s.kind == "interface" && s.span.contains(&byte))
            {
                return ("", vec![self.bound(s.name).0]);
            }
        }
        let ty = bindings::simple_type(self.doc, self.index, binding);
        if ty.is_empty() {
            return ("", vec![]);
        }
        let start = binding + 2;
        if matches!(ty, "dyn" | "impl") {
            return ("", vec![self.bound(start + 1).0]);
        }
        if ty == "Box" && self.word(start + 1) == "<" && self.word(start + 2) == "dyn" {
            return ("", vec![self.bound(start + 3).0]);
        }
        let mut bounds = vec![];
        if let Some(f) = symbols(&self.index.symbols)
            .find(|s| matches!(s.kind, "method" | "function") && s.span.contains(&byte))
        {
            for i in (f.name + 1..self.index.tokens.len()).take_while(|&i| {
                self.word(i) != "{" && self.index.tokens[i].range.start < f.span.end
            }) {
                if self.word(i) == ty && self.word(i + 1) == ":" {
                    let mut j = i + 2;
                    loop {
                        let (bound, end) = self.bound(j);
                        bounds.push(bound);
                        if self.word(end) != "+" {
                            break;
                        }
                        j = end + 1;
                    }
                }
            }
        }
        (ty, bounds)
    }

    fn local_methods(&self, ty: &str, imported: bool) -> Vec<Method> {
        let mut methods = vec![];
        for block in self
            .blocks()
            .filter(|b| self.word(b.receiver) == ty && !ty.is_empty())
        {
            if imported && block.interface.is_none() {
                continue;
            }
            let overrides = self.method_list(block.symbol, true);
            if let Some(name) = block.interface
                && let Some(tr) = self.declaration(&name)
            {
                methods.extend(
                    tr.methods
                        .into_iter()
                        .filter(|m| m.provided && !overrides.iter().any(|o| o.name == m.name)),
                );
            }
            methods.extend(overrides);
        }
        methods
    }

    fn concrete(&self, ty: &str) -> Vec<Method> {
        if ty.is_empty() {
            return vec![];
        }
        let mut methods = self.local_methods(ty, false);
        if self
            .index
            .symbols
            .iter()
            .any(|s| s.kind == "module" && self.word(s.name - 1) == "mod")
            && let Some((parent, name)) = self.import(ty)
            && self.word(parent.name + 1) != "{"
            && let Some(doc) = self.sibling(parent)
        {
            let index = self.server.checked(&doc);
            let view = View {
                server: self.server,
                doc: &doc,
                index: &index,
            };
            if index
                .symbols
                .iter()
                .any(|s| matches!(s.kind, "struct" | "enum") && view.word(s.name) == name)
            {
                for mut method in view.local_methods(name, true) {
                    method.local = None;
                    methods.push(method);
                }
            }
        }
        methods
    }

    fn satisfies(&self, block: &Block<'_>, bound: &Bound) -> bool {
        bound.equalities.iter().all(|(name, ty)| {
            (block.receiver..self.index.tokens.len())
                .take_while(|&i| self.index.tokens[i].range.start < block.symbol.span.end)
                .find(|&i| {
                    self.word(i) == "type" && self.word(i + 1) == name && self.word(i + 2) == "="
                })
                .is_none_or(|i| self.word(i + 3) == ty)
        })
    }
}

#[cfg(feature = "lsp")]
type Suggestions = std::collections::BTreeMap<String, Option<usize>>;

#[cfg(feature = "lsp")]
pub(crate) fn methods(
    server: &Workspace,
    doc: &Document,
    index: &Index,
    binding: usize,
) -> Suggestions {
    let view = View { server, doc, index };
    let (ty, bounds) = view.receiver(binding);
    let mut methods = view.concrete(ty);
    for bound in bounds {
        if let Some(tr) = view.declaration(&bound.name) {
            methods.extend(tr.methods);
        }
    }
    methods
        .into_iter()
        .filter(|m| m.instance)
        .map(|m| (m.name, m.local))
        .collect()
}

#[cfg(feature = "lsp")]
pub(crate) fn associated(
    server: &Workspace,
    doc: &Document,
    index: &Index,
    name: &str,
) -> Suggestions {
    let view = View { server, doc, index };
    view.declaration(name)
        .into_iter()
        .flat_map(|tr| tr.methods)
        .map(|m| (m.name, m.local))
        .collect()
}

enum Selection {
    Concrete(Imported),
    Trait(Bound, Declaration, Option<Method>),
}

impl View<'_> {
    fn select(&self, i: usize) -> Vec<Selection> {
        let name = self.word(i);
        if let Some(s) = symbols(&self.index.symbols).find(|s| {
            s.kind == "interface" && (s.name == i || s.children.iter().any(|m| m.name == i))
        }) {
            let tr = self.describe(s, true);
            return Selection::of(self.bound(s.name).0, tr, (s.name != i).then_some(name))
                .into_iter()
                .collect();
        }
        let mut method = None;
        let bounds = if i >= 2 && self.word(i - 1) == "." {
            let (ty, bounds) = self
                .index
                .definitions
                .get(&(i - 2))
                .map(|&binding| self.receiver(binding))
                .unwrap_or_default();
            if bounds.is_empty() {
                if let Some(site) = target(self.doc, self.index, i) {
                    return vec![Selection::Concrete(site)];
                }
                return self
                    .concrete(ty)
                    .into_iter()
                    .filter(|m| m.instance && m.name == name)
                    .map(|m| Selection::Concrete(m.site))
                    .collect();
            }
            method = Some(name);
            bounds
        } else if i >= 2 && self.word(i - 1) == "::" {
            let qualified = format!("{}::{name}", self.word(i - 2));
            if let Some(tr) = self.declaration(&qualified) {
                return vec![Selection::Trait(
                    Bound {
                        name: qualified,
                        ..Bound::default()
                    },
                    tr,
                    None,
                )];
            }
            method = Some(name);
            vec![Bound {
                name: self.word(i - 2).into(),
                ..Bound::default()
            }]
        } else if self.index.tokens[i].kind == Kind::Name
            && !matches!(
                self.index.classes.get(&i),
                Some(&"parameter" | &"variable" | &"method" | &"function")
            )
        {
            vec![if self.word(i + 1) == "::" {
                Bound {
                    name: name.into(),
                    ..Bound::default()
                }
            } else {
                self.bound(i).0
            }]
        } else {
            return vec![];
        };
        bounds
            .into_iter()
            .filter_map(|bound| {
                let tr = self.declaration(&bound.name)?;
                Selection::of(bound, tr, method)
            })
            .collect()
    }
}

impl Selection {
    fn of(bound: Bound, mut tr: Declaration, method: Option<&str>) -> Option<Self> {
        let selected = match method {
            Some(name) => Some(
                tr.methods
                    .remove(tr.methods.iter().position(|m| m.name == name)?),
            ),
            None => None,
        };
        Some(Self::Trait(bound, tr, selected))
    }
}

pub(crate) fn definition(
    server: &Workspace,
    doc: &Document,
    index: &Index,
    i: usize,
) -> Option<Imported> {
    let view = View { server, doc, index };
    let mut choices = view.select(i).into_iter();
    let first = choices.next()?;
    if choices.next().is_some() {
        return None;
    }
    Some(match first {
        Selection::Concrete(site) => site,
        Selection::Trait(_, tr, method) => method.map_or(tr.site, |m| m.site),
    })
}

#[cfg(feature = "query")]
pub(crate) fn bounds(server: &Workspace, doc: &Document, index: &Index, i: usize) -> Vec<String> {
    let view = View { server, doc, index };
    let receiver = if i >= 2 && view.word(i - 1) == "." {
        i - 2
    } else {
        i
    };
    let Some(&binding) = index.definitions.get(&receiver) else {
        return vec![];
    };
    view.receiver(binding)
        .1
        .into_iter()
        .map(|b| b.spelling)
        .collect()
}

#[derive(Default)]
pub(crate) struct Implementations {
    pub sites: BTreeSet<Imported>,
    pub candidates: bool,
}

pub(crate) fn implementations(
    server: &Workspace,
    doc: &Document,
    index: &Index,
    i: usize,
) -> Implementations {
    let view = View { server, doc, index };
    let mut output = Implementations::default();
    let results = &mut output.sites;
    for selection in view.select(i) {
        let (bound, tr, method) = match selection {
            Selection::Concrete(site) => {
                results.insert(site);
                continue;
            }
            Selection::Trait(bound, tr, method) => (bound, tr, method),
        };
        output.candidates = true;
        for path in server.candidates(&tr.site, Some(&tr.name)) {
            let Some(file) = server.source(&path) else {
                continue;
            };
            let index = server.checked(&file);
            let candidate = View {
                server,
                doc: &file,
                index: &index,
            };
            for block in candidate.blocks() {
                let Some(name) = &block.interface else {
                    continue;
                };
                let origin = index
                    .trait_origins
                    .get(name)
                    .cloned()
                    .or_else(|| candidate.declaration(name).map(|t| t.site));
                if origin.as_ref() != Some(&tr.site) || !candidate.satisfies(&block, &bound) {
                    continue;
                }
                if let Some(method) = &method {
                    if let Some(m) = block
                        .symbol
                        .children
                        .iter()
                        .find(|s| s.kind == "method" && candidate.word(s.name) == method.name)
                    {
                        results.insert(site(&file, &index, m.name));
                    } else if method.provided {
                        results.insert(method.site.clone());
                    }
                } else {
                    results.insert(site(&file, &index, block.symbol.name));
                }
            }
        }
    }
    output
}
