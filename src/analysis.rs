//! An immutable, single-buffer index. Offsets refer to the exact UTF-8 snapshot
//! used by the checker. A broken buffer still gets a lexical outline.
pub(crate) mod bindings;
mod document;
pub(crate) mod navigation;
pub(crate) mod traits;
use crate::{
    cfg::Cfg,
    check::{self, hints::Facts},
    modules::{Item, Project},
    parser::{self, Kind, TokenSpan},
};
pub(crate) use document::Document;
pub(crate) use navigation::Workspace;
use std::{collections::HashMap, ops::Range, path::Path};

pub(crate) struct Symbol {
    pub name: usize,
    pub span: Range<usize>,
    pub kind: &'static str,
    pub children: Vec<Symbol>,
}

pub(crate) struct Hint {
    pub at: usize,
    pub label: String,
    #[cfg(feature = "lsp")]
    pub parameter: bool,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Imported {
    pub path: std::rc::Rc<str>,
    pub line: usize,
    pub column: usize,
    pub length: usize,
}

impl Imported {
    fn checked(
        project: &Project<'_>,
        owner: usize,
        pos: crate::diagnostic::Position,
        name: &str,
    ) -> Option<Self> {
        let module = &project.modules[owner];
        let line = pos.line.checked_sub(1)?;
        let source = module.source_text.lines().nth(line)?;
        let (offset, column) = source
            .chars()
            .take(pos.column.checked_sub(1)?)
            .fold((0, 0), |(bytes, units), c| {
                (bytes + c.len_utf8(), units + c.len_utf16())
            });
        source[offset..].starts_with(name).then(|| Self {
            path: module.source.clone(),
            line,
            column,
            length: name.encode_utf16().count(),
        })
    }
}

#[derive(Default)]
pub(crate) struct Index {
    pub tokens: Vec<TokenSpan>,
    pub symbols: Vec<Symbol>,
    pub hints: Vec<Hint>,
    pub definitions: HashMap<usize, usize>,
    pub imported: HashMap<usize, Imported>,
    // Keep source locations, never project-local TraitIds, across requests.
    pub trait_origins: HashMap<String, Imported>,
    pub calls: std::collections::BTreeSet<usize>,
    // Candidate names only. Final edges must come from the checked index.
    pub call_names: Vec<String>,
    pub impl_names: Vec<String>,
    pub renames: Vec<(String, String)>,
    pub writes: std::collections::HashSet<usize>,
    pub hover: HashMap<usize, String>,
    pub classes: HashMap<usize, &'static str>,
    // Declaration token and the last byte where the binding is in scope.
    pub bindings: Vec<(usize, usize)>,
    pub folds: Vec<(usize, usize)>,
    pub script: Option<bool>,
    #[cfg(feature = "query")]
    pub complete: bool,
    #[cfg(feature = "query")]
    pub types: HashMap<usize, Vec<String>>,
    aliases: HashMap<usize, usize>,
}

// In impl<T: Bound> Trait for Type<T>, the symbol is Trait.
fn impl_name(words: &[&str], start: usize) -> usize {
    let mut i = start + 1;
    if words.get(i) == Some(&"<") {
        let mut depth = 1;
        i += 1;
        while i < words.len() && depth > 0 {
            match words[i] {
                "<" => depth += 1,
                ">" => depth -= 1,
                "{" | "}" | "fn" => break,
                _ => {}
            }
            i += 1;
        }
    }
    i
}

impl Index {
    pub fn bytes(&self) -> usize {
        fn symbols(items: &Vec<Symbol>) -> usize {
            items.capacity() * size_of::<Symbol>()
                + items.iter().map(|s| symbols(&s.children)).sum::<usize>()
        }
        #[cfg(feature = "query")]
        let type_bytes = self.types.capacity() * 40
            + self
                .types
                .values()
                .map(|ts| {
                    ts.capacity() * size_of::<String>()
                        + ts.iter().map(String::capacity).sum::<usize>()
                })
                .sum::<usize>();
        #[cfg(not(feature = "query"))]
        let type_bytes = 0;
        size_of::<Self>()
            + type_bytes
            + self.calls.len() * 32
            + self.call_names.capacity() * size_of::<String>()
            + self.call_names.iter().map(String::capacity).sum::<usize>()
            + self.impl_names.capacity() * size_of::<String>()
            + self.impl_names.iter().map(String::capacity).sum::<usize>()
            + self.renames.capacity() * size_of::<(String, String)>()
            + self
                .renames
                .iter()
                .map(|(a, b)| a.capacity() + b.capacity())
                .sum::<usize>()
            + self.imported.capacity() * 64
            + self.imported.values().map(|d| d.path.len()).sum::<usize>()
            + self.trait_origins.capacity() * 80
            + self
                .trait_origins
                .iter()
                .map(|(k, v)| k.capacity() + v.path.len())
                .sum::<usize>()
            + self.tokens.capacity() * size_of::<TokenSpan>()
            + self.bindings.capacity() * size_of::<(usize, usize)>()
            + symbols(&self.symbols)
            + self.hints.capacity() * size_of::<Hint>()
            + self.hints.iter().map(|h| h.label.capacity()).sum::<usize>()
            + self.folds.capacity() * size_of::<(usize, usize)>()
            + (self.definitions.capacity() + self.writes.capacity() + self.aliases.capacity()) * 24
            + (self.hover.capacity() + self.classes.capacity()) * 40
            + self.hover.values().map(String::capacity).sum::<usize>()
    }

    fn tokenize(text: &str) -> Self {
        let mut index = Self::default();
        index.tokens = parser::spans(text, 1)
            .filter(|t| !matches!(t.kind, Kind::Newline | Kind::End))
            .collect();
        index
    }

    // Keep only declaration names and spans for unopened workspace files.
    pub fn outline(text: &str) -> Self {
        fn compact(symbols: &mut [Symbol], tokens: &[TokenSpan], names: &mut Vec<TokenSpan>) {
            for symbol in symbols {
                names.push(tokens[symbol.name].clone());
                symbol.name = names.len() - 1;
                compact(&mut symbol.children, tokens, names);
            }
        }
        let mut index = Self::tokenize(text);
        index.collect(text, Facts::default(), true);
        let mut result = Self {
            symbols: index.symbols,
            call_names: index.call_names,
            impl_names: index.impl_names,
            renames: index.renames,
            ..Self::default()
        };
        compact(&mut result.symbols, &index.tokens, &mut result.tokens);
        result
    }

    pub fn new(path: &Path, text: &str, inputs: &crate::workspace::Inputs<'_>) -> Self {
        let cfg = Cfg::editor();
        let arena = typed_arena::Arena::new();
        let mut index = Self::tokenize(text);
        let mut facts = Facts::default();
        let project = Project::open_with_cargo(
            path,
            Some(text.to_owned()),
            path.display().to_string(),
            &arena,
            false,
            &cfg,
            crate::modules::RustInputs::Workspace {
                inputs,
                module: false,
            },
        );
        if let Ok(project) = project {
            index.script = Some(!project.modules[0].file.script.statements.is_empty());
            for pos in &project.modules[0].file.remainder_chains {
                if let Ok(i) = index
                    .tokens
                    .binary_search_by_key(&(pos.line, pos.column), |t| (t.pos.line, t.pos.column))
                {
                    index.hover.insert(i, parser::REMAINDER_PRECEDENCE.into());
                }
            }
            // Keep observations preceding an incomplete statement. Never emit diagnostics.
            let _complete = check::check_file(&project, 0, None).is_ok();
            #[cfg(feature = "query")]
            {
                index.complete = _complete;
            }
            facts = project.hints.as_ref().unwrap().take();
            index.imports(&project);
            for (call, target) in facts.imported.drain() {
                let Some((owner, position, name)) = target else {
                    continue;
                };
                let Ok(mut i) = index
                    .tokens
                    .binary_search_by_key(&(call.line, call.column), |t| {
                        (t.pos.line, t.pos.column)
                    })
                else {
                    continue;
                };
                let word = |n: usize| index.tokens.get(n).map(|t| &text[t.range.clone()]);
                while matches!(word(i + 1), Some("." | "::"))
                    && index
                        .tokens
                        .get(i + 2)
                        .is_some_and(|t| t.kind == Kind::Name)
                {
                    i += 2;
                }
                // A checked import may have a local alias or a re-exported name.
                if word(i) != Some(&name)
                    && !(index.tokens[i].kind == Kind::Name
                        && matches!(word(i + 1), Some("(" | "::")))
                {
                    continue;
                }
                if let Some(target) = Imported::checked(&project, owner, position, &name) {
                    index.calls.insert(i);
                    index.imported.insert(i, target);
                }
            }
        } else if let Some(partial) = inputs.partial_hints.take() {
            facts = *partial;
        } else if let Err(error) = project
            && error.kind == "ParseError"
            && error.file.as_deref().map(Path::new) == Some(path)
        {
            index.recover_literals(text, &cfg, &mut facts);
        }
        index.collect(text, facts, false);
        index
    }

    fn imports(&mut self, project: &Project<'_>) {
        let root = &project.modules[0];
        let mut record = |name: &str, id: crate::modules::TraitId| {
            let tr = project.trait_decl(id);
            if !project.is_standard(id.owner)
                && let Some(site) = Imported::checked(project, id.owner, tr.pos, tr.name)
            {
                self.trait_origins.insert(name.into(), site);
            }
        };
        for block in &root.file.implementations {
            if let Ok(id) = project.trait_id(0, &block.trait_name, block.pos) {
                record(&block.trait_name.name, id);
            }
        }
        for import in &root.file.imports {
            if import.alias == "*" || import.module_only {
                continue;
            }
            let (owner, slot) = match project.resolve_item(0, import.alias, import.pos, None) {
                Ok(Some(Item::Trait(id))) => {
                    record(import.alias, id);
                    continue;
                }
                Ok(Some(Item::Function(owner, slot))) => (owner, slot),
                _ => continue,
            };
            if owner == 0 || project.is_standard(owner) {
                continue;
            }
            let f = &project.modules[owner].file.functions[slot];
            let Some(target) = Imported::checked(project, owner, f.pos, f.name) else {
                continue;
            };
            // Both the original token and its alias borrow the parser input.
            // Their offsets distinguish repeated names and grouped imports.
            for name in [
                import.path.last().copied().unwrap_or_default(),
                import.alias,
            ] {
                if let Some(byte) = name
                    .as_ptr()
                    .addr()
                    .checked_sub(root.source_text.as_ptr().addr())
                    && let Ok(i) = self.tokens.binary_search_by_key(&byte, |t| t.range.start)
                    && &root.source_text[self.tokens[i].range.clone()] == name
                {
                    self.imported.insert(i, target.clone());
                }
            }
        }
    }

    fn recover_literals(&mut self, text: &str, cfg: &Cfg, facts: &mut Facts) {
        // Parse just a complete, single-line declaration. Only a literal can
        // be checked independently of missing imports, names and call sites.
        for line in self.tokens.chunk_by(|a, b| a.pos.line == b.pos.line) {
            let [name, op, .., last] = line else { continue };
            if name.kind != Kind::Name
                || &text[name.range.clone()] == "_"
                || &text[op.range.clone()] != ":="
            {
                continue;
            }
            let source = &text[name.range.start..last.range.end];
            if let Ok(file) = parser::parse_from_line(source, name.pos.line, cfg, false)
                && let [stmt] = file.script.statements.as_slice()
                && let [(expr, _)] = stmt.expression.as_slice()
            {
                facts.literal(name.pos, expr);
            }
        }
    }

    pub fn token_at(&self, byte: usize) -> Option<usize> {
        let i = self
            .tokens
            .partition_point(|t| t.range.start <= byte)
            .checked_sub(1)?;
        (byte <= self.tokens[i].range.end).then_some(i)
    }

    pub fn references(&self, token: usize, include: bool, highlights: bool) -> Vec<usize> {
        let Some(&definition) = self.definitions.get(&token) else {
            return vec![];
        };
        let mut results = Vec::new();
        for (&i, &target) in &self.definitions {
            if (target == definition && (include || i != definition))
                || (highlights
                    && self.writes.contains(&i)
                    && self.aliases.get(&target) == Some(&definition))
            {
                results.push(i);
            }
        }
        results.sort_unstable();
        results
    }

    pub fn hover_at(&self, token: usize) -> Option<&str> {
        self.hover
            .get(&token)
            .or_else(|| self.hover.get(self.definitions.get(&token)?))
            .map(String::as_str)
    }

    fn collect(&mut self, text: &str, mut facts: Facts, outline_only: bool) {
        let words: Vec<_> = self.tokens.iter().map(|t| &text[t.range.clone()]).collect();
        let by_pos: HashMap<_, _> = self
            .tokens
            .iter()
            .enumerate()
            .map(|(i, t)| (t.pos, i))
            .collect();
        let mut ends = HashMap::new();
        let mut stack = Vec::new();
        for (i, &w) in words.iter().enumerate() {
            match w {
                "(" | "[" | "#[" | "#![" | "{" => stack.push(i),
                ")" | "]" | "}" => {
                    // A half-written call such as `print(Count::` must not
                    // consume the function's closing brace and hide later items.
                    while let Some(&start) = stack.last() {
                        if words[start] == "{" && w != "}" {
                            break;
                        }
                        stack.pop();
                        if matches!(
                            (words[start], w),
                            ("(", ")") | ("[" | "#[" | "#![", "]") | ("{", "}")
                        ) {
                            ends.insert(start, i);
                            break;
                        }
                    }
                }
                _ => {}
            }
        }

        let syntax = Syntax {
            words,
            ends,
            by_pos,
        };
        // The checker locates a dotted call at its receiver. Keep the receiver
        // linked to its binding, and put the resolved method on the member.
        syntax.locate_members(&self.tokens, &mut facts);
        let mut declarations = Declarations::default();
        self.collect_outline(text, &syntax, &facts, &mut declarations);
        if outline_only {
            let words = &syntax.words;
            let mut group_end = 0;
            for (i, &word) in words.iter().enumerate() {
                // Include even unused imports in `use m::{a, b}`.
                if word == "{" && i > 0 && matches!(words[i - 1], "::" | ".") {
                    group_end = syntax.ends.get(&i).copied().unwrap_or(i);
                }
                if self.tokens[i].kind != Kind::Name {
                    continue;
                }
                if word == "impl" {
                    // Skip generic parameters. Keep only the trait's final
                    // path component, including in an aliased impl.
                    let mut j = impl_name(words, i);
                    while words.get(j + 1) == Some(&"::") {
                        j += 2;
                    }
                    if let Some(name) = words.get(j)
                        && matches!(words.get(j + 1), Some(&"for" | &"<" | &"("))
                    {
                        self.impl_names.push((*name).into());
                    }
                }
                if words.get(i + 1) == Some(&"as")
                    && let Some(alias) = words.get(i + 2)
                {
                    self.renames.push((word.into(), (*alias).into()));
                }
                if !declarations.headers.contains_key(&i)
                    && (i < group_end
                        || matches!(words.get(i + 1), Some(&"(" | &"::" | &"<" | &"as"))
                        || i > 0 && matches!(words[i - 1], "::" | ".")
                        || i >= 2 && words[i - 2] == "launch")
                {
                    self.call_names.push(word.into());
                }
            }
            self.call_names.sort();
            self.call_names.dedup();
            self.impl_names.sort();
            self.impl_names.dedup();
            return;
        }
        self.resolve(&syntax, &facts, &declarations);
        self.calls(&syntax, &facts, &declarations);
        #[cfg(feature = "query")]
        for (pos, types) in facts.types {
            if let Some(&i) = syntax.by_pos.get(&pos) {
                self.types.insert(i, types.into_iter().collect());
            }
        }
        if !cfg!(feature = "lsp") {
            return;
        }
        self.folds = folds(&syntax.words, &self.tokens, &syntax.ends);
        let Syntax { words, by_pos, .. } = syntax;
        let word = |i| words.get(i).copied().unwrap_or("");
        for (pos, (prefix, types)) in facts.labels {
            if types.len() == 1
                && let Some(&i) = by_pos.get(&pos)
                && (word(i) == ")" || self.tokens[i].kind == Kind::Name)
            {
                self.hints.push(Hint {
                    at: self.tokens[i].range.end,
                    label: format!("{prefix}{}", types.first().unwrap()),
                    #[cfg(feature = "lsp")]
                    parameter: false,
                });
            }
        }
        self.hints.sort_by_key(|h| h.at);
    }

    fn collect_outline<'s>(
        &mut self,
        text: &'s str,
        syntax: &Syntax<'s>,
        facts: &Facts,
        names: &mut Declarations<'s>,
    ) {
        let Syntax {
            words,
            ends,
            by_pos,
        } = syntax;
        let word = |i| words.get(i).copied().unwrap_or("");
        let mut outline = Vec::new();
        let mut containers = Vec::new();
        for (i, &w) in words.iter().enumerate() {
            let kind = match w {
                "fn" => "function",
                "struct" => "struct",
                "enum" => "enum",
                "trait" => "interface",
                "impl" | "mod" => "module",
                "const" if !matches!(word(i + 1), "fn" | "assert" | "for" | "if") => "constant",
                _ => continue,
            };
            let name = if w == "impl" {
                impl_name(words, i)
            } else {
                i + 1
            };
            if self.tokens.get(name).is_none_or(|t| t.kind != Kind::Name) {
                continue;
            }
            let mut cursor = name + 1;
            if w == "fn" {
                while cursor < words.len() && !matches!(word(cursor), "(" | "{" | "fn") {
                    cursor += 1;
                }
                if word(cursor) != "(" {
                    continue;
                }
                // Keep the symbol visible while its parameter list is open.
                let close = ends.get(&cursor).copied().unwrap_or(cursor);
                let params = if let Some(ps) = facts.parameters.get(&self.tokens[name].pos) {
                    ps.iter()
                        .filter_map(|pos| by_pos.get(pos).copied())
                        .collect()
                } else {
                    arguments(words, ends, cursor, close)
                        .into_iter()
                        .filter_map(|arg| {
                            arg.into_iter().find(|&j| {
                                self.tokens[j].kind == Kind::Name
                                    && !matches!(word(j), "ref" | "mut" | "implicit")
                            })
                        })
                        .collect::<Vec<_>>()
                };
                for &p in &params {
                    names.parameters.insert(p);
                }
                names.headers.insert(name, params);
                cursor = close + 1;
            }
            let first_line = self.tokens[i].pos.line;
            while cursor < words.len()
                && !matches!(word(cursor), "{" | "fn" | "struct" | "impl" | "}" | ";")
                && (!matches!(w, "mod" | "const") || self.tokens[cursor].pos.line == first_line)
            {
                // A match in a contract has its own block before the function body.
                if word(cursor) == "match" {
                    while cursor < words.len() && !matches!(word(cursor), "{" | "fn") {
                        cursor += 1;
                    }
                    if let Some(&end) = ends.get(&cursor) {
                        cursor = end + 1;
                        continue;
                    }
                    break;
                }
                cursor += 1;
            }
            let end = if word(cursor) == "{" {
                ends.get(&cursor).copied().unwrap_or(words.len() - 1)
            } else {
                cursor.saturating_sub(1).max(name)
            };
            let span = self.tokens[i].range.start..self.tokens[end].range.end;
            while containers.last().is_some_and(|&(_, end)| end <= span.start) {
                containers.pop();
            }
            if matches!(w, "mod" | "impl" | "trait") {
                containers.push((w, span.end));
            }
            let mut kind = kind;
            if w == "fn" {
                let open_body = word(cursor) == "{" && !ends.contains_key(&cursor);
                names
                    .function_ends
                    .insert(name, if open_body { usize::MAX } else { span.end });
                if matches!(containers.last(), Some(("impl" | "trait", _))) {
                    kind = "method";
                }
                let mut lines = Vec::new();
                let before = text[..span.start].rsplit_once('\n').map_or("", |(s, _)| s);
                for line in before.lines().rev() {
                    let line = line.trim();
                    if line.starts_with("#[") {
                        continue;
                    }
                    let Some(comment) = line
                        .strip_prefix("///")
                        .or_else(|| line.strip_prefix("//"))
                        .or_else(|| line.strip_prefix('#'))
                    else {
                        break;
                    };
                    if comment.trim().is_empty() {
                        break;
                    }
                    lines.push(comment.trim());
                }
                lines.reverse();
                let signature = &text[self.tokens[name].range.start
                    ..self.tokens[cursor.min(words.len() - 1)]
                        .range
                        .start
                        .max(self.tokens[name].range.end)];
                let contract = signature
                    .lines()
                    .skip_while(|line| {
                        !matches!(line.split_whitespace().next(), Some("requires" | "ensures"))
                    })
                    .collect::<Vec<_>>()
                    .join("\n");
                names
                    .docs
                    .insert(name, (lines.join(" "), contract, signature.trim()));
            }
            if containers.is_empty() || w == "mod" {
                names.globals.insert(word(name), name);
            }
            self.classes.insert(name, kind);
            // The name in `impl Trait for Type` refers to the trait.
            if w != "impl" || !words[name..cursor].contains(&"for") {
                self.definitions.insert(name, name);
            }
            outline.push(Symbol {
                name,
                span,
                kind,
                children: vec![],
            });
        }
        for s in outline.into_iter().rev() {
            let mut s = s;
            while self
                .symbols
                .last()
                .is_some_and(|child| s.span.contains(&child.span.start))
            {
                s.children.push(self.symbols.pop().unwrap());
            }
            self.symbols.push(s);
        }
        self.symbols.reverse();
    }

    fn resolve(&mut self, syntax: &Syntax<'_>, facts: &Facts, names: &Declarations<'_>) {
        let Syntax { words, by_pos, .. } = syntax;
        let word = |i| words.get(i).copied().unwrap_or("");
        let prev = |i: usize| word(i.wrapping_sub(1));
        let mut scopes = vec![HashMap::new()];
        let mut fn_scopes = vec![];
        let mut blocks = Vec::new();
        let mut parens = Vec::new();
        for (i, t) in self.tokens.iter().enumerate() {
            let w = word(i);
            if let Some(&end) = names.function_ends.get(&i) {
                scopes.push(HashMap::new());
                fn_scopes.push((end, scopes.len() - 1));
            }
            while fn_scopes
                .last()
                .is_some_and(|(end, _)| t.range.start >= *end)
            {
                scopes.truncate(fn_scopes.pop().unwrap().1);
            }
            match w {
                "{" => {
                    scopes.push(HashMap::new());
                    blocks.push(
                        syntax
                            .ends
                            .get(&i)
                            .map_or(usize::MAX, |&j| self.tokens[j].range.start),
                    );
                }
                "}" if scopes.len() > 1 => {
                    scopes.pop();
                    blocks.pop();
                }
                "(" | "[" => parens.push(i),
                ")" | "]" => {
                    parens.pop();
                }
                _ => {}
            }
            if t.kind != Kind::Name || w == "_" {
                continue;
            }
            let is_param = names.parameters.contains(&i);
            // A dangling member access can stop checking before an earlier
            // typed binding is observed. Its ':=' still identifies it.
            let typed = word(i + 1) == ":"
                && !is_param
                && (facts.types.contains_key(&t.pos)
                    || (i + 2..words.len())
                        .take_while(|&j| {
                            self.tokens[j].pos.line == t.pos.line
                                && !matches!(words[j], ";" | "{" | "}" | ")" | ":")
                        })
                        .any(|j| words[j] == ":="));
            let is_binding = word(i + 1) == ":=" || typed || prev(i) == "let";
            let lookup = |name: &str| scopes.iter().rev().find_map(|s| s.get(name).copied());
            if is_param || is_binding {
                let end = if is_param {
                    fn_scopes.last().map(|&(end, _)| end.saturating_sub(1))
                } else {
                    blocks.last().copied()
                };
                self.bindings.push((i, end.unwrap_or(usize::MAX)));
                if let Some((root, readonly)) = facts.aliases.get(&t.pos)
                    && let Some(target) = lookup(root)
                {
                    self.aliases.insert(i, target);
                    let access = if *readonly { "read-only" } else { "writable" };
                    self.hover.insert(i, format!("ref {w} → {root} ({access})"));
                }
                self.definitions.insert(i, i);
                self.classes
                    .insert(i, if is_param { "parameter" } else { "variable" });
                if is_binding && !facts.aliases.contains_key(&t.pos) {
                    self.writes.insert(i);
                }
                scopes.last_mut().unwrap().insert(w, i);
            } else if !self.definitions.contains_key(&i) {
                let target = facts
                    .targets
                    .get(&t.pos)
                    .and_then(|pos| by_pos.get(pos))
                    .copied()
                    .filter(|&j| word(j) == w)
                    .or_else(|| {
                        if matches!(prev(i), "." | "$" | "::")
                            || word(i + 1) == "=" && !parens.is_empty()
                        {
                            return None;
                        }
                        lookup(w).or_else(|| names.globals.get(w).copied())
                    });
                if let Some(target) = target {
                    self.definitions.insert(i, target);
                    if let Some(&class) = self.classes.get(&target) {
                        self.classes.insert(i, class);
                    }
                } else if prev(i) == "$" {
                    self.classes.insert(i, "property");
                }
            }
            if facts.writes.contains(&t.pos) || prev(i) == "mut" && !is_param {
                self.writes.insert(i);
            }
            if let Some(types) = facts.types.get(&t.pos)
                && !types.is_empty()
                && !self
                    .definitions
                    .get(&i)
                    .is_some_and(|j| names.headers.contains_key(j))
            {
                let label = format!(
                    "{w}: {}",
                    types.iter().cloned().collect::<Vec<_>>().join(" | ")
                );
                self.hover
                    .entry(i)
                    .or_default()
                    .insert_str(0, &format!("{label}\n"));
            }
        }
    }

    fn calls(&mut self, syntax: &Syntax<'_>, facts: &Facts, names: &Declarations<'_>) {
        let Syntax { words, ends, .. } = syntax;
        let word = |i| words.get(i).copied().unwrap_or("");
        let prev = |i: usize| word(i.wrapping_sub(1));
        for (&i, &def) in &self.definitions {
            let Some(params) = names.headers.get(&def) else {
                continue;
            };
            let at = self.tokens[i].pos;
            let (summary, contract, signature) = &names.docs[&def];
            let mut info = Vec::new();
            if let Some(signatures) = facts
                .signatures
                .get(&at)
                .or_else(|| facts.signatures.get(&self.tokens[def].pos))
            {
                for (sig, lines) in signatures {
                    if signatures.len() > 1 && !lines.is_empty() {
                        info.push(format!(
                            "{sig}  (lines {})",
                            lines
                                .iter()
                                .map(usize::to_string)
                                .collect::<Vec<_>>()
                                .join(", ")
                        ));
                    } else {
                        info.push(sig.clone());
                    }
                }
                if !contract.is_empty() {
                    info.push(contract.clone());
                }
            } else {
                info.push(format!("fn {signature}"));
            }
            if let Some(launch) = facts.launches.get(&at) {
                info.push(launch.clone());
            }
            if !summary.is_empty() {
                info.push(summary.clone());
            }
            self.hover.insert(i, info.join("\n"));
            if i == def {
                continue;
            }
            if facts.targets.contains_key(&at) {
                self.calls.insert(i);
            }
            let kernel = prev(i) == "("
                && (facts.launches.contains_key(&at)
                    || i >= 4
                        && word(i - 2) == "launch"
                        && matches!(word(i - 4), "gpu" | "parallel"));
            let open = if kernel { i - 1 } else { i + 1 };
            if word(open) != "(" {
                continue;
            }
            let Some(&close) = ends.get(&open) else {
                continue;
            };
            self.calls.insert(i);
            if !cfg!(feature = "lsp") {
                continue;
            }
            let args = arguments(words, ends, open, close);
            // AirR reserves named slots first, including labels that appear
            // after positional expressions in the original call.
            let args = &args[usize::from(kernel).min(args.len())..];
            let named = |arg: &Range<usize>| word(arg.start + 1) == "=";
            let reserved: std::collections::HashSet<_> = args
                .iter()
                .filter(|arg| named(arg))
                .map(|arg| word(arg.start))
                .collect();
            let params = params.iter().copied().filter(|&p| {
                !reserved.contains(word(p))
                    && prev(p) != "implicit"
                    && !(prev(i) == "." && word(p) == "self")
            });
            for (p, arg) in params.zip(args.iter().filter(|arg| !named(arg))) {
                let mut n = arg.start;
                if word(n) == "-" {
                    n += 1;
                }
                if n + 1 == arg.end
                    && word(p) != "_"
                    && (matches!(self.tokens[n].kind, Kind::Number | Kind::Text)
                        || matches!(word(n), "true" | "false" | "NULL"))
                {
                    self.hints.push(Hint {
                        at: self.tokens[arg.start].range.start,
                        label: format!("{} = ", word(p)),
                        #[cfg(feature = "lsp")]
                        parameter: true,
                    });
                }
            }
        }
    }
}

struct Syntax<'a> {
    words: Vec<&'a str>,
    ends: HashMap<usize, usize>,
    by_pos: HashMap<crate::diagnostic::Position, usize>,
}

impl Syntax<'_> {
    fn locate_members(&self, tokens: &[TokenSpan], facts: &mut Facts) {
        for (pos, target) in std::mem::take(&mut facts.targets) {
            let (Some(&start), Some(&def)) = (self.by_pos.get(&pos), self.by_pos.get(&target))
            else {
                continue;
            };
            let mut index = start;
            while self.words[index] != self.words[def]
                && matches!(self.words.get(index + 1), Some(&"." | &"::"))
                && index + 2 < tokens.len()
            {
                index += 2;
            }
            if self.words[index] != self.words[def] {
                continue;
            }
            let member = tokens[index].pos;
            facts.targets.insert(member, target);
            if member != pos {
                facts.types.remove(&pos);
                if let Some(signatures) = facts.signatures.remove(&pos) {
                    facts.signatures.insert(member, signatures);
                }
            }
        }
    }
}

#[derive(Default)]
struct Declarations<'a> {
    headers: HashMap<usize, Vec<usize>>,
    function_ends: HashMap<usize, usize>,
    parameters: std::collections::HashSet<usize>,
    docs: HashMap<usize, (String, String, &'a str)>,
    globals: HashMap<&'a str, usize>,
}

fn arguments(
    words: &[&str],
    ends: &HashMap<usize, usize>,
    open: usize,
    close: usize,
) -> Vec<Range<usize>> {
    let mut args = Vec::new();
    let mut start = open + 1;
    let mut i = start;
    while i < close {
        if words[i] == "," {
            if start < i {
                args.push(start..i);
            }
            start = i + 1;
        }
        i = ends.get(&i).copied().unwrap_or(i) + 1;
    }
    if start < close {
        args.push(start..close);
    }
    args
}

fn folds(
    words: &[&str],
    tokens: &[TokenSpan],
    ends: &HashMap<usize, usize>,
) -> Vec<(usize, usize)> {
    let mut ranges = vec![];
    let mut group: Option<(usize, &str)> = None;
    for (i, &w) in words.iter().enumerate() {
        let line = tokens[i].pos.line - 1;
        if let Some((start, kind)) = group
            && (matches!(w, "requires" | "ensures" | "invariant" | "decreases") && w != kind
                || w == "{" && tokens[i].pos.column <= tokens[start].pos.column)
        {
            if line > tokens[start].pos.line {
                ranges.push((tokens[start].pos.line - 1, line - 1));
            }
            group = None;
        }
        if matches!(w, "requires" | "ensures" | "invariant" | "decreases") {
            group.get_or_insert((i, w));
        }
        if w == "{"
            && let Some(&end) = ends.get(&i)
            && tokens[end].pos.line > line + 2
        {
            ranges.push((line, tokens[end].pos.line - 2));
        }
    }
    ranges
}
