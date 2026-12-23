//! Check the plan itself before comparing it with any worker source.
//! Parsing each fragment separately also prevents comments or delimiters from
//! borrowing a closing token from a neighbouring declaration.
use super::Graph;
use crate::{
    cfg::Cfg,
    parser::{self, Expr, Kind, SourceFile},
};

pub(in crate::plan) fn tokens(code: &str) -> impl Iterator<Item = &str> {
    parser::spans(code, 1)
        .filter(|t| !matches!(t.kind, Kind::Newline | Kind::End))
        .map(|t| &code[t.range])
}

fn fragment<'a>(
    code: &'a str,
    cfg: &Cfg,
    scope: Option<&SourceFile<'_>>,
    label: &str,
) -> Result<SourceFile<'a>, String> {
    let file =
        parser::parse_in_scope(code, parser::spans(code, 1), 1, cfg, true, scope).map_err(|e| {
            let mut message = e.diagnostic.at(label);
            if let Some(text) = code.lines().nth(e.diagnostic.pos.line.saturating_sub(1)) {
                message.push_str(&format!(
                    "\n  | {}",
                    text.trim().chars().take(240).collect::<String>()
                ));
            }
            message
        })?;
    check_fragment(
        code,
        &file,
        if scope.is_some() {
            Section::Head
        } else {
            Section::Shared
        },
    )
    .map_err(|why| format!("{label}: {why}"))?;
    Ok(file)
}

enum Section {
    Shared,
    Head,
    #[cfg(feature = "galactic")]
    Draft,
    Solo,
}

#[cfg(feature = "galactic")]
pub(crate) fn check_draft(code: &str, file: &SourceFile<'_>) -> Result<(), String> {
    // A task can own multiple declarations. Otherwise the same restrictions
    // apply, including to the material between adjacent private functions.
    check_fragment(code, file, Section::Draft)
        .map_err(|_| "Expected only the assigned declaration and private helpers".into())
}

fn check_fragment(code: &str, file: &SourceFile<'_>, section: Section) -> Result<(), String> {
    let shared = matches!(section, Section::Shared | Section::Solo);
    let unsupported = file.disabled
        || file.no_panic
        || file.declared_name.is_some()
        || !file.script.statements.is_empty()
        || !file.tests.is_empty()
        || !file.assertions.is_empty()
        || !file.modules.is_empty()
        || !file.proof_impls.is_empty()
        || !file.theorem_impls.is_empty()
        || !file.templates.is_empty()
        || !file.traits.is_empty()
        || !file.inherent.is_empty()
        || !file.implementations.is_empty()
        || !file.excluded_lines.is_empty()
        || !file.lemmas.is_empty()
        || tokens(code).any(|s| matches!(s, "unsafe" | "axiom" | "cfg" | "cfg_attr" | "extern"));
    let declarations = file.functions.len() + file.proofs.len();
    if unsupported
        || if shared {
            (matches!(section, Section::Shared) && declarations != 0)
                || file.imports.iter().any(|import| {
                    import.source.is_some()
                        || !matches!(
                            import.path.as_slice(),
                            ["std", "proof", ..]
                                | ["std", "math", ..]
                                | ["airr_math", ..]
                                | ["airr_floatlib", "Floats", ..]
                        )
                })
                || file.constants.iter().any(|c| {
                    c.expression.iter().any(|(e, _)| {
                        !matches!(
                            e,
                            Expr::Number { .. }
                                | Expr::Usize(_)
                                | Expr::TypedNumber(_)
                                | Expr::Name(_)
                                | Expr::Unary(_)
                                | Expr::Binary(_)
                                | Expr::Tuple(_)
                                | Expr::Text(_)
                        )
                    })
                })
        } else {
            (matches!(section, Section::Head) && declarations != 1)
                || !file.constants.is_empty()
                || !file.imports.is_empty()
                || !file.predicates.is_empty()
                || !file.relations.is_empty()
                || !file.structs.is_empty()
                || !file.enums.is_empty()
                || !file.type_aliases.is_empty()
        }
    {
        return Err(if shared {
            "frozen shared source permits only approved imports, types, constants and specification predicates"
        } else {
            "a frozen head must contain exactly one task declaration"
        }.into());
    }
    Ok(())
}

// The task graph keeps only local edges. Inspect parsed runtime bodies for
// external calls, leaving uses in contracts and proofs alone.
pub(super) fn check_library_calls(file: &SourceFile<'_>) -> Result<(), String> {
    let mut roots = vec!["airr_floatlib"];
    for import in &file.imports {
        if import.path.first() == Some(&"airr_floatlib") {
            if import.alias == "*" {
                return Err("Import individual airr_floatlib proof symbols".into());
            }
            roots.push(import.alias);
        }
    }
    for f in &file.functions {
        let mut calls = std::collections::BTreeSet::new();
        super::statements(&f.body, &mut calls);
        for call in calls {
            if roots.contains(&call.split("::").next().unwrap()) {
                return Err(format!(
                    "{}: airr_floatlib is for proofs only ({call})",
                    f.name
                ));
            }
        }
    }
    Ok(())
}

impl Graph {
    /// A solo file has no pre-assigned tasks. The parser supplies the complete
    /// list of bodies, so constants and predicates can stay between them.
    /// Match the operator's declarations by lexer tokens at those boundaries.
    pub(in crate::plan) fn check_spec(
        &self,
        file: &SourceFile<'_>,
        source: &str,
        authority: &str,
        cfg: &Cfg,
    ) -> Result<(), String> {
        let spec: serde_json::Value =
            serde_json::from_str(authority).map_err(|e| format!("invalid specification: {e}"))?;
        let heads = crate::plan::frozen_entries(&spec)?;
        check_fragment(source, file, Section::Solo).map_err(|e| format!("layout failed: {e}"))?;
        check_library_calls(file)?;
        let mut spans = parser::spans(source, 1)
            .filter(|t| !matches!(t.kind, Kind::Newline | Kind::End))
            .map(|t| t.range);
        let definitions: Vec<_> =
            tokens(spec["shared"].as_str().ok_or("missing frozen definitions")?).collect();
        if let Some(first) = definitions.first() {
            let changed =
                "Changed frozen definitions. Restore the supplied constants and predicates.";
            let start = spans
                .find(|r| &source[r.clone()] == *first)
                .ok_or(changed)?;
            let prefix =
                fragment(&source[..start.start], cfg, None, "frozen plan").map_err(|_| changed)?;
            if !prefix.constants.is_empty()
                || !prefix.predicates.is_empty()
                || !prefix.relations.is_empty()
                || !prefix.structs.is_empty()
                || !prefix.enums.is_empty()
                || !prefix.type_aliases.is_empty()
                || !std::iter::once(start)
                    .chain(spans)
                    .take(definitions.len())
                    .map(|r| &source[r])
                    .eq(definitions.iter().copied())
            {
                return Err(changed.into());
            }
        }
        for import in &file.imports {
            if import.alias == "*"
                || definitions.contains(&import.alias)
                || heads.values().any(|head| tokens(head).any(|s| s == import.alias))
            {
                return Err(format!("Import shadows a frozen name: {}", import.alias));
            }
        }
        for (name, head) in heads {
            self.check_entry(source, name, head, cfg)
                .map_err(|reason| format!("{reason} ({name})"))?;
        }
        Ok(())
    }

    fn check_entry(&self, source: &str, name: &str, head: &str, cfg: &Cfg) -> Result<(), String> {
        let mut entries = self.tasks.iter().filter(|n| n.name == name);
        let entry = entries
            .next()
            .filter(|n| n.kind == "fn")
            .ok_or("Missing frozen entry")?;
        if entries.next().is_some() {
            return Err("Duplicate frozen entry".into());
        }
        let body = entry
            .body_span
            .as_ref()
            .ok_or("Missing frozen entry body")?;
        let previous = self
            .tasks
            .iter()
            .filter_map(|n| n.body_span.as_ref())
            .filter(|r| r.end < body.start)
            .map(|r| r.end + 1)
            .max()
            .unwrap_or(0);
        let before = &source[previous..body.start - 1];
        let expected: Vec<_> = tokens(head).collect();
        let actual: Vec<_> = parser::spans(before, 1)
            .filter(|t| !matches!(t.kind, Kind::Newline | Kind::End))
            .collect();
        let changed =
            "Changed frozen entry contract or samples. Restore the supplied entry header.";
        let offset = actual.len().checked_sub(expected.len()).ok_or(changed)?;
        let start = actual.get(offset).ok_or(changed)?.range.start;
        if !tokens(&before[start..]).eq(expected) {
            return Err(changed.into());
        }
        // A matching suffix cannot mask an extra attribute or modifier.
        fragment(&before[..start], cfg, None, "frozen plan").map_err(|_| changed)?;
        Ok(())
    }

    pub(in crate::plan) fn validate(&mut self, cfg: &Cfg) -> Result<(), String> {
        if self.tasks.is_empty() {
            return Err("a frozen plan requires at least one task".into());
        }
        let scope = fragment(&self.shared, cfg, None, "plan.json shared")?;
        for (i, node) in self.tasks.iter_mut().enumerate() {
            let name = &node.name;
            let label = format!("plan.json tasks[{i}].head ({name})");
            let head = node
                .head
                .as_deref()
                .filter(|s| !s.trim().is_empty())
                .ok_or_else(|| format!("missing frozen head for {name}"))?;
            let proof = node.kind == "proof fn";
            let code = format!("{head}\n{}{{ plan() }}", if proof { "by " } else { "" });
            let file = fragment(&code, cfg, Some(&scope), &label)?;
            node.work = if proof {
                file.proofs.first().and_then(|p| p.work)
            } else {
                file.functions.first().and_then(|f| f.contract.work)
            };
            let valid = if proof {
                file.proofs
                    .first()
                    .is_some_and(|p| p.proof.name() == name && p.planned)
            } else {
                file.functions
                    .first()
                    .is_some_and(|f| f.name == name && super::super::placeholder(f))
            };
            if !valid {
                return Err(format!(
                    "{label}: frozen head does not declare {} {name}",
                    node.kind
                ));
            }
        }
        Ok(())
    }

    pub(super) fn check_frozen(&self, source: &str, declared: usize) -> Result<(), String> {
        if declared != self.tasks.len() {
            return Err("unexpected declaration outside the frozen tasks".into());
        }
        let mut cursor = 0;
        for (i, node) in self.tasks.iter().enumerate() {
            let name = &node.name;
            let head = node
                .head
                .as_deref()
                .ok_or_else(|| format!("missing frozen head for {name}"))?;
            let span = node
                .body_span
                .as_ref()
                .ok_or_else(|| format!("missing frozen declaration or body for {name}"))?;
            let before = source
                .get(cursor..span.start)
                .ok_or_else(|| format!("frozen declaration order changed at {name}"))?;
            let prefix = if i == 0 { self.shared.as_str() } else { "" };
            let marker = if node.kind == "proof fn" { "by {" } else { "{" };
            let expected = tokens(prefix).chain(tokens(head)).chain(tokens(marker));
            if !tokens(before).eq(expected) {
                return Err(format!(
                    "frozen shared source or declaration changed at {name}"
                ));
            }
            cursor = span.end + 1;
        }
        if tokens(&source[cursor..]).next().is_some() {
            return Err("unexpected source following the last frozen declaration".into());
        }
        Ok(())
    }
}
