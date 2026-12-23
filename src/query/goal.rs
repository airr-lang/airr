//! A position query rechecks the saved document in an offline editor project.
//! Keep only the observations requested by this invocation, even on failure.
use super::{Action, Request, Target, execute::Results, steps::Steps};
use crate::{
    analysis::Document,
    cfg::Cfg,
    diagnostic::{Diagnostic, Position},
    modules::{Project, RustInputs},
    parser,
    plan::brief,
    workspace::{Cache, Inputs},
};
use airr_proof_ir::{EquationEvidence, LocalBinding, ProofSource, ProofState};
use serde_json::{Value, json};
use std::cell::RefCell;

pub(crate) struct GoalQuery {
    pub(super) action: Action,
    pub(super) at: Position,
    pub(super) columns: crate::plan::Columns,
    pub(super) limit: usize,
    pub(super) selected: RefCell<(Option<usize>, Results)>,
    pub(super) steps: RefCell<Steps>,
    pub(super) lookup: RefCell<Option<(Option<airr_proof_ir::SearchGoal>, ProofState)>>,
}

impl Project<'_> {
    pub(crate) fn goal_query(&self, owner: usize) -> Option<&GoalQuery> {
        if owner != 0 {
            return None;
        }
        self.workspace?.goal_query.as_ref()
    }
}

impl GoalQuery {
    pub(super) fn span(row: &mut Value, range: &std::ops::Range<usize>, insertion: bool) {
        row["byte_start"] = json!(range.start);
        if insertion {
            row["insertion"] = json!(true);
            row["byte_end"] = json!(range.start);
        } else {
            row["byte_end"] = json!(range.end);
        }
    }

    // A direct application has just its declared goal. Capture it before
    // resolving imports: an editor must never start a Lean source build.
    // Mark these rows as statements even when the subsequent check succeeds.
    pub(crate) fn direct_statements(&self, decls: &[parser::ProofDecl<'_>], text: &str) {
        let mut tokens = parser::spans(text, 1);
        for decl in decls {
            if self.at.line < decl.pos.line || self.at.line > decl.evidence.line {
                continue;
            }
            let parameters = match &decl.proof {
                ProofSource::Indexed(p) => &p.parameters,
                ProofSource::Equation(eq)
                    if eq.generic.is_none()
                        && matches!(eq.evidence, EquationEvidence::Apply(_)) =>
                {
                    &eq.parameters
                }
                _ => continue,
            };
            // Read only the parsed declaration's ensures clause, keeping
            // the original namespace qualifiers, parentheses and spelling.
            if tokens.find(|t| t.pos == decl.pos).is_none() {
                return;
            }
            let mut clause = tokens.by_ref().take_while(|t| t.pos != decl.evidence);
            let Some(start) = clause.find(|t| &text[t.range.clone()] == "ensures") else {
                continue;
            };
            let Some(end) = clause.find(|t| &text[t.range.clone()] == "{") else {
                continue;
            };
            let at = if self.at.line == decl.evidence.line {
                decl.evidence
            } else {
                start.pos
            };
            self.observe(at, decl.proof.name(), "statement", || {
                let locals = parameters
                    .iter()
                    .take(64)
                    .map(|(&name, p)| {
                        let mut ty = p.path.text.clone();
                        if let Some(arg) = p.argument {
                            ty = format!("{ty}<{arg}>");
                        }
                        if let Some(ret) = &p.function_result {
                            ty = format!("fn({ty}) -> {}", ret.text);
                        }
                        LocalBinding {
                            name: name.into(),
                            ty,
                        }
                    })
                    .collect();
                let goal = text[start.range.end..end.range.start].trim();
                ProofState {
                    locals,
                    goals: vec![goal.chars().take(2048).collect()],
                    truncated: parameters.len() > 64 || goal.chars().nth(2048).is_some(),
                    ..ProofState::default()
                }
            });
        }
    }

    pub(crate) fn observe(
        &self,
        pos: Position,
        name: &str,
        kind: &str,
        state: impl FnOnce() -> ProofState,
    ) {
        if self.action != Action::Goal {
            self.standalone(pos, name, kind, state);
            return;
        }
        if pos.line != self.at.line {
            return;
        }
        let pos = self.columns.original(pos);
        let mut selected = self.selected.borrow_mut();
        let (column, results) = &mut *selected;
        // Prefer the last step starting at or before the cursor. In leading
        // whitespace select the first step. Keep all VCs at the same site.
        let rank = |col: usize| (col > self.at.column, self.at.column.abs_diff(col));
        if let Some(prev) = *column {
            if rank(prev) < rank(pos.column) {
                return;
            }
            if prev != pos.column {
                *results = Results::default();
            }
        }
        *column = Some(pos.column);
        if results.rows.len() == self.limit {
            results.truncated = true;
            return;
        }
        results
            .rows
            .push(json!({"name":name, "kind":kind, "line":pos.line,
            "column":pos.column, "proof_state":state()}));
    }
}

impl Request {
    pub(super) fn proof_inputs<'a>(
        &self,
        cache: &'a Cache,
        line: usize,
        column: usize,
    ) -> Inputs<'a> {
        let mut inputs = Inputs::disk(cache);
        inputs.goal_query = Some(GoalQuery {
            action: self.action,
            at: Position { line, column },
            columns: Default::default(),
            limit: self.limit,
            selected: Default::default(),
            steps: RefCell::new(Steps::new(self.steps.first().cloned())),
            lookup: Default::default(),
        });
        inputs
    }

    pub(super) fn goal_source(&self, doc: &Document, cfg: &mut Cfg) -> Result<String, Diagnostic> {
        if self.plan
            && let super::Target::Position(_, line, column) = self.target
        {
            // execute has already checked the cursor against the saved source.
            let at = doc
                .source_byte(line, column)
                .expect("checked query position");
            return crate::plan::query_input(&doc.text, Some(at), self.plan_target.as_deref(), cfg)
                .map(|(input, _)| input);
        }
        Ok(doc.text.clone())
    }

    fn check_goals(&self, inputs: &mut Inputs<'_>, doc: &Document) -> Option<Diagnostic> {
        let mut cfg = Cfg::editor();
        let source = match self.goal_source(doc, &mut cfg) {
            Ok(source) => source,
            Err(error) => return Some(error),
        };
        self.run_check(inputs, doc, cfg, source)
    }

    fn run_check(
        &self,
        inputs: &mut Inputs<'_>,
        doc: &Document,
        cfg: Cfg,
        source: String,
    ) -> Option<Diagnostic> {
        let arena = typed_arena::Arena::new();
        let query = inputs.goal_query.as_mut().unwrap();
        query.columns = cfg.preview.columns.clone();
        if self.action != Action::Goal {
            query.at = query.columns.generated(query.at);
        }
        Project::open_with_cargo(
            &doc.path,
            Some(source),
            doc.path.display().to_string(),
            &arena,
            false,
            &cfg,
            RustInputs::Workspace {
                inputs,
                module: false,
            },
        )
        .and_then(|project| {
            if self.action == Action::Goal {
                crate::check::check_file(&project, 0, None).map(drop)
            } else {
                Ok(())
            }
        })
        .err()
        .map(|mut e| {
            if self.action == Action::Goal
                && e.file
                    .as_deref()
                    .is_none_or(|f| std::path::Path::new(f) == doc.path)
            {
                e.pos = cfg.preview.columns.original(e.pos);
            }
            e
        })
    }

    pub(super) fn target_goal(&self, cache: &Cache, doc: &Document, name: &str) -> Value {
        let mut cfg = Cfg::editor();
        cfg.proof_policy = Some(airr_proof_ir::AxiomPolicy::AirrStrict);
        let mut results = Results::default();
        let (source, site) = match crate::plan::query_input(&doc.text, None, Some(name), &mut cfg) {
            Ok((source, Some(site))) => (source, site),
            Ok((_, None)) => unreachable!("a named target has a site"),
            Err(error) => return self.finish_results(doc, results, Some(error)),
        };
        let positioned = |at: Position| {
            let request = Self {
                target: Target::Position(doc.path.clone(), at.line, at.column),
                ..self.clone()
            };
            request.goals(cache, doc, at.line, at.column)
        };
        let file = doc.path.strip_prefix(&self.cwd).unwrap_or(&doc.path);
        if let Some(at) = site.marker {
            if !site.function {
                return positioned(at);
            }
            // An executable placeholder has a location but no proof state.
            let mut row = json!({"file":file, "name":name, "kind":"plan",
                "line":at.line, "column":at.column});
            if let Some(token) = parser::spans(&doc.text, 1).find(|t| t.pos == at) {
                GoalQuery::span(&mut row, &token.range, false);
            }
            results.rows.push(row);
            results.incomplete = true;
            let mut output = results.finish(self.action);
            output["pending"] = json!(true);
            return output;
        }

        // The failed VC need not be the first observation at its location.
        // Read it from the checker in one pass, independent of --limit.
        let mut inputs = self.proof_inputs(cache, 0, 0);
        let error = self.run_check(&mut inputs, doc, cfg, source);
        if let Some(e) = &error
            && e.file
                .as_ref()
                .is_none_or(|f| std::path::Path::new(f) == doc.path)
            && doc
                .source_byte(e.pos.line, e.pos.column)
                .is_some_and(|at| site.range.contains(&at))
        {
            if let Some(state) = e.details.as_ref().and_then(|d| d.proof_state.as_ref()) {
                let insertion = e.details.as_ref().is_some_and(|d| d.insertion);
                let kind = if insertion { "insertion" } else { "failure" };
                let mut row = json!({"file":file, "name":name, "kind":kind,
                    "line":e.pos.line, "column":e.pos.column, "proof_state":state});
                if let Some(token) = parser::spans(&doc.text, 1).find(|t| t.pos == e.pos) {
                    GoalQuery::span(&mut row, &token.range, insertion);
                }
                results.rows.push(row);
            } else if !site.function && e.kind == "ProofError" {
                // Some rejected tactics only expose the state before the step.
                return positioned(e.pos);
            }
        }
        self.finish_results(doc, results, error)
    }

    pub(super) fn brief_goal(&self, doc: &Document, output: &mut Value) {
        let mut diagnostic = output
            .as_object_mut()
            .unwrap()
            .remove("diagnostic")
            .unwrap_or_default();
        let local = diagnostic["file"] == doc.path.to_string_lossy().as_ref();
        let rows = output["results"].as_array_mut().unwrap();
        // At an explicit position only focus the error when the requested
        // cursor and a target observation both match the diagnostic exactly.
        if let Target::Position(_, line, column) = self.target
            && let Some(name) = &self.plan_target
            && local
            && diagnostic["line"] == line
            && diagnostic["column"] == column
            && diagnostic["proof_state"].is_object()
            && let Some(row) = rows
                .iter()
                .find(|r| r["name"] == *name && r["line"] == line && r["column"] == column)
        {
            let mut focus = row.clone();
            focus["kind"] = json!("failure");
            focus["proof_state"] = diagnostic["proof_state"].take();
            *rows = vec![focus];
        }
        let truncated = rows.len() > 3;
        rows.truncate(3);
        let same_line = rows.iter().any(|r| r["line"] == diagnostic["line"]);
        for row in rows {
            if let Some(state) = row.get_mut("proof_state") {
                brief::state(state);
            }
            if let Some(line) = row["line"].as_u64() {
                brief::source_line(row, &doc.text, line as usize);
            }
        }
        if truncated {
            output["truncated"] = json!(true);
        }
        if let Some(diag) = diagnostic.as_object_mut() {
            diag.remove("proof_state");
            diag.remove("proof_search");
            let text = diag.remove("message").unwrap_or_default();
            diagnostic["message"] = json!(brief::message(
                &mut diagnostic,
                text.as_str().unwrap_or_default()
            ));
            if local {
                diagnostic["file"] = json!(doc.path.strip_prefix(&self.cwd).unwrap_or(&doc.path));
                if !same_line
                    && diagnostic["kind"] != "PlanError"
                    && let Some(line) = diagnostic["line"].as_u64()
                {
                    brief::source_line(&mut diagnostic, &doc.text, line as usize);
                }
            }
            output["diagnostic"] = diagnostic;
        }
    }

    pub(super) fn goals(&self, cache: &Cache, doc: &Document, line: usize, column: usize) -> Value {
        let mut inputs = self.proof_inputs(cache, line, column);
        let error = self.check_goals(&mut inputs, doc);
        let query = inputs.goal_query.as_ref().unwrap();
        let (selected, mut results) = query.selected.take();
        if self.action == Action::Try
            && results.rows.is_empty()
            && let Some(error) = &error
            && let Some(row) = query.steps.borrow().rejected_trial(error, || {
                // Inspect only the saved prefix. A broken step after the
                // cursor must not hide an error in this candidate.
                let inspect = Request {
                    action: Action::Lemma,
                    steps: vec![],
                    ..self.clone()
                };
                let mut prefix = inspect.proof_inputs(cache, line, column);
                let _ = inspect.check_goals(&mut prefix, doc);
                prefix
                    .goal_query
                    .as_ref()?
                    .lookup
                    .take()
                    .map(|(_, state)| state)
            })
        {
            results.rows.push(row);
        }
        let error = if self.action == Action::Goal {
            error
        } else {
            query.finish_steps(&mut results, doc, &self.cwd, error)
        };
        if let Some(column) = selected {
            let span = parser::spans(&doc.text, 1).find(|t| t.pos == Position { line, column });
            for row in &mut results.rows {
                row["file"] = json!(doc.path.strip_prefix(&self.cwd).unwrap_or(&doc.path));
                if let Some(token) = &span {
                    let insertion = row["kind"] == "insertion";
                    GoalQuery::span(row, &token.range, insertion);
                }
            }
        }
        // The editor recorded the state before this step. In a plan the
        // marker deliberately leaves the goal open, it is not a tactic.
        let pending = self.plan
            && self.action == Action::Goal
            && error.as_ref().is_some_and(|e| {
                e.message == "unknown proof strategy plan"
                    && results.rows.iter().any(|row| {
                        row["kind"] == "plan"
                            && row["line"] == e.pos.line
                            && row["column"] == e.pos.column
                    })
            });
        if pending {
            results.incomplete = true;
            let mut output = results.finish(self.action);
            output["pending"] = json!(true);
            return output;
        }
        self.finish_results(doc, results, error)
    }

    fn finish_results(
        &self,
        doc: &Document,
        mut results: Results,
        error: Option<Diagnostic>,
    ) -> Value {
        results.incomplete = error.is_some();
        let mut output = results.finish(self.action);
        if let Some(error) = error {
            let file = error.file.unwrap_or_else(|| doc.path.display().to_string());
            let mut diagnostic = json!({"file":file, "line":error.pos.line,
                "column":error.pos.column, "kind":error.kind, "message":error.message});
            if let Some(details) = error.details {
                if let Some(state) = details.proof_state {
                    diagnostic["proof_state"] = json!(state);
                }
                if let Some(search) = details.proof_search {
                    diagnostic["proof_search"] = json!(search);
                }
                if details.insertion {
                    diagnostic["insertion"] = json!(true);
                }
            }
            output["diagnostic"] = diagnostic;
        }
        output
    }
}
