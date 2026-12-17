//! A position query rechecks the saved document in an offline editor project.
//! Keep only the observations requested by this invocation, even on failure.
use super::{Action, Request, execute::Results, steps::Steps};
use crate::{
    analysis::Document,
    cfg::Cfg,
    diagnostic::{Diagnostic, Position},
    modules::{Project, RustInputs},
    parser,
    workspace::{Cache, Inputs},
};
use airr_proof_ir::{EquationEvidence, LocalBinding, ProofSource, ProofState};
use serde_json::{Value, json};
use std::cell::RefCell;

pub(crate) struct GoalQuery {
    pub(super) action: Action,
    pub(super) at: Position,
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
            limit: self.limit,
            selected: Default::default(),
            steps: RefCell::new(Steps::new(self.steps.first().cloned())),
            lookup: Default::default(),
        });
        inputs
    }

    fn check_goals(&self, inputs: &Inputs<'_>, doc: &Document) -> Option<Diagnostic> {
        let cfg = Cfg::editor();
        let arena = typed_arena::Arena::new();
        Project::open_with_cargo(
            &doc.path,
            Some(doc.text.clone()),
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
    }

    pub(super) fn goals(&self, cache: &Cache, doc: &Document, line: usize, column: usize) -> Value {
        let inputs = self.proof_inputs(cache, line, column);
        let error = self.check_goals(&inputs, doc);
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
                let prefix = inspect.proof_inputs(cache, line, column);
                let _ = inspect.check_goals(&prefix, doc);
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
                if details.insertion {
                    diagnostic["insertion"] = json!(true);
                }
            }
            output["diagnostic"] = diagnostic;
        }
        output
    }
}
