//! Read-only proof experiments. A trial inserts or replaces a step in the editor's
//! private syntax tree. The saved source and the shared cache are untouched.
use super::{Action, GoalQuery, Request, execute::Results};
use crate::{
    analysis::Document,
    diagnostic::{Diagnostic, Position},
    parser::{self, ProofDecl},
    workspace::Cache,
};
use airr_proof_ir::{ProofState, StepEvent};
mod trial;
use serde_json::{Value, json};
use std::{collections::HashMap, path::Path};

impl Request {
    // Share the saved document and cache, but give each trial a fresh query
    // and syntax tree. A failure must not change the next candidate's scope.
    pub(super) fn replayer<'a>(
        &self,
        cache: &'a Cache,
        doc: &'a Document,
        line: usize,
        column: usize,
    ) -> impl FnMut(String) -> Value + 'a {
        let mut trial = self.clone();
        trial.action = Action::Try;
        move |step| {
            trial.steps = vec![step];
            trial.goals(cache, doc, line, column)
        }
    }

    pub(super) fn try_steps(
        &self,
        cache: &Cache,
        doc: &Document,
        line: usize,
        column: usize,
    ) -> Value {
        let mut replay = self.replayer(cache, doc, line, column);
        let mut out = Results::default();
        out.truncated = self.steps.len() > self.limit;
        for (i, step) in self.steps.iter().take(self.limit).enumerate() {
            let mut result = replay(step.clone());
            out.incomplete |= result["incomplete"] == true;
            if let Some(row) = result["results"].get_mut(0) {
                row["index"] = json!(i + 1);
                out.rows.push(row.take());
            } else if out.rows.is_empty() {
                // There is no reachable trial site in this document.
                return result;
            }
        }
        out.finish(self.action)
    }
}

// Show the original invocation, including nested arguments, without
// swallowing the next step on the same line or an entire induction block.
fn invocation(text: &str) -> Option<&str> {
    let mut depth = 0;
    let mut question = None;
    for token in parser::spans(text, 1).take_while(|t| t.range.end <= 2048) {
        if let Some(end) = question
            && &text[token.range.clone()] != "("
        {
            return Some(&text[..end]);
        }
        match &text[token.range.clone()] {
            "?" if depth == 0 => question = Some(token.range.end),
            "(" => {
                question = None;
                depth += 1;
            }
            ")" if depth == 1 => return Some(&text[..token.range.end]),
            ")" if depth > 1 => depth -= 1,
            "::" => (),
            _ if depth == 0 && token.kind != parser::Kind::Name => return None,
            _ => (),
        }
    }
    question.map(|end| &text[..end])
}

#[derive(Default)]
pub(super) struct Steps {
    step: Option<String>,
    pub(super) name: Option<String>,
    pub(super) site: Option<(Position, usize)>,
    insertion: bool,
    trial: Option<usize>,
    alternative: usize,
    start: usize,
    stack: Vec<Option<usize>>,
    stopped_at: Option<Position>,
}

impl Steps {
    pub(super) fn new(step: Option<String>) -> Self {
        Self {
            step,
            ..Default::default()
        }
    }

    // A parse or name-resolution error can occur before the refiner sees
    // the trial. Obtain the original state only for that particular site.
    pub(super) fn rejected_trial(
        &self,
        error: &Diagnostic,
        original: impl FnOnce() -> Option<ProofState>,
    ) -> Option<Value> {
        let (pos, alternative) = self.site?;
        if error.pos != pos {
            return None;
        }
        let mut row = json!({
            "index":1, "name":self.name, "kind":"try", "step":self.step,
            "line":pos.line, "column":pos.column, "alternative":alternative,
            "outcome":"failed", "error":error.message
        });
        if let Some(before) = original() {
            row["before"] = json!(before);
        }
        Some(row)
    }
}

impl GoalQuery {
    // Called between Before and After (or Failed). Do not attach a report
    // from a dependency, the trial prefix or a truncated child to this row.
    pub(crate) fn search_report(
        &self,
        path: &str,
        pos: Position,
        token: usize,
        search: &airr_proof_ir::SearchReport,
    ) {
        let steps = self.steps.borrow();
        let mut selected = self.selected.borrow_mut();
        let rows = &mut selected.1.rows;
        let row = match self.action {
            Action::Goal => rows.last_mut(),
            Action::Trace | Action::Try
                if self.accepts(&steps, path)
                    && (self.action == Action::Trace || steps.trial == Some(token)) =>
            {
                steps
                    .stack
                    .last()
                    .copied()
                    .flatten()
                    .and_then(|i| rows.get_mut(i))
            }
            _ => None,
        };
        if let Some(row) = row
            && row["line"] == pos.line
            && row["column"] == pos.column
            && row["name"] == path.rsplit('.').next().unwrap()
        {
            row["proof_search"] = json!(search);
        }
    }

    pub(crate) fn watches(&self, decl: &ProofDecl<'_>) -> bool {
        if self.action == Action::Goal {
            return decl.pos.line <= self.at.line
                && self.at.line <= decl.positions.last().unwrap_or(&decl.evidence).line;
        }
        self.accepts(&self.steps.borrow(), decl.proof.name())
    }

    fn accepts(&self, steps: &Steps, name: &str) -> bool {
        self.at.line == 0 || steps.name.as_deref() == name.rsplit('.').next()
    }

    pub(crate) fn event(
        &self,
        decl: &ProofDecl<'_>,
        event: StepEvent<'_>,
        state: &dyn Fn() -> ProofState,
    ) {
        let name = decl.proof.name();
        if self.action == Action::Goal {
            if let StepEvent::Before(action) = event {
                self.observe(decl.positions[action.token], name, &action.text, state);
            } else if let StepEvent::Unsolved(Some(token)) = event {
                self.observe(decl.positions[token], name, "insertion", state);
            }
            return;
        }
        let mut steps = self.steps.borrow_mut();
        if !self.accepts(&steps, name) {
            return;
        }
        let mut selected = self.selected.borrow_mut();
        let out = &mut selected.1;
        let trace = self.action == Action::Trace;
        match event {
            StepEvent::Target(goal) => {
                self.lookup.replace(Some((goal, state())));
            }
            StepEvent::Begin(n) => {
                steps.alternative = n;
                steps.start = out.rows.len();
                steps.stack.clear();
            }
            StepEvent::Before(action) => {
                if !trace && steps.trial != Some(action.token) {
                    return;
                }
                let i = out.rows.len();
                if i >= self.limit {
                    out.truncated = true;
                    steps.stack.push(None);
                    return;
                }
                let at = decl.positions[action.token];
                let mut row = json!({"name":name,"kind":action.text,"line":at.line,"column":at.column,
                    "alternative":steps.alternative,"before":state(),"outcome":"pending"});
                if let Some(step) = &steps.step {
                    row["step"] = json!(step);
                }
                if let Some(&Some(parent)) = steps.stack.last() {
                    row["parent"] = json!(parent + 1);
                }
                row["index"] = json!(i + 1);
                steps.stack.push(Some(i));
                out.rows.push(row);
            }
            StepEvent::After(action) => {
                if !trace && steps.trial != Some(action.token) {
                    return;
                }
                if let Some(Some(i)) = steps.stack.pop() {
                    let after = state();
                    let closed = after.goals.is_empty();
                    let after = json!(after);
                    out.rows[i]["outcome"] = json!(if closed {
                        "closed"
                    } else if after == out.rows[i]["before"] {
                        "unchanged"
                    } else {
                        "progress"
                    });
                    out.rows[i]["after"] = after;
                }
            }
            StepEvent::Unsolved(token) => {
                // Only ignore an intentionally shortened continuation when
                // the entire trial (including its nested steps) succeeded.
                if !trace
                    && out
                        .rows
                        .last()
                        .is_some_and(|row| row.get("after").is_some())
                {
                    steps.stopped_at = token.and_then(|t| decl.positions.get(t)).copied();
                }
            }
            StepEvent::Failed {
                token,
                error,
                retry,
            } => {
                if !trace && steps.stack.is_empty() {
                    return;
                }
                if out.truncated {
                    for i in steps.stack.drain(..).flatten() {
                        out.rows[i]["outcome"] = json!("aborted");
                    }
                    return;
                }
                let at = token
                    .and_then(|t| decl.positions.get(t))
                    .copied()
                    .unwrap_or(decl.evidence);
                let failed = state();
                let reason = error.root_cause().to_string();
                if let Some(Some(i)) = steps.stack.pop() {
                    out.rows[i]["outcome"] = json!("failed");
                    out.rows[i]["error"] = json!(reason);
                    out.rows[i]["failure_state"] = json!(failed);
                } else if out.rows.len() < self.limit {
                    out.rows.push(json!({"index":out.rows.len()+1,"name":name,"kind":"goal","line":at.line,
                        "column":at.column,"alternative":steps.alternative,"outcome":"failed","error":reason,"before":failed}));
                } else {
                    out.truncated = true;
                }
                for i in steps.stack.drain(..).flatten() {
                    out.rows[i]["outcome"] = json!("aborted");
                }
                if trace && retry {
                    if out.rows.len() >= self.limit {
                        out.truncated = true;
                        return;
                    }
                    out.rows.push(json!({"index":out.rows.len()+1,"name":name,"kind":"rollback","line":at.line,"column":at.column,
                        "alternative":steps.alternative,"outcome":"rollback","before":failed,"after":out.rows[steps.start]["before"]}));
                }
            }
        }
    }

    pub(super) fn standalone(
        &self,
        at: Position,
        name: &str,
        kind: &str,
        state: impl FnOnce() -> ProofState,
    ) {
        let steps = self.steps.borrow();
        if !self.accepts(&steps, name)
            || kind == "goal"
            || (self.action == Action::Try && steps.trial.is_none())
        {
            return;
        }
        let mut selected = self.selected.borrow_mut();
        let out = &mut selected.1;
        if out.rows.len() >= self.limit {
            out.truncated = true;
            return;
        }
        let before = state();
        let mut after = before.clone();
        after.goals.clear();
        after.suggestions.clear();
        let mut row = json!({"index":out.rows.len()+1,"name":name,"kind":kind,"line":at.line,"column":at.column,
            "alternative":1,"outcome":"closed","before":before,"after":after});
        if let Some(step) = &steps.step {
            row["step"] = json!(step);
        }
        out.rows.push(row);
    }

    pub(super) fn finish_steps(
        &self,
        out: &mut Results,
        doc: &Document,
        cwd: &Path,
        mut error: Option<Diagnostic>,
    ) -> Option<Diagnostic> {
        if let Some(at) = self.steps.borrow().stopped_at
            && error.as_ref().is_some_and(|e| e.pos == at)
        {
            error = None;
        }
        let mut locations: HashMap<Position, Vec<usize>> = HashMap::new();
        let insertion = self.steps.borrow().insertion;
        for (i, row) in out.rows.iter_mut().enumerate() {
            row["file"] = json!(doc.path.strip_prefix(cwd).unwrap_or(&doc.path));
            let at = Position {
                line: row["line"].as_u64().unwrap() as usize,
                column: row["column"].as_u64().unwrap() as usize,
            };
            let original = self.columns.original(at);
            row["column"] = json!(original.column);
            locations.entry(original).or_default().push(i);
            if let Some(err) = &error
                && err.pos == at
                && row["outcome"] == "closed"
            {
                row["outcome"] = json!("failed");
                row["error"] = json!(err.message);
                row.as_object_mut().unwrap().remove("after");
            }
        }
        for token in parser::spans(&doc.text, 1) {
            for &i in locations.get(&token.pos).into_iter().flatten() {
                Self::span(&mut out.rows[i], &token.range, insertion);
                if self.action == Action::Trace
                    && !matches!(out.rows[i]["kind"].as_str(), Some("rollback" | "goal"))
                    && let Some(step) = invocation(&doc.text[token.range.start..])
                {
                    out.rows[i]["step"] = json!(step);
                }
            }
        }
        if let Some(e) = &mut error
            && e.file.as_deref().is_none_or(|f| Path::new(f) == doc.path)
        {
            e.pos = self.columns.original(e.pos);
        }
        error
    }
}
