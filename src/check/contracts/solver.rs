//! Generate obligations only from checked operators and compiler-generated
//! identifiers. Neither source text nor user names are SMT commands.
use super::*;

#[derive(Default)]
pub(super) struct Solver {
    pub(super) labels: goals::Labels,
    pub(super) replay: Option<counterexample::Snapshot>,
    profile: bool,
    pub(super) emit_ns: u64,
    pub(super) stability: std::collections::BTreeMap<String, Vec<stability::Effect>>,
    pub(super) calls: Vec<call::Use>,
    pub(super) orders: std::collections::BTreeMap<String, V>,
    pub(super) comparison: Option<order::Instance>,
    pub(super) predicates: Vec<predicate::Use>,
    pub(super) lemmas: Vec<lemma::Use>,
    // Defining module and conclusion operation of a universal lemma.
    pub(super) lemma_goal: Option<(usize, usize)>,
    pub(super) conditions: Conditions,
    pub(super) locals: Option<Vec<Env>>,
    pub(super) trace: Option<trace::Plan>,
    pub(super) read: Option<read::EntryRead>,
}

impl Solver {
    pub fn new(cfg: &crate::cfg::Cfg) -> Self {
        let track =
            cfg.vc_report || cfg.vc_trace || cfg.vc_input.is_some() || cfg.vc_output.is_some();
        Self {
            labels: goals::Labels::default(),
            replay: None,
            profile: cfg.vc_profile,
            emit_ns: 0,
            stability: Default::default(),
            calls: vec![],
            orders: Default::default(),
            comparison: None,
            predicates: vec![],
            lemmas: vec![],
            lemma_goal: None,
            conditions: Conditions::default(),
            read: None,
            locals: track.then(Vec::new),
            trace: track.then(trace::Plan::default),
        }
    }
    pub fn fresh(&mut self, sort: Sort) -> V {
        self.conditions.fresh(sort)
    }
    pub fn fresh_length(
        &mut self,
        value: &mut Term,
        facts: &mut Vec<V>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let Term::Seq(xs) = value else {
            return Err(error(pos, "expected a vector"));
        };
        xs.len = self.fresh(Sort::Int);
        facts.push(xs.len.between(0, i64::MAX));
        Ok(())
    }

    // At a loop head or after a mutable call, only the machine type and
    // sequence length survive. Earlier facts still name the old symbols.
    pub fn fresh_version(
        &mut self,
        name: &str,
        value: &mut Term,
        facts: &mut Vec<V>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        match value {
            Term::Word(t, x) => {
                *x = self.fresh(Sort::Int);
                facts.push(machine::range(t, x));
            }
            Term::Int(x) => {
                *x = self.fresh(Sort::Int);
                facts.push(x.between(i64::MIN, i64::MAX));
            }
            Term::Bool(x) => *x = self.fresh(Sort::Bool),
            Term::Seq(xs) => {
                xs.data = self.fresh(Sort::Array);
                xs.counts = xs.data.counts(&xs.len);
                facts.extend(xs.element_range(self));
            }
            _ => {
                return Err(error(
                    pos,
                    format!("unsupported write-back type for {name}"),
                ));
            }
        }
        self.labels.version(name, value);
        Ok(())
    }
    pub fn mark(&self) -> usize {
        self.conditions.goals.len()
    }
    pub fn site(&mut self, first: usize, position: Position, action: &'static str) {
        let end = self.mark();
        if let Some(trace) = &mut self.trace
            && first < end
        {
            trace.sites.push(trace::Site {
                action,
                position,
                first,
                end,
            });
        }
    }
    pub fn share_sequence(&mut self, seq: &mut Seq) {
        self.conditions.define(&mut seq.data, Sort::Array);
        self.conditions.define(&mut seq.counts, Sort::Array);
    }
    pub fn share(&mut self, term: &mut Term) {
        match term {
            Term::Seq(seq) => self.share_sequence(seq),
            Term::Int(x) | Term::Word(_, x) | Term::Element(_, x) => {
                self.conditions.define(x, Sort::Int)
            }
            Term::Bool(x) => self.conditions.define(x, Sort::Bool),
            _ => (),
        }
    }
    pub fn prove(&mut self, state: &State, pos: Position, kind: &'static str, goal: &V) -> usize {
        let started = self.profile.then(std::time::Instant::now);
        let id = self.conditions.goals.len();
        if let Some(trace) = &mut self.trace {
            trace.premises.push(state.origins.clone());
        }
        if let Some(locals) = &mut self.locals {
            locals.push(state.vars.clone());
        }
        self.conditions
            .push(pos.line, pos.column, kind, &state.facts, goal);
        if let Some(t) = started {
            self.emit_ns += t.elapsed().as_nanos() as u64;
        }
        id
    }
    pub fn require(
        &mut self,
        state: &mut State,
        caller: Option<Position>,
        goal: V,
        kind: &'static str,
        slot: usize,
    ) {
        let origin = if let Some(at) = caller {
            let operation = self.prove(state, at, kind, &goal);
            if let Some(trace) = &mut self.trace {
                trace.discharges.insert(operation, slot);
            }
            Origin::Goal(operation)
        } else {
            Origin::Precondition { kind, slot }
        };
        state.assume(goal, Some(origin));
    }
    pub fn check(
        self,
        project: &crate::modules::Project<'_>,
        owner: usize,
        f: &Function<'_>,
        caller: Option<Call<'_>>,
    ) -> Result<Option<read::EntryRead>, Diagnostic> {
        project
            .contracts
            .borrow_mut()
            .check(project, owner, f, caller, self)
    }
    pub(super) fn z3(
        conditions: &Conditions,
        body: Option<(&Solver, &Function<'_>)>,
        name: &str,
        pending: &[usize],
    ) -> Result<(), Diagnostic> {
        let Some(&first) = pending.first() else {
            return Ok(());
        };
        let host = body.map(|(solver, _)| solver);
        let position = |id: usize| {
            let goal = &conditions.goals[id];
            Position {
                line: goal.line,
                column: goal.column,
            }
        };
        let fail = |reason: &str| {
            error(
                position(first),
                format!("{name}: verification unavailable ({reason})"),
            )
            .with_proof_state(goals::state(conditions, host, &conditions.goals[first]))
        };
        let input = conditions.smt(pending).map_err(|e| fail(&e.to_string()))?;
        let output = run_z3(&input).map_err(|e| fail(&format!("z3: {e}")))?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        let mut lines = stdout.lines();
        for &id in pending {
            let pos = position(id);
            let kind = &conditions.goals[id].kind;
            let unresolved = |message| {
                error(pos, message).with_proof_state(goals::state(
                    conditions,
                    host,
                    &conditions.goals[id],
                ))
            };
            match lines.next() {
                Some("unsat") => (),
                Some("sat") => {
                    let mut why = format!("{name}: cannot prove {kind}");
                    if let Some(example) = counterexample::find(body, &conditions.goals[id]) {
                        why.push_str(&format!("\n  counterexample: {example}"));
                    }
                    return Err(unresolved(why));
                }
                Some(reason) => {
                    return Err(unresolved(format!("{name}: {kind} unresolved ({reason})")));
                }
                None => return Err(fail("missing solver verdict")),
            }
        }
        if !output.status.success() || !output.stderr.is_empty() || lines.next().is_some() {
            return Err(fail("unexpected z3 response"));
        }
        Ok(())
    }

    pub(super) fn coefficients(input: &str) -> anyhow::Result<String> {
        let out = run_z3(input)?;
        anyhow::ensure!(
            out.status.success() && out.stderr.is_empty(),
            "Z3 failed to supply coefficients"
        );
        Ok(String::from_utf8(out.stdout)?)
    }
}

#[cfg(not(feature = "compiler"))]
fn run_z3(_: &str) -> std::io::Result<std::process::Output> {
    Err(std::io::Error::new(
        std::io::ErrorKind::Unsupported,
        "external solvers require the native compiler",
    ))
}

#[cfg(feature = "compiler")]
fn run_z3(input: &str) -> std::io::Result<std::process::Output> {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let mut child = Command::new("z3")
        .args(["-in", "-smt2", "-T:15"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
        let output = child.wait_with_output();
        writer.join().unwrap()?;
        output
    })
}
