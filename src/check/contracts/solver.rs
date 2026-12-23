//! Generate obligations only from checked operators and compiler-generated
//! identifiers. Neither source text nor user names are SMT commands.
use super::*;

#[derive(Default)]
pub(super) struct Solver {
    // Sample postconditions normally point at the declaration. Keep the
    // concrete call site for diagnostics without changing the VC archive.
    #[cfg(feature = "compiler")]
    pub(super) sample_at: Option<Position>,
    pub(super) floats: airr_proof_ir::vc::float::Model,
    pub(super) float_domains: Vec<airr_proof_ir::vc::float::reduction::Domain>,
    pub(super) real_method: Option<airr_proof_ir::vc::float::real::Method>,
    pub(super) labels: goals::Labels,
    pub(super) replay: Option<counterexample::Snapshot>,
    profile: bool,
    pub(super) emit_ns: u64,
    pub(super) stability: std::collections::BTreeMap<String, Vec<stability::Effect>>,
    pub(super) calls: Vec<call::Use>,
    pub(super) orders: std::collections::BTreeMap<String, V>,
    pub(super) comparison: Option<order::Instance>,
    pub(super) record_law: Option<observations::Instance>,
    pub(super) predicates: Vec<predicate::Use>,
    pub(super) lemmas: Vec<lemma::Use>,
    pub(super) theorem: Option<lemma::Theorem>,
    pub(super) integer_theorems: Vec<lemma::Theorem>,
    pub(super) indexed: bool,
    // Unsigned literal or SSA operand shifted by one SSA value. A solver owns
    // one set of bindings, so an id cannot name a different iteration or call.
    pub(super) shifts: HashMap<(V, usize, u32, bool), (V, Position)>,
    pub(super) views: record::Views,
    // Explicit integer and order proofs must have replayable evidence
    // even if the caller permits fallback for ordinary program checks.
    pub(super) native_steps: HashSet<usize>,
    // Diagnostic only. Running out of optional hints never alters a VC.
    pub(super) auto_limits: Vec<(Position, usize)>,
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
            #[cfg(feature = "compiler")]
            sample_at: None,
            floats: Default::default(),
            float_domains: vec![],
            real_method: None,
            labels: goals::Labels::default(),
            replay: None,
            profile: cfg.vc_profile,
            emit_ns: 0,
            stability: Default::default(),
            calls: vec![],
            orders: Default::default(),
            comparison: None,
            record_law: None,
            predicates: vec![],
            lemmas: vec![],
            theorem: None,
            integer_theorems: vec![],
            indexed: false,
            shifts: HashMap::new(),
            views: record::Views::default(),
            auto_limits: Vec::new(),
            native_steps: HashSet::new(),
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
            Term::Unit => (),
            Term::Tuple(fields) => {
                for field in fields {
                    self.fresh_version(name, field, facts, pos)?;
                }
            }
            Term::Word(t, x) => {
                *x = self.fresh(Sort::Int);
                facts.push(machine::range(t, x));
            }
            Term::Int(x) => {
                *x = self.fresh(Sort::Int);
                facts.push(x.between(i64::MIN, i64::MAX));
            }
            Term::Bool(x) => *x = self.fresh(Sort::Bool),
            Term::Float(fmt, ..) => *value = self.fresh_float(*fmt, facts),
            Term::Element(_, id) => *id = self.fresh(Sort::Int),
            _ if let Some(shape) = value.choice() => {
                *value = self.fresh_choice(facts, shape);
            }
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
        if self.indexed {
            return;
        }
        self.conditions.define(&mut seq.data, Sort::Array);
        self.conditions.define(&mut seq.counts, Sort::Array);
    }
    pub fn share(&mut self, term: &mut Term) {
        // A global definition cannot depend on a locally bound index.
        if self.indexed {
            return;
        }
        match term {
            Term::Seq(seq) => self.share_sequence(seq),
            Term::Float(_, rank, bits) => {
                for x in [rank, bits] {
                    if matches!(x.node(), airr_proof_ir::vc::Node::If(..)) {
                        self.conditions.define(x, Sort::Int);
                    }
                }
            }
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
        if kind != airr_proof_ir::vc::float::DECIDE {
            self.conditions.goals[id]
                .facts
                .extend_from_slice(&self.views.ranges);
            self.conditions.goals[id]
                .facts
                .extend_from_slice(&self.floats.facts);
        }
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
        mut self,
        project: &crate::modules::Project<'_>,
        owner: usize,
        f: &Function<'_>,
        caller: Option<Call<'_>>,
    ) -> Result<Option<read::EntryRead>, Diagnostic> {
        let limits = std::mem::take(&mut self.auto_limits);
        project
            .contracts
            .borrow_mut()
            .check(project, owner, f, caller, self)
            .map_err(|mut diagnostic| {
                if let Some((_, n)) = limits.iter().find(|(pos, _)| *pos == diagnostic.pos) {
                    diagnostic
                        .message
                        .push_str(&format!("\n  auto search attempt limit reached ({n})"));
                }
                diagnostic
            })
    }
    pub(super) fn z3(
        conditions: &Conditions,
        body: Option<(&Solver, Option<&Function<'_>>)>,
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
        let failed_goal = |id: usize, reason: &str| {
            let goal = &conditions.goals[id];
            let mut why = format!("{name}: cannot prove {}{reason}", goal.kind);
            if let Some(example) = counterexample::find(body, goal) {
                why.push_str(&format!("\n  counterexample: {example}"));
            }
            error(position(id), why).with_proof_state(goals::state(conditions, host, goal))
        };
        let fail =
            |reason: &str| failed_goal(first, &format!(" (verification unavailable: {reason})"));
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
                Some("sat") => return Err(failed_goal(id, "")),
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
