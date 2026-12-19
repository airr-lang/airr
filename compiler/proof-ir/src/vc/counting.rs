//! Check proposed operation counts against the program's typed loop and
//! every runtime event. The archive supplies only proofs. A successful
//! termination VC alone says nothing about an exact iteration count.
use super::{Conditions, Node, Proof, RangeCost, Sort, V};
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};

#[derive(Serialize)]
pub struct Interval {
    pub call: usize,
    pub low: V,
    pub high: V,
    pub cost: RangeCost,
}

#[derive(Serialize)]
pub enum Action {
    Compare,
    Swap,
    // The compiler instantiates an already checked leaf with this call's
    // actual arguments. It never uses an archive-supplied callee summary.
    Call(Interval),
}

#[derive(Serialize)]
pub struct Event {
    pub path: Vec<V>,
    pub action: Action,
}

#[derive(Serialize)]
pub struct Loop {
    pub initial: V,
    pub head: V,
    pub next: V,
    pub guard: V,
    pub path: Vec<V>,
    pub body_start: usize,
    pub body_end: usize,
    pub events: Vec<Event>,
}

#[derive(Serialize)]
pub struct Sum {
    pub length: V,
    pub subtract: i128,
    pub coefficients: RangeCost,
}

#[derive(Serialize)]
pub struct Model {
    pub initial: V,
    pub limit: V,
    pub step: i8,
    pub continue_if: Option<V>,
    pub direct: RangeCost,
    pub calls: Vec<Interval>,
    pub sum: Option<Sum>,
}

#[derive(Serialize)]
pub struct Target {
    pub program: Loop,
    pub model: Model,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub binding: String,
    pub steps: Vec<Proof>,
}

impl Loop {
    // Read only executable events, with costs obtained from the independently
    // verified leaf procedures. No model or proposed total is in scope.
    fn linear_rate(&self) -> Result<RangeCost> {
        ensure!(!self.events.is_empty(), "missing linear charge");
        let mut rates = RangeCost::default();
        for event in &self.events {
            let Action::Call(actual) = &event.action else {
                anyhow::bail!("nonlinear range charge");
            };
            rates.exact = rates
                .exact
                .checked_add(actual.cost.exact)
                .context("comparison count overflow")?;
            rates.upper = rates
                .upper
                .checked_add(actual.cost.upper)
                .context("swap count overflow")?;
        }
        Ok(rates)
    }
}

impl Target {
    // Only the original SSA definitions are in scope. In particular the
    // proposed count, loop invariant, and exit facts are never premises.
    fn obligations(&self, source: &Conditions) -> Result<(Conditions, String)> {
        let p = &self.program;
        let m = &self.model;
        // The counter at the head must be arbitrary. Bounds may mention
        // inputs but never a value introduced by the body or the head.
        let Node::Var(head, Sort::Int) = p.head.node() else {
            anyhow::bail!("missing fresh counter")
        };
        ensure!(
            source
                .bindings
                .get(*head)
                .is_some_and(|b| b.value.is_none()),
            "defined counter"
        );
        for endpoint in [&m.initial, &m.limit] {
            ensure!(
                matches!(endpoint.node(), Node::Int(_))
                    || matches!(endpoint.node(), Node::Var(i, Sort::Int) if i < head && source.bindings[*i].value.is_none()),
                "expected fixed range input"
            );
        }
        ensure!(matches!(m.step, -1 | 1), "expected unit stride");
        ensure!(
            p.body_start == 0 && p.body_end == p.events.len(),
            "unaccounted runtime event"
        );
        let mut vc = Conditions {
            bindings: source.bindings.clone(),
            goals: vec![],
        };
        let mut goal = |kind, facts: &[V], claim: V| vc.push(1, 1, kind, facts, &claim);
        let remaining = |x: &V| {
            if m.step == 1 {
                m.limit.minus(x)
            } else {
                x.minus(&m.limit)
            }
        };
        let zero = V::from(0);
        let active = std::slice::from_ref(&p.guard);
        goal("initial counter", &[], p.initial.eqv(&m.initial));
        // An enclosing branch may skip the loop only for an empty range.
        for condition in &p.path {
            goal(
                "entry path",
                &[zero.lt(remaining(&m.initial))],
                condition.clone(),
            );
        }
        goal("active interval", active, zero.lt(remaining(&p.head)));
        let empty = remaining(&p.head).le(&zero);
        if let Some(extra) = &m.continue_if {
            ensure!(
                matches!(p.guard.node(), Node::And(a,b) if extra == a || extra == b),
                "unrelated stopping condition"
            );
            goal("empty or stopped", &[p.guard.not()], empty.or(extra.not()));
        } else {
            goal("empty at exit", &[p.guard.not()], empty);
        }
        goal(
            "one iteration",
            active,
            remaining(&p.next).plus(1).eqv(remaining(&p.head)),
        );
        // Establish the near endpoint by induction. The guard supplies
        // only the far endpoint, e.g. i < len says nothing about i >= 0.
        let progress = |x: &V| {
            if m.step == 1 {
                m.initial.le(x)
            } else {
                x.le(&m.initial)
            }
        };
        let body = &[p.guard.clone(), progress(&p.head)];
        goal("initial progress", &[], progress(&p.initial));
        goal("preserve progress", body, progress(&p.next));
        let mut path = p.path.clone();
        path.push(p.guard.clone());
        let mut direct = RangeCost::default();
        let mut calls = m.calls.iter();
        for event in &p.events {
            ensure!(event.path.starts_with(&path), "event outside counted body");
            match &event.action {
                // A conditional swap contributes at most one on any path.
                Action::Swap => direct.upper += 1,
                _ if event.path != path => anyhow::bail!("conditional exact charge"),
                Action::Compare => direct.exact += 1,
                Action::Call(actual) => {
                    let term = calls.next().context("missing invocation")?;
                    ensure!(
                        term.call == actual.call && term.cost == actual.cost,
                        "wrong call charge"
                    );
                    goal("call lower endpoint", active, term.low.eqv(&actual.low));
                    goal("call upper endpoint", active, term.high.eqv(&actual.high));
                    if let Some(sum) = &m.sum {
                        // Increasing loops visit 0..n-1, decreasing loops
                        // n-1..1. The omitted zero term costs nothing.
                        let index = p.head.minus(sum.subtract).minus(i32::from(m.step < 0));
                        goal("nonnegative index", body, zero.le(&index));
                        goal(
                            "linear charge",
                            active,
                            actual.high.minus(&actual.low).eqv(index),
                        );
                    }
                }
            }
        }
        ensure!(
            calls.next().is_none() && direct == m.direct,
            "unmatched operation count"
        );
        let series = if let Some(sum) = &m.sum {
            ensure!(sum.subtract >= 0, "negative size shift");
            let (lo, hi) = if m.step == 1 {
                (&m.initial, &m.limit)
            } else {
                (&m.limit, &m.initial)
            };
            goal(
                "summation start",
                &[],
                lo.eqv(V::from(sum.subtract).plus(i32::from(m.step < 0))),
            );
            goal("summation limit", &[], hi.eqv(&sum.length));
            // Pad unvisited iterations with zero. This preserves the two
            // inequalities, but it never certifies an exact total.
            Some(
                p.linear_rate()?
                    .check_series(sum.coefficients, m.continue_if.is_some())?,
            )
        } else {
            None
        };
        // The linear branch steps alone cannot distinguish two rates or a
        // change from an exact induction to a padded upper bound.
        let binding = super::digest(&serde_json::to_vec(&(&vc.bindings, self, series))?);
        Ok((vc, binding))
    }

    pub fn prove(&self, source: &Conditions) -> Result<Certificate> {
        let (vc, binding) = self.obligations(source)?;
        let checked = vc.validated()?;
        let mut steps = Vec::new();
        for (i, g) in vc.goals.iter().enumerate() {
            let proof = checked.prove_cases(i).with_context(|| g.kind.clone())?;
            checked.verify(i, &proof)?;
            steps.push(proof);
        }
        Ok(Certificate { binding, steps })
    }

    pub fn verify(&self, source: &Conditions, proof: &Certificate) -> Result<()> {
        let (vc, binding) = self.obligations(source)?;
        ensure!(proof.binding == binding, "stale counting certificate");
        ensure!(
            vc.goals.len() == proof.steps.len(),
            "wrong counting proof length"
        );
        let checked = vc.validated()?;
        for (i, part) in proof.steps.iter().enumerate() {
            ensure!(
                matches!(part, Proof::Cases(_)),
                "expected counting branch proof"
            );
            checked
                .verify(i, part)
                .with_context(|| vc.goals[i].kind.clone())?;
        }
        Ok(())
    }
}
