//! Diagnostics only. Re-evaluate the exact SSA definitions, entry facts and
//! failed goal. Never turn exhaustion or an unknown value into proof.
use super::*;
use airr_proof_ir::vc::{Goal, Node::*};

const MAX_CASES: usize = 16_384;

// Only loop-free bodies without calls have a concrete expression for every
// write. A fresh loop or call symbol might describe an unreachable state.
pub(super) struct Snapshot {
    start: usize,
    parameters: Vec<(V, Option<V>)>,
    result: Option<V>,
}

impl Snapshot {
    pub(super) fn capture(
        f: &Function<'_>,
        start: usize,
        verifier: &Verifier<'_, '_>,
        exit: &Env,
        result: &Term,
    ) -> Option<Self> {
        let result = match result {
            Term::Bool(x) | Term::Int(x) => Some(x.clone()),
            Term::Unit => None,
            _ => return None,
        };
        let parameters = f
            .parameters
            .iter()
            .map(|p| {
                let (Term::Int(old), Term::Int(new)) =
                    (verifier.old.get(p.name)?, exit.get(p.name)?)
                else {
                    return None;
                };
                // Joins may introduce a new SSA alias even for an unchanged input.
                let written = p.mutable || verifier.checked.reassigned.contains(p.name);
                Some((old.clone(), written.then(|| new.clone())))
            })
            .collect::<Option<_>>()?;
        Some(Self {
            start,
            parameters,
            result,
        })
    }

    fn describe(&self, run: &mut Replay<'_>, f: &Function<'_>, goal: &Goal) -> Option<String> {
        let mut args = Vec::new();
        for ((p, (_, new)), (_, x)) in f.parameters.iter().zip(&self.parameters).zip(&run.values) {
            let name = p.name;
            if new.is_some() {
                args.push(format!("old({name})={x}"));
            } else {
                args.push(format!("{name}={x}"));
            }
        }
        if let Some((_, i)) = run.values.get(self.parameters.len()) {
            let clause = f
                .contract
                .ensures
                .iter()
                .find(|c| (c.pos.line, c.pos.column) == (goal.line, goal.column))?;
            let (name, _) = clause.quantifier.as_ref()?;
            args.push(format!("{name}={i}"));
        }
        // A failing operation has no return value or final write-back.
        if goal.kind == "ensures" {
            for (p, (_, new)) in f.parameters.iter().zip(&self.parameters) {
                if let Some(new) = new {
                    let value = i64::try_from(run.eval(new, 96)?).ok()?;
                    args.push(format!("{}={value}", p.name));
                }
            }
            if let Some(result) = &self.result {
                let value = i64::try_from(run.eval(result, 96)?).ok()?;
                if result.ty() == Sort::Bool {
                    args.push(format!("result={}", value != 0));
                } else {
                    args.push(format!("result={value}"));
                }
            }
        }
        (!args.is_empty()).then(|| args.join(", "))
    }
}

struct Replay<'a> {
    vc: &'a Conditions,
    values: Vec<(usize, i128)>,
    fuel: usize,
}

impl Replay<'_> {
    // All terms have already been sort checked. Encode booleans as 0 and 1.
    fn eval(&mut self, x: &V, depth: u8) -> Option<i128> {
        self.fuel = self.fuel.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        let term = self.vc.unfold_alias(x);
        let mut get = |a| self.eval(a, depth);
        Some(match term.node() {
            Int(n) => *n,
            Bool(b) => i128::from(*b),
            Var(id, _) => self.values.iter().find(|(i, _)| i == id)?.1,
            Add(a, b) => get(a)?.checked_add(get(b)?)?,
            Sub(a, b) => get(a)?.checked_sub(get(b)?)?,
            Mul(a, b) => get(a)?.checked_mul(get(b)?)?,
            DivPos(a, k) => get(a)?.div_euclid(i128::from(k.get())),
            Div(a, b) => get(a)?.checked_div_euclid(get(b)?)?,
            Lt(a, b) => i128::from(get(a)? < get(b)?),
            Le(a, b) => i128::from(get(a)? <= get(b)?),
            Eq(a, b) => i128::from(get(a)? == get(b)?),
            And(a, b) => i128::from(get(a)? != 0 && get(b)? != 0),
            Or(a, b) => i128::from(get(a)? != 0 || get(b)? != 0),
            Implies(a, b) => i128::from(get(a)? == 0 || get(b)? != 0),
            Not(a) => i128::from(get(a)? == 0),
            If(c, a, b) => {
                if get(c)? != 0 {
                    get(a)?
                } else {
                    get(b)?
                }
            }
            _ => return None,
        })
    }

    fn refutes(&mut self, goal: &Goal) -> Option<bool> {
        for fact in &goal.facts {
            if self.eval(fact, 96)? == 0 {
                return Some(false);
            }
        }
        let All(id, body) = goal.conclusion.node() else {
            return Some(self.eval(&goal.conclusion, 96)? == 0);
        };
        let Implies(bounds, _) = body.node() else {
            return None;
        };
        let And(a, b) = bounds.node() else {
            return None;
        };
        let (Le(lo, _), Lt(_, hi)) = (a.node(), b.node()) else {
            return None;
        };
        let (lo, hi) = (self.eval(lo, 96)?, self.eval(hi, 96)?);
        // Keep a failing quantifier index for the diagnostic.
        self.values.push((*id, lo));
        for i in lo..hi {
            self.values.last_mut()?.1 = i;
            if self.eval(body, 96)? == 0 {
                return Some(true);
            }
        }
        self.values.pop();
        Some(false)
    }
}

// When the domain is wide, try small values, its endpoints and constants
// from the failed goal. For example, a - b == 9 * k suggests trying b=9.
fn collect_literals(x: &V, samples: &mut Vec<i128>) {
    if samples.len() >= 16 {
        return;
    }
    match x.node() {
        Int(n) if !samples.contains(n) => samples.push(*n),
        Add(a, b)
        | Sub(a, b)
        | Mul(a, b)
        | Lt(a, b)
        | Le(a, b)
        | Eq(a, b)
        | And(a, b)
        | Or(a, b)
        | Implies(a, b) => {
            collect_literals(a, samples);
            collect_literals(b, samples);
        }
        Not(a) => collect_literals(a, samples),
        _ => (),
    }
}

enum Candidates {
    Interval(i128, usize),
    Samples(Vec<i128>),
}

impl Candidates {
    fn new(x: &V, goal: &Goal, samples: &[i128]) -> Option<Self> {
        let (lo, hi) = machine::literal_bounds(x, &goal.facts, i64::MIN.into(), i64::MAX.into());
        if lo > hi {
            return None;
        }
        if samples.is_empty() || hi - lo < MAX_CASES as i128 {
            return Some(Self::Interval(lo, usize::try_from(hi - lo + 1).ok()?));
        }
        let mut xs = Vec::new();
        for n in samples.iter().copied().chain([lo, hi]) {
            if (lo..=hi).contains(&n) && !xs.contains(&n) {
                xs.push(n);
            }
        }
        Some(Self::Samples(xs))
    }

    fn len(&self) -> usize {
        match self {
            Self::Interval(_, n) => *n,
            Self::Samples(xs) => xs.len(),
        }
    }

    fn at(&self, n: usize) -> i128 {
        match self {
            Self::Interval(lo, _) => lo + n as i128,
            Self::Samples(xs) => xs[n],
        }
    }
}

pub(super) fn find(body: Option<(&Solver, &Function<'_>)>, goal: &Goal) -> Option<String> {
    let (solver, f) = body?;
    let snapshot = solver.replay.as_ref()?;
    if goal.operation < snapshot.start
        || !matches!(
            goal.kind.as_str(),
            "ensures"
                | "absence of integer overflow"
                | "nonnegative dividend"
                | "nonzero divisor"
                | "positive divisor"
                | "absence of signed division overflow"
        )
    {
        return None;
    }
    // Preserve bounded enumeration for boolean predicates.
    let mut samples = Vec::new();
    if goal.kind != "ensures"
        || !snapshot
            .result
            .as_ref()
            .is_some_and(|x| x.ty() == Sort::Bool)
    {
        samples.extend([0, 1, -1]);
        collect_literals(&goal.conclusion, &mut samples);
        for fact in &goal.facts {
            collect_literals(fact, &mut samples);
        }
    }
    let mut run = Replay {
        vc: &solver.conditions,
        values: vec![],
        fuel: 500_000,
    };
    let mut ranges = Vec::new();
    let mut size = 1usize;
    for (x, _) in &snapshot.parameters {
        let Var(id, _) = x.node() else { return None };
        let candidates = Candidates::new(x, goal, &samples)?;
        size = size.saturating_mul(candidates.len());
        ranges.push(candidates);
        run.values.push((*id, 0));
    }
    for mut n in 0..size.min(MAX_CASES) {
        for ((_, value), candidates) in run.values.iter_mut().zip(&ranges).rev() {
            *value = candidates.at(n % candidates.len());
            n /= candidates.len();
        }
        if run.refutes(goal)? {
            return snapshot.describe(&mut run, f, goal);
        }
    }
    None
}
