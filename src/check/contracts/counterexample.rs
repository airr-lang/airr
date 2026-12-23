//! Diagnostics only. Re-evaluate the exact SSA definitions, entry facts and
//! failed goal. Never turn exhaustion or an unknown value into proof.
use super::*;
use crate::value::RustNumber;
use airr_proof_ir::vc::float::Step;
use airr_proof_ir::vc::{Goal, Node::*};

const MAX_CASES: usize = 16_384;

struct Parameter {
    ty: Ty,
    old: V,
    new: Option<V>,
}

fn scalar(t: &Term, pos: Position) -> Option<(&Ty, &V)> {
    match t {
        Term::Float(Format::F32, x, _) => Some((&Ty::RustNumber(RustNumber::F32), x)),
        Term::Float(Format::F64, x, _) => Some((&Ty::F64, x)),
        _ => machine::integer(t, pos).ok(),
    }
}

fn display(ty: &Ty, x: i128) -> String {
    match float::width(ty) {
        Some(fmt) => fmt.display(x),
        None => x.to_string(),
    }
}

// Only loop-free bodies without calls have a concrete expression for every
// write. A fresh loop or call symbol might describe an unreachable state.
pub(super) struct Snapshot {
    start: usize,
    parameters: Vec<Parameter>,
    result: Option<(Ty, V)>,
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
            Term::Bool(x) => Some((Ty::Bool, x.clone())),
            Term::Unit => None,
            _ => {
                let (ty, x) = scalar(result, f.pos)?;
                Some((ty.clone(), x.clone()))
            }
        };
        let parameters = f
            .parameters
            .iter()
            .map(|p| {
                let (ty, old) = scalar(verifier.old.get(p.name)?, f.pos)?;
                let (exit_ty, new) = scalar(exit.get(p.name)?, f.pos)?;
                if ty != exit_ty {
                    return None;
                }
                // Joins may introduce a new SSA alias even for an unchanged input.
                let written = p.mutable || verifier.checked.reassigned.contains(p.name);
                Some(Parameter {
                    ty: ty.clone(),
                    old: old.clone(),
                    new: written.then(|| new.clone()),
                })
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
        for ((p, param), (_, x)) in f.parameters.iter().zip(&self.parameters).zip(&run.values) {
            let name = p.name;
            let x = display(&param.ty, *x);
            if param.new.is_some() {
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
            for (p, param) in f.parameters.iter().zip(&self.parameters) {
                if let Some(new) = &param.new {
                    let value = run.scalar(&param.ty, new)?;
                    args.push(format!("{}={value}", p.name));
                }
            }
            if let Some((ty, result)) = &self.result {
                if *ty == Ty::Bool {
                    args.push(format!("result={}", run.eval(result, 96)? != 0));
                } else {
                    args.push(format!("result={}", run.scalar(ty, result)?));
                }
            }
            for step in run.steps.iter().take(6) {
                if let Some(value) = run.eval(&step.result, 96) {
                    args.push(format!(
                        "{:?} RNE at {}:{} = {}",
                        step.op,
                        step.line,
                        step.column,
                        step.format.display(value)
                    ));
                }
            }
        }
        (!args.is_empty()).then(|| args.join(", "))
    }
}

struct Replay<'a> {
    vc: &'a Conditions,
    steps: &'a [Step],
    values: Vec<(usize, i128)>,
    fuel: usize,
}

// Diagnostics only. A symbolic operand has no concrete sample value.
#[cfg(feature = "compiler")]
pub(super) fn closed_integer(vc: &Conditions, term: &V) -> Option<i128> {
    if term.ty() != Sort::Int {
        return None;
    }
    Replay {
        vc,
        steps: &[],
        values: vec![],
        fuel: 512,
    }
    .eval(term, 96)
}

impl Replay<'_> {
    fn scalar(&mut self, ty: &Ty, x: &V) -> Option<String> {
        let value = self.eval(x, 96)?;
        if let Some(fmt) = float::width(ty) {
            return Some(fmt.display(value));
        }
        (machine::min(ty)..=machine::max(ty))
            .contains(&value)
            .then(|| value.to_string())
    }

    // All terms have already been sort checked. Encode booleans as 0 and 1.
    fn eval(&mut self, x: &V, depth: u8) -> Option<i128> {
        self.fuel = self.fuel.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        let term = self.vc.unfold_alias(x);
        let mut get = |a| self.eval(a, depth);
        Some(match term.node() {
            Int(n) => *n,
            Bool(b) => i128::from(*b),
            Var(id, _) => {
                if let Some((_, n)) = self.values.iter().find(|(i, _)| i == id) {
                    *n
                } else {
                    // A symbolic class constraint can overapproximate the
                    // result. Only report an actual, stepwise rounded witness.
                    let step = self.steps.iter().find(|s| s.result == *term)?;
                    let a = self.eval(&step.left, depth)?;
                    let b = match &step.right {
                        Some(value) => self.eval(value, depth)?,
                        None => 0,
                    };
                    if let Some(c) = &step.addend {
                        step.format.fused(a, b, self.eval(c, depth)?)
                    } else {
                        step.format.evaluate(step.op, a, b)
                    }
                }
            }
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
    fn new(param: &Parameter, goal: &Goal, samples: &[i128]) -> Option<Self> {
        if let Some(fmt) = float::width(&param.ty) {
            let inf = fmt.infinity();
            let (one, midpoint) = match fmt {
                Format::F32 => (0x3f80_0000, 0x4b80_0000),
                Format::F64 => (0x3ff0_0000_0000_0000, 0x4340_0000_0000_0000),
            };
            let mut xs = vec![
                0,
                -1,
                inf + 1,
                inf,
                -inf - 1,
                one,
                -one - 1,
                midpoint,
                inf - 1,
                -inf,
                1,
                -2,
            ];
            for &n in samples {
                if (-inf - 1..=inf + 1).contains(&n) && !xs.contains(&n) {
                    xs.push(n);
                }
            }
            return Some(Self::Samples(xs));
        }
        let (lo, hi) = machine::literal_bounds(
            &param.old,
            &goal.facts,
            machine::min(&param.ty),
            machine::max(&param.ty),
        );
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

pub(super) fn find(body: Option<(&Solver, Option<&Function<'_>>)>, goal: &Goal) -> Option<String> {
    let (solver, Some(f)) = body? else {
        return None;
    };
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
            .is_some_and(|(ty, _)| *ty == Ty::Bool)
    {
        samples.extend([0, 1, -1]);
        collect_literals(&goal.conclusion, &mut samples);
        for fact in &goal.facts {
            collect_literals(fact, &mut samples);
        }
    }
    let mut run = Replay {
        vc: &solver.conditions,
        steps: &solver.floats.steps,
        values: vec![],
        fuel: 500_000,
    };
    let mut ranges = Vec::new();
    let mut size = 1usize;
    for param in &snapshot.parameters {
        let Var(id, _) = param.old.node() else {
            return None;
        };
        let candidates = Candidates::new(param, goal, &samples)?;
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
