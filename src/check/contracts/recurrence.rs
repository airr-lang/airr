//! Suggest a recurrence and independently bind its symbols to the original
//! SSA values. Only the proof checker can accept a proposed recurrence.
use super::{trace::*, *};
use airr_proof_ir::vc::{Node, RangeCost, counting};
use serde::Serialize;

#[derive(Clone, Serialize)]
#[serde(rename_all = "snake_case")]
enum Size {
    Constant(i128),
    Parameter(String),
    Length(String),
    Counter,
}

#[derive(Clone, Default, Serialize)]
struct Cost {
    comparisons: usize,
    swaps_at_most: usize,
}

impl Cost {
    fn rates(&self) -> RangeCost {
        RangeCost {
            exact: self.comparisons,
            upper: self.swaps_at_most,
        }
    }
}

impl Size {
    fn resolve(&self, inputs: &Env, counter: Option<&V>) -> Option<V> {
        match self {
            Size::Constant(n) => Some(V::from(*n)),
            Size::Parameter(p) => match inputs.get(p)? {
                Term::Int(n) => Some(n.clone()),
                _ => None,
            },
            Size::Length(p) => match inputs.get(p)? {
                Term::Seq(xs) => Some(xs.len.clone()),
                _ => None,
            },
            Size::Counter => counter.cloned(),
        }
    }
}

#[derive(Clone, Serialize)]
struct Contribution {
    call: usize,
    // max(0, high - low) iterations of a checked leaf procedure.
    high: Size,
    low: Size,
    per_iteration: Cost,
}

// Starting at initial, stop at or past limit, otherwise charge the direct
// operations plus each contribution and continue with counter + step.
#[derive(Clone, Serialize)]
pub(super) struct Recurrence {
    pub(super) counter: String,
    initial: Size,
    limit: Size,
    step: i8,
    #[serde(skip_serializing_if = "Option::is_none")]
    continue_if: Option<V>,
    direct: Cost,
    calls: Vec<Contribution>,
}

impl Recurrence {
    // For an increasing range [l, len), the distances to l are 0..n-1
    // with n = len-l. For a decreasing range (l, len] they are n-1..1
    // with n = len-(l-1). The omitted zero term costs nothing. All
    // subtractions on sizes saturate at zero.
    fn sum(&self) -> Option<(&str, i128, Cost)> {
        if self.calls.is_empty() || self.direct.comparisons != 0 || self.direct.swaps_at_most != 0 {
            return None;
        }
        let (length, low, shift) = match (&self.initial, &self.limit, self.step) {
            (Size::Constant(l), Size::Length(length), 1) if *l >= 0 => (length, *l, *l),
            (Size::Length(length), Size::Constant(l), -1) if *l >= 1 => (length, *l, l - 1),
            _ => return None,
        };
        let mut rates = Cost::default();
        for term in &self.calls {
            if !matches!(term.high, Size::Counter)
                || !matches!(term.low, Size::Constant(l) if l == low)
            {
                return None;
            }
            rates.comparisons = rates
                .comparisons
                .checked_add(term.per_iteration.comparisons)?;
            rates.swaps_at_most = rates
                .swaps_at_most
                .checked_add(term.per_iteration.swaps_at_most)?;
        }
        Some((length, shift, rates))
    }

    pub(super) fn range_sum(&self) -> Option<serde_json::Value> {
        let (length, shift, rates) = self.sum()?;
        let coefficients = if self.continue_if.is_some() {
            serde_json::json!({"comparisons_at_most": rates.comparisons, "swaps_at_most":rates.swaps_at_most})
        } else {
            serde_json::json!(rates)
        };
        Some(serde_json::json!({
            "n":{"length":length,"subtract":shift},
            "basis":"n * (n - 1) / 2", "coefficients":coefficients,
            "step_source":"linear_cases", "induction":"core"
        }))
    }

    pub(super) fn report(&self, function: &str) -> Option<String> {
        let (input, shift, rates) = self.sum()?;
        let size = if shift == 0 {
            format!("{input}.len()")
        } else {
            format!("max(0, {input}.len() - {shift})")
        };
        let formula = |k| match k {
            0 => "0".to_owned(),
            1 => "n * (n - 1) / 2".to_owned(),
            _ => format!("{k} * n * (n - 1) / 2"),
        };
        let relation = if self.continue_if.is_some() {
            "<="
        } else {
            "="
        };
        Some(format!(
            "VC resources function={function} n={size} comparisons {relation} {} swaps <= {}",
            formula(rates.comparisons),
            formula(rates.swaps_at_most)
        ))
    }
}

// This is checked after the program-to-recurrence and induction proofs,
// including on replay. The report and archive are never used as premises.
pub(super) fn check_resources(
    resources: &crate::parser::resources::Resources<'_>,
    recurrence: Option<&Recurrence>,
) -> Result<(), Diagnostic> {
    use crate::parser::resources::{Limit, Metric};
    let (input, shift, rates) = recurrence.and_then(Recurrence::sum).ok_or_else(|| {
        error(
            resources.position,
            "cannot prove resource bounds: no verified range sum",
        )
    })?;
    if input != resources.parameter {
        return Err(error(
            resources.position,
            format!("resource length must refer to {input}.len()"),
        ));
    }
    for bound in &resources.bounds {
        let (metric, k) = match bound.metric {
            Metric::Comparisons => ("comparisons", rates.comparisons),
            Metric::Swaps => ("swaps", rates.swaps_at_most),
        };
        // The size in the checked sum is max(0, n - shift), shift >= 0.
        // Pair count is monotone on naturals, including n = 0 and n = 1.
        if k == 0 || (matches!(bound.limit, Limit::Pairs) && k == 1) {
            continue;
        }
        let mut why = format!("cannot prove resource bound for {metric}");
        if shift == 0 {
            let n = 4_u128;
            let pairs = n * (n - 1) / 2;
            let limit = match bound.limit {
                Limit::Zero => 0,
                Limit::Length => n,
                Limit::Pairs => pairs,
            };
            let verified = k as u128 * pairs;
            why.push_str(&format!(
                ": at n={n} the verified bound is {verified} > {limit}"
            ));
        }
        return Err(error(bound.position, why));
    }
    Ok(())
}

fn ordered(a: &V, b: &V) -> bool {
    a == b || matches!((a.node(), b.node()), (Node::Int(x), Node::Int(y)) if x <= y)
}

impl Verifier<'_, '_> {
    // Reconstruct the unnormalized event stream independently of interval
    // inference. In particular use the callee's original parameter bindings,
    // not the caller's proposed contribution.
    fn event(&self, event: &RuntimeCall) -> Option<counting::Event> {
        let action = match event.relation {
            Operation::Compare { .. } => counting::Action::Compare,
            Operation::Swap { .. } => counting::Action::Swap,
            Operation::Call { call } => {
                let site = self.solver.calls.get(call)?;
                let (owner, f) = self
                    .project
                    .function(*self.checked.calls.get(&site.position)?);
                let session = self.project.contracts.borrow();
                let leaf = session.verified(owner, f)?.recurrence.as_deref()?;
                if !leaf.calls.is_empty() || leaf.continue_if.is_some() {
                    return None;
                }
                let start = leaf.initial.resolve(&site.arguments, None)?;
                let stop = leaf.limit.resolve(&site.arguments, None)?;
                let (low, high) = if leaf.step == 1 {
                    (start, stop)
                } else {
                    (stop, start)
                };
                counting::Action::Call(counting::Interval {
                    call,
                    low,
                    high,
                    cost: leaf.direct.rates(),
                })
            }
        };
        Some(counting::Event {
            path: event.path.clone(),
            action,
        })
    }

    pub(super) fn count_target(&self, plan: &Plan, r: &Recurrence) -> Option<counting::Target> {
        let [round] = plan.loops.as_slice() else {
            return None;
        };
        let locals = self.solver.locals.as_ref()?;
        let counter = |id: usize| match locals.get(id)?.get(&r.counter)? {
            Term::Int(x) => Some(x.clone()),
            _ => None,
        };
        let head = counter(round.lower_bound)?;
        let program = counting::Loop {
            initial: counter(*round.entries.first()?)?,
            head: head.clone(),
            next: counter(round.decrease)?,
            guard: round.guard.clone(),
            path: round.path.clone(),
            body_start: round.body_call,
            body_end: round.end_call,
            events: plan
                .calls
                .iter()
                .map(|event| self.event(event))
                .collect::<Option<_>>()?,
        };
        let mut calls = vec![];
        for term in &r.calls {
            calls.push(counting::Interval {
                call: term.call,
                low: term.low.resolve(&self.old, Some(&head))?,
                high: term.high.resolve(&self.old, Some(&head))?,
                cost: term.per_iteration.rates(),
            });
        }
        let sum = match r.sum() {
            Some((name, subtract, rates)) => Some(counting::Sum {
                length: Size::Length(name.into()).resolve(&self.old, None)?,
                subtract,
                coefficients: rates.rates(),
            }),
            None => None,
        };
        let model = counting::Model {
            initial: r.initial.resolve(&self.old, None)?,
            limit: r.limit.resolve(&self.old, None)?,
            step: r.step,
            continue_if: r.continue_if.clone(),
            direct: r.direct.rates(),
            calls,
            sum,
        };
        Some(counting::Target { program, model })
    }

    fn size(&self, x: &V, counter: Option<&V>) -> Option<Size> {
        let x = self.solver.conditions.unfold_alias(x);
        if Some(x) == counter {
            return Some(Size::Counter);
        }
        if let Node::Int(n) = x.node() {
            return Some(Size::Constant(*n));
        }
        self.old.iter().find_map(|(name, term)| match term {
            Term::Seq(seq) if x == &seq.len => Some(Size::Length(name.clone())),
            Term::Int(v) if x == v && Some(name) != self.implicit.as_ref() => {
                Some(Size::Parameter(name.clone()))
            }
            _ => None,
        })
    }

    fn contribution(&self, call: usize, counter: &V) -> Option<Contribution> {
        let site = self.solver.calls.get(call)?;
        let id = self.checked.calls.get(&site.position)?;
        let (owner, f) = self.project.function(*id);
        let session = self.project.contracts.borrow();
        let leaf = session.verified(owner, f)?.recurrence.as_deref()?;
        if !leaf.calls.is_empty() || leaf.continue_if.is_some() {
            return None;
        }
        let actual = |size: &Size| match size {
            Size::Constant(_) => Some(size.clone()),
            Size::Parameter(p) => match site.arguments.get(p)? {
                Term::Int(v) => self.size(v, Some(counter)),
                _ => None,
            },
            Size::Length(p) => match site.arguments.get(p)? {
                Term::Seq(xs) => self.size(&xs.len, Some(counter)),
                _ => None,
            },
            Size::Counter => None,
        };
        let (low, high) = if leaf.step > 0 {
            (&leaf.initial, &leaf.limit)
        } else {
            (&leaf.limit, &leaf.initial)
        };
        Some(Contribution {
            call,
            high: actual(high)?,
            low: actual(low)?,
            per_iteration: leaf.direct.clone(),
        })
    }

    pub(super) fn recurrence(&self, plan: &Plan) -> Option<Recurrence> {
        // All counted operations must belong to this body, none to its
        // test (which runs one extra time), a sibling or a nested loop.
        let [round] = plan.loops.as_slice() else {
            return None;
        };
        if round.body_call != 0 || round.end_call != plan.calls.len() {
            return None;
        }
        if let Node::And(a, b) = round.guard.node() {
            // Either conjunct may bound the counter. Prefer a range that
            // composes with the callee, independent of the order of tests.
            let first = self.range(plan, round, a, Some(b));
            if first.as_ref().and_then(Recurrence::sum).is_some() {
                return first;
            }
            let second = self.range(plan, round, b, Some(a));
            if second.as_ref().and_then(Recurrence::sum).is_some() {
                return second;
            }
            return first.or(second);
        }
        self.range(plan, round, &round.guard, None)
    }

    fn range(
        &self,
        plan: &Plan,
        round: &Loop,
        bound_test: &V,
        continue_if: Option<&V>,
    ) -> Option<Recurrence> {
        let Node::Lt(a, b) = bound_test.node() else {
            return None;
        };
        let locals = self.solver.locals.as_ref()?;
        let entry = locals.get(*round.entries.first()?)?;
        let head = locals.get(round.lower_bound)?;
        let exit = locals.get(round.decrease)?;
        let vc = &self.solver.conditions;
        let (name, x, bound, step) = head.iter().find_map(|(name, value)| {
            let (Term::Int(x), Term::Int(next)) = (value, exit.get(name)?) else {
                return None;
            };
            match vc.unfold_alias(next).node() {
                Node::Add(y, d) if a == x && vc.unfold_alias(y) == x && *d == V::from(1) => {
                    Some((name, x, b, 1))
                }
                Node::Sub(y, d) if b == x && vc.unfold_alias(y) == x && *d == V::from(1) => {
                    Some((name, x, a, -1))
                }
                _ => None,
            }
        })?;
        let Term::Int(start) = entry.get(name)? else {
            return None;
        };
        let (start, bound) = (vc.unfold_alias(start), vc.unfold_alias(bound));
        // An enclosing branch may skip this loop only when the interval
        // is already empty. In particular a data-dependent exit is unknown.
        let (low, high) = if step > 0 {
            (start, bound)
        } else {
            (bound, start)
        };
        for path in &round.path {
            let Node::Lt(l, h) = path.node() else {
                return None;
            };
            if !ordered(vc.unfold_alias(l), low) || !ordered(high, vc.unfold_alias(h)) {
                return None;
            }
        }
        let mut result = Recurrence {
            counter: name.clone(),
            initial: self.size(start, None)?,
            limit: self.size(bound, None)?,
            step,
            continue_if: continue_if.cloned(),
            direct: Cost::default(),
            calls: vec![],
        };
        let mut path = round.path.clone();
        path.push(round.guard.clone());
        for event in &plan.calls {
            if !event.path.starts_with(&path) {
                return None;
            }
            match event.relation {
                Operation::Swap { .. } => result.direct.swaps_at_most += 1,
                _ if event.path != path => return None,
                Operation::Compare { .. } => result.direct.comparisons += 1,
                Operation::Call { call } => result.calls.push(self.contribution(call, x)?),
            }
        }
        Some(result)
    }
}
