//! A demand-driven rule for the domain checks of division and remainder.
//! Results are recomputed from the validated goal on replay. Never inspect a
//! guard's body as a premise, or infer a sign from an unsigned source type.
use super::*;
use std::collections::BTreeMap;

// Endpoints refer to mathematical integers. Merge both arms of a choice
// unless a proved bound rules one out. Overflow drops an upper bound and
// can only weaken a nonnegative lower bound.
#[derive(Clone, Copy, Default)]
struct Bounds {
    lo: Option<i128>,
    hi: Option<i128>,
}
impl Bounds {
    fn exact(n: i128) -> Self {
        Self {
            lo: Some(n),
            hi: Some(n),
        }
    }
    fn restrict(self, other: Self) -> Self {
        Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.into_iter().chain(other.hi).min(),
        }
    }
    fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.zip(other.hi).map(|(a, b)| a.max(b)),
        }
    }
    fn quotient(self, d: Self) -> Self {
        if self.lo < Some(0) || d.lo < Some(1) {
            return Self::default();
        }
        Self {
            lo: Some(
                self.lo
                    .zip(d.hi)
                    .and_then(|(a, b)| a.checked_div(b))
                    .unwrap_or(0),
            ),
            hi: self.hi.zip(d.lo).and_then(|(a, b)| a.checked_div(b)),
        }
    }
}

struct Check<'a> {
    vc: &'a Conditions,
    bounds: BTreeMap<usize, Bounds>,
    fuel: usize,
}

impl Check<'_> {
    fn range(&mut self, x: &V, depth: usize) -> Bounds {
        if depth >= 96 || self.fuel == 0 {
            return Bounds::default();
        }
        self.fuel -= 1;
        let mut next = |v| self.range(v, depth + 1);
        match x.node() {
            Int(n) => Bounds::exact(*n),
            Var(i, Sort::Int) => {
                let bound = self.bounds.get(i).copied().unwrap_or_default();
                match &self.vc.bindings[*i].value {
                    Some(v) => bound.restrict(self.range(v, depth + 1)),
                    None => bound,
                }
            }
            If(c, a, b) => {
                if let Lt(count, mid) = c.node()
                    && let Int(n) = mid.node()
                {
                    let k = next(count);
                    if k.hi.is_some_and(|hi| hi < *n) {
                        return next(a);
                    }
                    if k.lo.is_some_and(|lo| lo >= *n) {
                        return next(b);
                    }
                }
                next(a).join(next(b))
            }
            Add(a, b) | Mul(a, b) => {
                let (u, v) = (next(a), next(b));
                let (Some(l), Some(r)) = (u.lo, v.lo) else {
                    return Bounds::default();
                };
                if l < 0 || r < 0 {
                    return Bounds::default();
                }
                if matches!(x.node(), Mul(..)) {
                    Bounds {
                        lo: Some(l.saturating_mul(r)),
                        hi: u.hi.zip(v.hi).and_then(|(a, b)| a.checked_mul(b)),
                    }
                } else {
                    Bounds {
                        lo: Some(l.saturating_add(r)),
                        hi: u.hi.zip(v.hi).and_then(|(a, b)| a.checked_add(b)),
                    }
                }
            }
            Div(a, b) => next(a).quotient(next(b)),
            DivPos(a, k) => next(a).quotient(Bounds::exact(i128::from(k.get()))),
            Sub(..)
                if let Some((n, d)) = x.as_remainder()
                    && next(n).lo >= Some(0)
                    && let divisor = next(d)
                    && divisor.lo >= Some(1) =>
            {
                Bounds {
                    lo: Some(0),
                    hi: divisor.hi.and_then(|m| m.checked_sub(1)),
                }
            }
            _ => Bounds::default(),
        }
    }

    fn fact(&mut self, v: &V) {
        let strict = i128::from(matches!(v.node(), Lt(..)));
        let (id, bound) = match v.node() {
            And(a, b) => {
                self.fact(a);
                self.fact(b);
                return;
            }
            Le(a, b) | Lt(a, b) if let (Int(n), Var(i, Sort::Int)) = (a.node(), b.node()) => (
                *i,
                Bounds {
                    lo: n.checked_add(strict),
                    hi: None,
                },
            ),
            Le(a, b) | Lt(a, b) if let (Var(i, Sort::Int), Int(n)) = (a.node(), b.node()) => (
                *i,
                Bounds {
                    lo: None,
                    hi: n.checked_sub(strict),
                },
            ),
            Eq(a, b) if let Var(i, Sort::Int) = a.node() => (*i, self.range(b, 0)),
            Eq(a, b) if let Var(i, Sort::Int) = b.node() => (*i, self.range(a, 0)),
            _ => return,
        };
        let slot = self.bounds.entry(id).or_default();
        *slot = slot.restrict(bound);
    }
}

// Reassociate multiplication in the mathematical integer model only.
// Comparing ordered factors never requires evaluating a wide product.
fn factors<'a>(vc: &'a Conditions, v: &'a V, out: &mut Vec<&'a V>, depth: usize) -> bool {
    if depth >= 64 || out.len() >= 64 {
        return false;
    }
    let v = vc.unfold_alias(v);
    if let Mul(a, b) = v.node() {
        factors(vc, a, out, depth + 1) && factors(vc, b, out, depth + 1)
    } else {
        out.push(v);
        true
    }
}

pub(super) fn closes(vc: &Conditions, g: &Goal) -> bool {
    let (rhs, required, dividend) = match g.conclusion.node() {
        Lt(a, b) if matches!(a.node(), Int(0)) => (b, 1, None),
        Le(a, b) if matches!(a.node(), Int(0)) => (b, 0, None),
        Lt(a, b) if let Some((n, d)) = vc.unfold_alias(a).as_remainder() => {
            let (mut lhs, mut rhs) = (vec![], vec![]);
            if !factors(vc, d, &mut lhs, 0) || !factors(vc, b, &mut rhs, 0) || lhs != rhs {
                return false;
            }
            (d, 1, Some(n))
        }
        _ => return false,
    };
    let mut check = Check {
        vc,
        bounds: BTreeMap::new(),
        fuel: 8192,
    };
    for f in &g.facts {
        check.fact(f);
    }
    check.range(rhs, 0).lo >= Some(required)
        && dividend.is_none_or(|n| check.range(n, 0).lo >= Some(0))
}
