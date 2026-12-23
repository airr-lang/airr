//! Slice arithmetic obligations by variable use. Only drop premises or
//! project top-level conjuncts. Both search and replay derive the slice.
use super::*;
use std::collections::BTreeSet;

// Follow SSA definitions when finding inputs. An unsupported node or a
// large slice falls back to the full sequent.
fn inputs(
    vc: &Conditions,
    v: &V,
    out: &mut BTreeSet<usize>,
    fuel: &mut usize,
    depth: usize,
) -> Option<()> {
    if depth >= 96 || *fuel == 0 {
        return None;
    }
    *fuel -= 1;
    let mut visit = |x| inputs(vc, x, out, fuel, depth + 1);
    match v.node() {
        Int(_) | Bool(_) => (),
        Var(i, _) => {
            if out.insert(*i)
                && let Some(x) = &vc.bindings.get(*i)?.value
            {
                inputs(vc, x, out, fuel, depth + 1)?;
            }
        }
        Eq(a, b) | Lt(a, b) | Le(a, b) | Add(a, b) | Sub(a, b) | And(a, b) | Or(a, b) => {
            visit(a)?;
            visit(b)?;
        }
        // A variable left shift reduces to a fixed-width residue times
        // a literal. Its range often follows from x * (1 << k) bounds.
        // Keep these products without pulling in nested scale products.
        DivPos(a, _) => visit(a)?,
        Mul(a, b)
            if matches!(a.node(), Int(_))
                || matches!(b.node(), Int(_))
                || matches!((a.node(), b.node()), (Var(..), Var(..)))
                    && (matches!(vc.unfold_alias(a).node(), If(..))
                        || matches!(vc.unfold_alias(b).node(), If(..))) =>
        {
            visit(a)?;
            visit(b)?;
        }
        If(a, b, c) => {
            visit(a)?;
            visit(b)?;
            visit(c)?;
        }
        _ => return None,
    }
    Some(())
}

fn collect<'a>(f: &'a V, pending: &mut Vec<&'a V>) {
    if let And(a, b) = f.node() {
        collect(a, pending);
        collect(b, pending);
    } else if matches!(f.node(), Le(..) | Lt(..) | Eq(..)) {
        pending.push(f);
    }
}

// A variable shift may be inline or named by an SSA definition. Only
// inspect the arithmetic around a choice, never expand its alternatives.
fn has_choice(vc: &Conditions, x: &V, fuel: &mut usize) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    match x.node() {
        If(..) => true,
        Var(i, Sort::Int) => vc.bindings[*i]
            .value
            .as_ref()
            .is_some_and(|v| has_choice(vc, v, fuel)),
        Add(a, b) | Sub(a, b) | Mul(a, b) => has_choice(vc, a, fuel) || has_choice(vc, b, fuel),
        _ => false,
    }
}

pub(super) fn select(vc: &Conditions, g: &Goal) -> Option<Goal> {
    if !can_use_linear_facts(&g.conclusion) {
        // For equalities like 2^(k+s) = 2^k * 2^s, establish the bounds
        // on k and s before splitting either side. Keep the path guards
        // (including disequalities) and all defining equations intact.
        let Eq(a, b) = g.conclusion.node() else {
            return None;
        };
        let mut fuel = 64;
        if g.facts.is_empty()
            || g.facts.len() > 64
            || a.ty() != Sort::Int
            || !(has_choice(vc, a, &mut fuel) || has_choice(vc, b, &mut fuel))
        {
            return None;
        }
        let mut ordered = g.clone();
        ordered.facts.sort_by_key(linear::hints::inequalities);
        return Some(ordered);
    }
    // Keep an already linear problem intact, including its LP worker rows.
    if g.facts.len() < 2 || g.facts.iter().all(linear::hints::inequalities) {
        return None;
    }
    let mut needed = BTreeSet::new();
    let mut fuel = 8192;
    inputs(vc, &g.conclusion, &mut needed, &mut fuel, 0)?;
    let mut terms = Vec::new();
    for h in &g.facts {
        collect(h, &mut terms);
        if terms.len() > 256 {
            return None;
        }
    }
    // Equations may name a variable shift through a counter that is
    // itself constrained by a second, linear equality.
    let mut candidates = Vec::new();
    for term in terms {
        let mut vars = BTreeSet::new();
        if inputs(vc, term, &mut vars, &mut fuel, 0).is_some() && !vars.is_empty() {
            candidates.push((term, vars));
        }
    }
    let mut chosen = Vec::new();
    for _ in 0..3 {
        let prev = needed.clone();
        candidates.retain(|(f, vars)| {
            if vars.is_disjoint(&prev) {
                return true;
            }
            needed.extend(vars);
            chosen.push((*f).clone());
            false
        });
        if needed == prev {
            break;
        }
    }
    if chosen.len() > 64 || chosen == g.facts {
        return None;
    }
    // Work lists are stacks. Establish simple bounds before selectors.
    chosen.sort_by_key(|h| linear::hints::inequalities(h));
    Some(Goal {
        facts: chosen,
        ..g.clone()
    })
}
