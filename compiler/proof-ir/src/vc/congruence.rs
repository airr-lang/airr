//! An integer expression equal to a variable can be replaced by that
//! variable inside a larger expression (including products and shifts).
//! Only unconditional hypotheses supply equalities. Never cross a binder.
use super::*;
use std::collections::BTreeMap;

fn replace(x: &V, aliases: &BTreeMap<V, V>, outer_first: bool) -> V {
    // A quotient may have its own alias inside a larger remainder expression.
    // Preserve the original bottom-up order for existing Congruence proofs.
    if outer_first && let Some(alias) = aliases.get(x) {
        return alias.clone();
    }
    let mut node = x.node().clone();
    let sub = |v: &mut V| *v = replace(v, aliases, outer_first);
    match &mut node {
        Var(_, Sort::Int) => return aliases.get(x).unwrap_or(x).clone(),
        Not(a) | DivPos(a, _) => sub(a),
        Add(a, b)
        | Sub(a, b)
        | Mul(a, b)
        | Div(a, b)
        | Lt(a, b)
        | Le(a, b)
        | Eq(a, b)
        | And(a, b)
        | Or(a, b)
        | Implies(a, b) => {
            sub(a);
            sub(b);
        }
        If(c, a, b) => {
            sub(c);
            sub(a);
            sub(b);
        }
        _ => return x.clone(),
    }
    let result = V::new(node);
    aliases.get(&result).cloned().unwrap_or(result)
}

fn conjunct(fact: &V, v: &V) -> bool {
    fact == v || matches!(fact.node(), And(a,b) if conjunct(a, v) || conjunct(b, v))
}

fn known(v: &V, facts: &[V]) -> bool {
    facts.iter().any(|h| conjunct(h, v))
        // A guarded postcondition may establish an exact shift equality.
        // Require its guard independently, without using this implication
        // or chaining through other guarded conclusions.
        || facts.iter().any(|h| {
            matches!(h.node(), Implies(guard, result)
                if conjunct(result, v) && facts.iter().any(|p| conjunct(p, guard)))
        })
        || match v.node() {
            Eq(a, b) => a == b,
            Le(a, b) => matches!((a.node(), b.node()), (Int(x), Int(y)) if x <= y),
            Lt(a, b) => matches!((a.node(), b.node()), (Int(x), Int(y)) if x < y),
            And(a, b) => known(a, facts) && known(b, facts),
            Implies(a, b) => facts.contains(&a.not()) || known(b, facts),
            _ => false,
        }
}

fn root(parent: &mut [usize], mut i: usize) -> usize {
    while parent[i] != i {
        parent[i] = parent[parent[i]];
        i = parent[i];
    }
    i
}

// Only descend through positive conjunctions. Always link to the smaller
// representative so reversed equations and cycles have the same normal form.
fn merge_variables(h: &V, parent: &mut [usize]) -> bool {
    match h.node() {
        // Visit both conjuncts even if the first one changed a representative.
        And(a, b) => merge_variables(a, parent) | merge_variables(b, parent),
        Eq(a, b) => {
            let (Var(i, Sort::Int), Var(j, Sort::Int)) = (a.node(), b.node()) else {
                return false;
            };
            let (i, j) = (root(parent, *i), root(parent, *j));
            parent[i.max(j)] = i.min(j);
            i != j
        }
        _ => false,
    }
}

fn parents(vc: &Conditions, g: &Goal) -> Option<Vec<usize>> {
    if g.scope > 512 || !g.facts.iter().any(|h| matches!(h.node(), Eq(..) | And(..))) {
        return None;
    }
    let mut parent: Vec<_> = (0..g.scope).collect();
    for (i, b) in vc.bindings[..g.scope].iter().enumerate() {
        if let Some(value) = &b.value
            && let Var(j, Sort::Int) = value.node()
        {
            parent[i] = *j;
        }
    }
    Some(parent)
}

pub(super) fn closes(vc: &Conditions, g: &Goal) -> bool {
    direct(vc, g) || joined(vc, g)
}

// A join assigns a fresh integer to if c then a else b. Check both edges
// using only their own guarded facts and the matching SSA equalities. Never
// feed a conditional equality to the other edge, or split recursively here.
fn joined(vc: &Conditions, g: &Goal) -> bool {
    if g.scope > 512 || !g.facts.iter().any(|h| matches!(h.node(), Implies(..))) {
        return false;
    }
    let vars = &vc.bindings[..g.scope];
    let Some(guard) = vars
        .iter()
        .rev()
        .find_map(|b| match b.value.as_ref()?.node() {
            If(c, a, b)
                if matches!(a.node(), Var(_, Sort::Int))
                    && matches!(b.node(), Var(_, Sort::Int)) =>
            {
                Some(c)
            }
            _ => None,
        })
    else {
        return false;
    };
    [true, false].into_iter().all(|yes| {
        let edge = if yes { guard.clone() } else { guard.not() };
        let mut branch = g.clone();
        for h in &mut branch.facts {
            if let Implies(c, body) = h.node()
                && *c == edge
            {
                *h = body.clone();
            }
        }
        branch.facts.push(edge);
        for (i, b) in vars.iter().enumerate() {
            if let Some(If(c, a, b)) = b.value.as_ref().map(V::node)
                && c == guard
                && matches!(a.node(), Var(_, Sort::Int))
                && matches!(b.node(), Var(_, Sort::Int))
            {
                branch
                    .facts
                    .push(V::new(Var(i, Sort::Int)).eqv(if yes { a } else { b }));
            }
        }
        direct(vc, &branch) || folded_edge(vc, &branch)
    })
}

// On each edge a small selector can be constant. Fold sums such as s + k
// to k or k + 1 before comparing two shifts. The table only names equal
// terms, never expands a variable and is discarded before the other edge.
fn folded_edge(vc: &Conditions, g: &Goal) -> bool {
    fn equations<'a>(h: &'a V, out: &mut Vec<(&'a V, &'a V)>) {
        match h.node() {
            And(a, b) => {
                equations(a, out);
                equations(b, out);
            }
            Eq(a, b) if matches!(a.node(), Var(_, Sort::Int)) => out.push((a, b)),
            Eq(a, b) if matches!(b.node(), Var(_, Sort::Int)) => out.push((b, a)),
            _ => (),
        }
    }

    fn name(aliases: &mut BTreeMap<V, V>, var: &V, value: &V) {
        let var = aliases.get(var).unwrap_or(var).clone();
        let mut term = replace(value, aliases, false);
        if let Add(a, b) = term.node() {
            let original = term.clone();
            term = match (a.node(), b.node()) {
                (Int(0), _) => b.clone(),
                (_, Int(0)) => a.clone(),
                (Int(_), Var(..)) => b.plus(a),
                _ => term,
            };
            term = aliases.get(&term).unwrap_or(&term).clone();
            if original != term {
                aliases.insert(original, term.clone());
            }
        }
        if var == term {
            return;
        }
        if matches!(term.node(), Var(..) | Int(_)) {
            if matches!(var.node(), Var(..)) {
                aliases.insert(var, term);
            }
        } else {
            aliases.insert(term, var);
        }
    }

    let mut eqs = vec![];
    for h in &g.facts {
        equations(h, &mut eqs);
    }
    let mut aliases = BTreeMap::new();
    for &(var, value) in &eqs {
        if matches!(value.node(), Int(_)) {
            name(&mut aliases, var, value);
        }
    }
    for (var, value) in eqs {
        name(&mut aliases, var, value);
    }
    for (i, b) in vc.bindings[..g.scope].iter().enumerate() {
        if b.sort == Sort::Int
            && let Some(value) = &b.value
        {
            name(&mut aliases, &V::new(Var(i, Sort::Int)), value);
        }
    }
    let fold = |x: &V| replace(x, &aliases, false);
    let facts: Vec<_> = g.facts.iter().map(fold).collect();
    known(&fold(&g.conclusion), &facts)
}

fn direct(vc: &Conditions, g: &Goal) -> bool {
    // Literal ranges and direct premises need no case analysis. In particular
    // a shift of 1u64 must not enumerate unrelated branches of a loop invariant.
    if known(&g.conclusion, &g.facts) {
        return true;
    }
    let Some(mut parent) = parents(vc, g) else {
        return false;
    };
    // Keep the original substitution available for replay if merging two
    // variables would also merge two distinct expression aliases.
    if g.facts.iter().any(|h| matches!(h.node(), Eq(..))) && substitute(g, &mut parent) {
        return true;
    }
    let mut changed = false;
    for h in &g.facts {
        changed |= merge_variables(h, &mut parent);
    }
    changed && substitute(g, &mut parent)
}

fn variables(parent: &mut [usize]) -> BTreeMap<V, V> {
    let mut aliases = BTreeMap::new();
    for i in 0..parent.len() {
        let j = root(parent, i);
        if i != j {
            aliases.insert(V::new(Var(i, Sort::Int)), V::new(Var(j, Sort::Int)));
        }
    }
    aliases
}

fn expressions(facts: &[V], aliases: &mut BTreeMap<V, V>) {
    for h in facts {
        if let Eq(a, b) = h.node() {
            for (expr, var) in [(a, b), (b, a)] {
                if matches!(var.node(), Var(_, Sort::Int))
                    && !matches!(expr.node(), Var(..) | Int(_))
                {
                    aliases.insert(expr.clone(), var.clone());
                }
            }
        }
    }
}

fn substitute(g: &Goal, parent: &mut [usize]) -> bool {
    let mut aliases = variables(parent);
    let facts: Vec<_> = g
        .facts
        .iter()
        .map(|h| replace(h, &aliases, false))
        .collect();
    expressions(&facts, &mut aliases);
    if aliases.is_empty() {
        return false;
    }
    // A single, bottom-up pass can use nested aliases, never expanding one.
    // The certificate carries no replacement terms or unverified equations.
    let result = replace(&g.conclusion, &aliases, false);
    known(&result, &facts)
}

// Remove only entire conjuncts already established in the same context.
// In particular, never extract the consequent of a guarded premise.
fn remaining(v: &V, facts: &[V]) -> Option<V> {
    if facts.contains(v) {
        return None;
    }
    if let And(a, b) = v.node() {
        return match (remaining(a, facts), remaining(b, facts)) {
            (Some(x), Some(y)) => Some(x.and(y)),
            (x, y) => x.or(y),
        };
    }
    Some(v.clone())
}

/// Canonicalize aliases before arithmetic. Keep the defining equations as
/// premises, even when replacing both sides would turn them into tautologies.
/// Search and replay derive the same residual goal without trusting a map.
pub(super) fn rewrite(vc: &Conditions, g: &Goal) -> Option<Goal> {
    let mut parent = parents(vc, g)?;
    for h in &g.facts {
        merge_variables(h, &mut parent);
    }
    let vars = variables(&mut parent);
    let mut result = g.clone();
    if !vars.is_empty() {
        for h in &mut result.facts {
            *h = replace(h, &vars, false);
        }
        result.conclusion = replace(&result.conclusion, &vars, false);
    }
    let mut aliases = BTreeMap::new();
    // Fold computed locals as well as result equalities. A caller may spell
    // out an expression that was passed to its callee through a local name.
    for (i, binding) in vc.bindings[..g.scope].iter().enumerate() {
        if binding.sort == Sort::Int
            && let Some(value) = &binding.value
            && !matches!(value.node(), Var(..) | Int(_))
        {
            let var = V::new(Var(root(&mut parent, i), Sort::Int));
            aliases.insert(replace(value, &vars, false), var);
        }
    }
    expressions(&result.facts, &mut aliases);
    if !aliases.is_empty() {
        let goal = replace(&result.conclusion, &aliases, true);
        let facts: Vec<_> = result
            .facts
            .iter()
            .map(|h| replace(h, &aliases, true))
            .collect();
        result.conclusion = remaining(&goal, &facts).unwrap_or_else(|| {
            result.facts.clear();
            V::boolean(true)
        });
    }
    (result.conclusion != g.conclusion || result.facts != g.facts).then_some(result)
}
