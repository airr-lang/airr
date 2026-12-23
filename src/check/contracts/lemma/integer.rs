//! Local applications of named and anonymous scalar arithmetic theorems.
//! The kernel supplies the proposition, hypotheses and conversion obligations.
use super::*;
use airr_proof_ir::{ProofSource, vc::Node::*};

mod lift;

// Only fold closed arithmetic in the mathematical integer model.
fn literal(x: &V) -> Option<i128> {
    match x.node() {
        Int(n) => Some(*n),
        Add(a, b) => literal(a)?.checked_add(literal(b)?),
        Sub(a, b) => literal(a)?.checked_sub(literal(b)?),
        Mul(a, b) => literal(a)?.checked_mul(literal(b)?),
        _ => None,
    }
}

// Collect only consecutive literal factors around a term. Never cancel a
// variable, distribute a product, or look through a cast or a shift mask.
fn scaled<'a>(mut value: &'a V, vc: &'a Conditions) -> (i128, &'a V) {
    let mut coefficient = 1i128;
    for _ in 0..96 {
        let Mul(a, b) = value.node() else { break };
        let (factor, rest) = if let Some(n) = literal(vc.unfold_alias(a)) {
            (n, b)
        } else if let Some(n) = literal(vc.unfold_alias(b)) {
            (n, a)
        } else {
            break;
        };
        let Some(next) = coefficient.checked_mul(factor) else {
            break;
        };
        coefficient = next;
        value = vc.unfold_alias(rest);
    }
    (coefficient, value)
}

// A constant left shift masks the input before scaling it. A remainder
// already reduced by that exact positive modulus is unchanged by the mask.
// Keep other masks and all shift and division obligations intact.
fn repeated_remainder(value: &V) -> Option<&V> {
    let (inner, d) = value.as_remainder()?;
    let (_, modulus) = inner.as_remainder()?;
    (matches!(d.node(), Int(n) if *n > 0) && d == modulus).then_some(inner)
}

// Return the first actual mismatch so diagnostics use the same equivalences
// as apply. Only total SSA definitions are aliases. Path facts are never
// substitutions. Bound expansion of shared definitions independently of the
// size of the two original, already checked expressions.
fn difference<'a>(
    x: &'a V,
    y: &'a V,
    vc: &'a Conditions,
    depth: usize,
    fuel: &mut usize,
) -> Option<(&'a V, &'a V)> {
    if x == y {
        return None;
    }
    if depth >= 96 || *fuel == 0 {
        return Some((x, y));
    }
    *fuel -= 1;
    let (a, b) = (vc.unfold_alias(x), vc.unfold_alias(y));
    if a == b {
        return None;
    }
    if let (Some(n), Some(m)) = (literal(a), literal(b)) {
        return (n != m).then_some((x, y));
    }
    let mut compare = |l, r| difference(l, r, vc, depth + 1, fuel);
    if let Some(inner) = repeated_remainder(a) {
        return compare(inner, b);
    }
    if let Some(inner) = repeated_remainder(b) {
        return compare(a, inner);
    }
    if matches!(a.node(), Mul(..)) || matches!(b.node(), Mul(..)) {
        let (n, u) = scaled(a, vc);
        let (m, v) = scaled(b, vc);
        if n == m && (u != a || v != b) {
            return compare(u, v);
        }
    }
    match (a.node(), b.node()) {
        (Add(a, b), Add(c, d))
        | (Sub(a, b), Sub(c, d))
        | (Mul(a, b), Mul(c, d))
        | (Div(a, b), Div(c, d))
        | (Le(a, b), Le(c, d))
        | (Lt(a, b), Lt(c, d))
        | (Eq(a, b), Eq(c, d))
        | (And(a, b), And(c, d))
        | (Or(a, b), Or(c, d))
        | (Implies(a, b), Implies(c, d)) => compare(a, c).or_else(|| compare(b, d)),
        (DivPos(a, n), DivPos(b, m)) if n == m => compare(a, b),
        (Not(a), Not(b)) => compare(a, b),
        _ => Some((x, y)),
    }
}

impl Verifier<'_, '_> {
    pub(super) fn apply_integer(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        application: &Application<'_>,
        owner: usize,
        index: usize,
    ) -> Result<Origin, Diagnostic> {
        let at = application.pos;
        let name = &application.name;
        let decl = &self.project.modules[owner].file.proofs[index];
        #[cfg(feature = "compiler")]
        if self.owner == 0 && owner == 0 {
            self.project.cfg.preview.record(at, decl.proof.name());
        }
        let bad = || error(at, format!("expected an integer theorem, found {name}"));
        let equation;
        let claim = match &decl.proof {
            ProofSource::Claim(c) => c,
            ProofSource::Equation(eq) => {
                equation = airr_proof_ir::Claim::from_equation(eq).map_err(|_| bad())?;
                &equation
            }
            _ => return Err(bad()),
        };
        if !claim.generics.is_empty() || clause.quantifier.is_some() {
            return Err(bad());
        }
        let first = self.solver.mark();
        let mut supplied = std::collections::BTreeMap::new();
        for (key, nodes) in &application.arguments {
            if supplied.insert(*key, nodes).is_some() {
                return Err(error(at, format!("duplicate theorem argument {key}")));
            }
        }
        let parameters = claim.binders.iter().filter_map(|(key, domain)| {
            matches!(domain.as_slice(), [t] if t.arity == 0 && matches!(t.text.as_str(), "Nat" | "Int"))
                .then_some(*key)
        }).collect::<Vec<_>>();
        let missing = parameters
            .iter()
            .copied()
            .filter(|key| !supplied.contains_key(key) && !s.vars.contains_key(*key))
            .collect::<Vec<_>>();
        let unknown = supplied
            .keys()
            .copied()
            .filter(|key| !parameters.contains(key))
            .collect::<Vec<_>>();
        if !missing.is_empty() || !unknown.is_empty() {
            let mut issues = Vec::new();
            if !unknown.is_empty() {
                issues.push(format!("unknown theorem argument {}", unknown.join(", ")));
            }
            if !missing.is_empty() {
                issues.push(format!("missing theorem argument {}", missing.join(", ")));
            }
            let valid = if parameters.is_empty() {
                "none".into()
            } else {
                parameters.join(", ")
            };
            return Err(error(
                at,
                format!("{} for {name}. Accepted names: {valid}", issues.join(". ")),
            ));
        }
        let mut arguments = Env::new();
        let mut values = vec![];
        for key in parameters {
            let term = if let Some(nodes) = supplied.get(key) {
                self.eval(s, nodes, true)?
            } else {
                s.get(key, at)?
            };
            let (_, x) = machine::integer(&term, at)?;
            values.push(x.clone());
            arguments.insert(key.to_owned(), term);
        }
        let (root, obligations, conclusion) =
            self.project.integer_theorem(owner, index, &values, at)?;
        let theorem = Theorem {
            name: name.clone(),
            root,
            owner,
            definition: decl.pos,
            call: at,
            instances: vec![],
            arguments,
            premises: vec![],
            applied_goal: None,
            conclusion,
        };
        self.use_integer(s, goal, first, theorem, obligations, None)
    }

    fn use_integer(
        &mut self,
        s: &State,
        goal: &V,
        first: usize,
        mut theorem: Theorem,
        obligations: Vec<V>,
        tactic: Option<&'static str>,
    ) -> Result<Origin, Diagnostic> {
        let at = theorem.call;
        let name = &theorem.name;
        let conclusion = &theorem.conclusion;
        // The instantiated proposition is checked even when the theorem has
        // no premises and the caller never uses the established fact.
        self.solver
            .conditions
            .check_expression(conclusion, Sort::Bool, &mut self.formula_fuel)
            .map_err(|why| error(at, why.to_string()))?;
        let mut scope = s.scope();
        theorem.applied_goal = (conclusion != goal).then(|| goal.clone());
        if let Some(mut target) = theorem.applied_goal.as_ref() {
            self.solver
                .conditions
                .check_expression(target, Sort::Bool, &mut self.formula_fuel)
                .map_err(|why| error(at, why.to_string()))?;
            // Implication introduction is local to this application. Only the
            // original goal enters the caller's facts after all premises check.
            let mut fuel = 16_384;
            while let Some(diff) =
                difference(conclusion, target, &self.solver.conditions, 0, &mut fuel)
            {
                let Implies(guard, tail) = target.node() else {
                    return Err(error(
                        at,
                        format!(
                            "conclusion of {name} does not match the local goal. {}",
                            goals::mismatch(&self.solver, s, conclusion, target, diff)
                        ),
                    ));
                };
                scope.assume(guard.clone(), None);
                target = tail;
            }
        }
        for obligation in obligations {
            let id = self
                .solver
                .prove(&scope, at, "integer theorem premise", &obligation);
            theorem.premises.push((id, obligation.clone()));
            scope.assume(obligation, Some(Origin::Goal(id)));
        }
        // The kernel instantiation is the evidence for the conclusion. Only
        // its side conditions need native proofs. Keep this edge in the trace.
        self.solver.native_steps.extend(first..self.solver.mark());
        self.solver.site(first, at, tactic.unwrap_or("apply"));
        let id = self.solver.integer_theorems.len();
        self.solver.integer_theorems.push(theorem);
        Ok(Origin::IntegerTheorem(id))
    }
}
