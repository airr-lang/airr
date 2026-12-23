//! Close a local arithmetic sequent over its current scalar SSA values.
//! The kernel checks the anonymous proof. Its instantiated conclusion and
//! side conditions then follow exactly the same path as an explicit apply.
use super::*;
use airr_proof_ir::{Claim, ClaimEvidence, ParameterSort, ProofPath};
use std::collections::{BTreeMap, BTreeSet};

type Symbols = BTreeMap<String, V>;

fn path(text: impl Into<String>, arity: usize) -> ProofPath {
    ProofPath {
        text: text.into(),
        arity,
        token: 0,
    }
}

#[derive(Default)]
struct Formula {
    terms: Vec<ProofPath>,
    symbols: Symbols,
    needs_int: bool,
}

// Use Int for signed values and mathematical differences.
struct Capture<'a> {
    vc: &'a Conditions,
    names: BTreeMap<usize, &'a str>,
    unsigned: BTreeSet<usize>,
}

impl<'a> Capture<'a> {
    fn new(vc: &'a Conditions, s: &'a State) -> Self {
        // Keep source names in proof diagnostics. Reserve the underscore
        // prefix for anonymous terms, hypotheses and old SSA values.
        let mut names = BTreeMap::new();
        let mut unsigned = BTreeSet::new();
        for (name, term) in &s.vars {
            if let Term::Int(v) | Term::Word(_, v) | Term::Natural(v) = term
                && let Var(id, Sort::Int) = v.node()
            {
                if name.starts_with(char::is_lowercase) {
                    names.insert(*id, name.as_str());
                }
                if !matches!(term, Term::Int(_)) {
                    unsigned.insert(*id);
                }
            }
        }
        Self {
            vc,
            names,
            unsigned,
        }
    }

    fn comparison(&self, value: &V, target: bool) -> Option<Formula> {
        let (op, a, b) = match self.vc.unfold_alias(value).node() {
            Eq(a, b) => ("==", a, b),
            Lt(a, b) => ("<", a, b),
            Le(a, b) => ("<=", a, b),
            Not(inner) if !target => match inner.node() {
                Lt(a, b) => ("<=", b, a),
                Le(a, b) => ("<", b, a),
                _ => return None,
            },
            _ => return None,
        };
        let mut row = Formula::default();
        row.terms.push(path(op, 2));
        self.operand(a, &mut row, 0)?;
        self.operand(b, &mut row, 0)?;
        Some(row)
    }

    fn operand(&self, value: &V, row: &mut Formula, depth: usize) -> Option<()> {
        if depth >= 63 || row.terms.len() >= 4096 {
            return None;
        }
        let value = self.vc.unfold_alias(value);
        let name = match value.node() {
            Var(id, Sort::Int) => {
                row.needs_int |= !self.unsigned.contains(id);
                self.names
                    .get(id)
                    .map_or_else(|| format!("_v{id}"), |s| s.to_string())
            }
            Int(n) if n.unsigned_abs() <= u128::from(u64::MAX) => {
                if *n < 0 {
                    row.needs_int = true;
                    row.terms.push(path("#neg", 1));
                }
                row.terms.push(path(n.unsigned_abs().to_string(), 0));
                return Some(());
            }
            Add(a, b) | Mul(a, b) | Sub(a, b) => {
                let op = match value.node() {
                    Add(..) => "+",
                    Mul(..) => "*",
                    // Force the integer carrier even for closed differences.
                    _ => {
                        row.needs_int = true;
                        "Int::sub"
                    }
                };
                row.terms.push(path(op, 2));
                self.operand(a, row, depth + 1)?;
                return self.operand(b, row, depth + 1);
            }
            _ => return None,
        };
        row.terms.push(path(&name, 0));
        row.symbols.insert(name, value.clone());
        Some(())
    }

    fn premises(&self, mut pending: Vec<&'a V>, goal: &mut Formula) -> Vec<Vec<ProofPath>> {
        let symbols = &mut goal.symbols;
        let mut selected = vec![];
        // Split conjunctions, never disjunctions or implications.
        let mut zero_bounds = BTreeSet::new();
        let mut candidates = vec![];
        let mut seen = BTreeSet::new();
        while let Some(fact) = pending.pop() {
            let fact = self.vc.unfold_alias(fact);
            if !seen.insert(std::ptr::from_ref(fact.node())) {
                continue;
            }
            match fact.node() {
                And(a, b) => {
                    pending.extend([a, b]);
                    continue;
                }
                Le(lo, x) if matches!(lo.node(), Int(0)) => {
                    let x = self.vc.unfold_alias(x);
                    if matches!(x.node(), Var(..)) {
                        zero_bounds.insert(x);
                        continue;
                    }
                }
                _ => (),
            }
            if let Some(row) = self.comparison(fact, false)
                && !row.symbols.is_empty()
            {
                candidates.push(row);
            }
        }

        // Follow chains such as x <= y <= z, even if y is absent in the goal.
        loop {
            let count = symbols.len();
            candidates.retain_mut(|row| {
                if !row.symbols.keys().any(|id| symbols.contains_key(id)) {
                    return true;
                }
                goal.needs_int |= row.needs_int;
                symbols.append(&mut row.symbols);
                selected.push(std::mem::take(&mut row.terms));
                false
            });
            if symbols.len() == count {
                break;
            }
        }

        // Choose a single carrier for the connected part of the proof.
        // Unrelated signed locals must not change a Nat proof. Under Int,
        // restore unsigned lower bounds as ordinary, checked hypotheses.
        if goal.needs_int {
            for (name, value) in symbols {
                if zero_bounds.contains(value) {
                    selected.push(vec![path("<=", 2), path("0", 0), path(name, 0)]);
                }
            }
        }
        selected
    }
}

impl Verifier<'_, '_> {
    pub(in crate::check::contracts) fn lift_arithmetic(
        &mut self,
        s: &State,
        goal: &V,
        tactic: &'static str,
        at: Position,
    ) -> Result<Origin, Diagnostic> {
        let capture = Capture::new(&self.solver.conditions, s);
        // use_integer rechecks the premises with exactly these leading guards.
        // The caller only receives the original implication.
        let mut target = goal;
        let mut facts = vec![];
        while let Implies(guard, tail) = target.node() {
            facts.push(guard);
            target = tail;
        }
        let Some(mut formula) = capture.comparison(target, true) else {
            return Err(error(
                at,
                format!("{tactic}() needs a scalar integer equality or inequality over +, - and *"),
            ));
        };
        let hypotheses = if tactic == "ring" {
            vec![]
        } else {
            facts.extend(&s.facts);
            capture.premises(facts, &mut formula)
        };
        let mut binders = vec![];
        let mut arguments = Env::new();
        let mut values = vec![];
        for (key, value) in formula.symbols {
            let name = self.project.keep_source(key);
            let (ty, term) = if formula.needs_int {
                ("Int", Term::Int(value.clone()))
            } else {
                ("Nat", Term::Natural(value.clone()))
            };
            binders.push((name, vec![path(ty, 0)]));
            arguments.insert(name.to_owned(), term);
            values.push(value);
        }
        for (i, terms) in hypotheses.into_iter().enumerate() {
            binders.push((self.project.keep_source(format!("_h{i}")), terms));
        }
        let name = self
            .project
            .keep_source(format!("_local_{tactic}_{}_{}", at.line, at.column));
        let claim = Claim {
            name,
            generics: vec![],
            param_sort: ParameterSort::Fixed,
            implicit: vec![],
            binders,
            conclusion: formula.terms,
            evidence: ClaimEvidence::Strategy(tactic.to_owned()),
            operators: Default::default(),
            relations: vec![],
            functions: Default::default(),
            script_ends: vec![],
        };
        let diagnostic = |why: anyhow::Error| {
            let reason = why.root_cause().to_string();
            let reason = reason
                .strip_prefix(&format!("{tactic}: "))
                .unwrap_or(&reason);
            let mut diagnostic = error(at, format!("local {tactic}: {reason}"))
                .with_worker_hint(why.downcast_ref::<airr_proof_ir::WorkerHint>());
            if let Some(step) = why.downcast_ref::<airr_proof_ir::ProofStepLocation>()
                && let Some(state) = &step.state
            {
                diagnostic = diagnostic.with_proof_state(state.clone());
            }
            diagnostic
        };
        let solved = self
            .project
            .solve_local_arithmetic(self.owner, at, claim)
            .map_err(diagnostic)?;
        // integer_instance requires an axiom-free proof. Nat parameters
        // must be nonnegative and Nat subtractions must not truncate.
        let (obligations, conclusion) = solved.integer_instance(&values).map_err(diagnostic)?;
        let theorem = Theorem {
            name: name.to_owned(),
            root: solved.axiom_report().root.clone(),
            owner: self.owner,
            definition: at,
            call: at,
            instances: vec![],
            arguments,
            premises: vec![],
            applied_goal: None,
            conclusion,
        };
        self.use_integer(
            s,
            goal,
            self.solver.mark(),
            theorem,
            obligations,
            Some(tactic),
        )
    }
}
