//! Typed program verification conditions. The compiler fixes the context
//! and the ordered goals. Proof files can supply evidence only.
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
mod balance;
mod congruence;
pub mod contracts;
mod core;
pub mod counting;
pub mod float;
mod focus;
pub mod gpu;
pub mod prefix;
mod range_cost;
mod read_bound;
mod sign;
mod smt;
pub mod storage;
pub use range_cost::RangeCost;
pub use read_bound::{ReadBound, ReadModel};

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord, Hash, Serialize)]
pub enum Sort {
    Int,
    Bool,
    Array,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash, Serialize)]
pub struct V(Arc<Node>);

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash, Serialize)]
#[non_exhaustive]
pub enum Node {
    Var(usize, Sort),
    Int(i128),
    Bool(bool),
    Add(V, V),
    Sub(V, V),
    Mul(V, V),
    DivPos(V, std::num::NonZeroU32),
    Div(V, V),
    Lt(V, V),
    Le(V, V),
    Eq(V, V),
    And(V, V),
    Or(V, V),
    Implies(V, V),
    Not(V),
    All(usize, V),
    If(V, V, V),
    Read(V, V),
    Write(V, V, V),
    Offset(V, V),
    Append(V, V, V),
    Counts(V, V),
    Transfer(V, V, V),
    Sum(V, V),
}
use Node::*;

impl From<i128> for V {
    fn from(n: i128) -> Self {
        Self::new(Int(n))
    }
}
impl From<i64> for V {
    fn from(n: i64) -> Self {
        Self::from(n as i128)
    }
}
impl From<i32> for V {
    fn from(n: i32) -> Self {
        Self::from(n as i128)
    }
}
impl From<usize> for V {
    fn from(n: usize) -> Self {
        Self::from(n as i128)
    }
}
impl From<&V> for V {
    fn from(v: &V) -> Self {
        v.clone()
    }
}

macro_rules! binary {
    ($($method:ident => $op:ident),*) => {$(
        pub fn $method(&self, b:impl Into<V>)->V {
            V::new($op(self.clone(), b.into()))
        }
    )*}
}

impl V {
    fn new(node: Node) -> Self {
        Self(Arc::new(node))
    }
    /// Inspect an expression, for example to emit a checked entry guard.
    pub fn node(&self) -> &Node {
        &self.0
    }
    /// Result sort for inspection. Only validation checks subterms and scope.
    pub fn ty(&self) -> Sort {
        match self.node() {
            Var(_, s) => *s,
            Int(_) | Add(..) | Sub(..) | Mul(..) | DivPos(..) | Div(..) | Read(..) => Sort::Int,
            If(_, v, _) => v.ty(),
            Write(..) | Transfer(..) | Sum(..) | Counts(..) | Append(..) | Offset(..) => {
                Sort::Array
            }
            _ => Sort::Bool,
        }
    }
    binary!(plus=>Add, minus=>Sub, times=>Mul, lt=>Lt, le=>Le, eqv=>Eq,
        and=>And, or=>Or, implies=>Implies, read=>Read, offset=>Offset, counts=>Counts, sum=>Sum);
    pub fn boolean(b: bool) -> Self {
        Self::new(Bool(b))
    }
    pub fn not(&self) -> V {
        V::new(Not(self.clone()))
    }
    pub fn choose(&self, yes: &V, no: &V) -> V {
        V::new(If(self.clone(), yes.clone(), no.clone()))
    }
    pub fn write(&self, index: &V, value: &V) -> V {
        V::new(Write(self.clone(), index.clone(), value.clone()))
    }
    pub fn transfer(&self, old: &V, new: &V) -> V {
        V::new(Transfer(self.clone(), old.clone(), new.clone()))
    }
    pub fn append(&self, len: &V, tail: &V) -> V {
        V::new(Append(self.clone(), len.clone(), tail.clone()))
    }
    pub fn forall(&self, goal: V) -> V {
        let Var(i, Sort::Int) = self.node() else {
            panic!("expected fresh index")
        };
        V::new(All(*i, goal))
    }
    pub fn between(&self, lo: impl Into<V>, hi: impl Into<V>) -> V {
        lo.into().le(self).and(self.le(hi))
    }
    pub fn index(&self, len: &V) -> V {
        V::from(0).le(self).and(self.lt(len))
    }

    /// Euclidean division in the mathematical index model. The divisor
    /// is the positive, specialized block width, never a program variable.
    pub fn div_rem_positive(&self, width: std::num::NonZeroU32) -> (V, V) {
        let q = V::new(DivPos(self.clone(), width));
        let r = self.minus(q.times(i64::from(width.get())));
        (q, r)
    }

    /// Integer division with a symbolic divisor. As in SMT-LIB, division by
    /// zero is unspecified. The program must separately prove that the
    /// operands are in the domain where Rust division agrees with this model.
    pub fn div_rem(&self, divisor: &V) -> (V, V) {
        let q = V::new(Div(self.clone(), divisor.clone()));
        let r = self.minus(q.times(divisor));
        (q, r)
    }

    /// Recognize x - (x / d) * d only when both operands agree exactly.
    pub fn as_remainder(&self) -> Option<(&V, &V)> {
        let Sub(x, multiple) = self.node() else {
            return None;
        };
        let Mul(q, d) = multiple.node() else {
            return None;
        };
        match q.node() {
            Div(n, y) if x == n && d == y => Some((x, d)),
            DivPos(n, width)
                if x == n && matches!(d.node(), Int(v) if *v == i128::from(width.get())) =>
            {
                Some((x, d))
            }
            _ => None,
        }
    }

    fn sort(&self, scope: &[Binding], depth: usize, fuel: &mut usize) -> Result<Sort> {
        ensure!(
            depth < 96,
            "VC expression limit exceeded (nesting depth): {depth}/96"
        );
        ensure!(
            *fuel > 0,
            "VC expression limit exceeded (node budget): no nodes left"
        );
        *fuel -= 1;
        let mut ty = |x: &V| x.sort(scope, depth + 1, fuel);
        let mut expect = |x: &V, s: Sort| -> Result<()> {
            ensure!(ty(x)? == s, "VC sort mismatch");
            Ok(())
        };
        Ok(match self.node() {
            Var(i, t) => {
                ensure!(
                    scope.get(*i).is_some_and(|b| b.sort == *t),
                    "unbound VC variable"
                );
                *t
            }
            Int(_) => Sort::Int,
            Bool(_) => Sort::Bool,
            Add(a, b) | Sub(a, b) | Mul(a, b) | Div(a, b) | Lt(a, b) | Le(a, b) => {
                expect(a, Sort::Int)?;
                expect(b, Sort::Int)?;
                if matches!(self.node(), Lt(..) | Le(..)) {
                    Sort::Bool
                } else {
                    Sort::Int
                }
            }
            And(a, b) | Or(a, b) | Implies(a, b) => {
                expect(a, Sort::Bool)?;
                expect(b, Sort::Bool)?;
                Sort::Bool
            }
            Not(x) => {
                expect(x, Sort::Bool)?;
                Sort::Bool
            }
            DivPos(x, _) => {
                expect(x, Sort::Int)?;
                Sort::Int
            }
            All(i, x) => {
                ensure!(
                    scope
                        .get(*i)
                        .is_some_and(|b| b.sort == Sort::Int && b.value.is_none()),
                    "invalid VC index binder"
                );
                expect(x, Sort::Bool)?;
                Sort::Bool
            }
            Eq(a, b) => {
                ensure!(ty(a)? == ty(b)?, "ill-typed equality");
                Sort::Bool
            }
            If(c, a, b) => {
                expect(c, Sort::Bool)?;
                let t = ty(a)?;
                ensure!(t == ty(b)?, "ill-typed branch");
                t
            }
            Read(a, b) | Offset(a, b) | Counts(a, b) => {
                expect(a, Sort::Array)?;
                expect(b, Sort::Int)?;
                if matches!(self.node(), Read(..)) {
                    Sort::Int
                } else {
                    Sort::Array
                }
            }
            Write(a, i, v) | Transfer(a, i, v) => {
                expect(a, Sort::Array)?;
                expect(i, Sort::Int)?;
                expect(v, Sort::Int)?;
                Sort::Array
            }
            Append(a, n, b) => {
                expect(a, Sort::Array)?;
                expect(n, Sort::Int)?;
                expect(b, Sort::Array)?;
                Sort::Array
            }
            Sum(a, b) => {
                expect(a, Sort::Array)?;
                expect(b, Sort::Array)?;
                Sort::Array
            }
        })
    }
}

#[derive(Clone, Debug, Serialize)]
struct Binding {
    sort: Sort,
    value: Option<V>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Goal {
    pub operation: usize,
    pub line: usize,
    pub column: usize,
    pub kind: String,
    pub facts: Vec<V>,
    pub conclusion: V,
    // Instantiation hints only. These indices are ordinary in-scope integer
    // variables and every instantiated premise keeps its guards.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub introduced: Vec<usize>,
    scope: usize,
}

#[derive(Clone, Default, Debug, Serialize)]
pub struct Conditions {
    bindings: Vec<Binding>,
    pub goals: Vec<Goal>,
}

impl Conditions {
    /// Peel SSA aliases without rewriting any operator or using assumptions.
    /// Stop at an input, a non-variable definition, or an invalid forward
    /// reference. This inspection is also safe before validation.
    pub fn unfold_alias<'a>(&'a self, mut value: &'a V) -> &'a V {
        let mut limit = self.bindings.len();
        while let Var(i, sort) = value.node()
            && *i < limit
            && self.bindings[*i].sort == *sort
            && let Some(next) = &self.bindings[*i].value
        {
            limit = *i;
            value = next;
        }
        value
    }

    /// Validate each expansion before it can be duplicated into more
    /// expressions or serialized. Callers share fuel across all uses.
    pub fn check_expression(&self, value: &V, expected: Sort, fuel: &mut usize) -> Result<()> {
        ensure!(
            value.sort(&self.bindings, 0, fuel)? == expected,
            "ill-typed VC expression"
        );
        Ok(())
    }

    pub fn fresh(&mut self, sort: Sort) -> V {
        let id = self.bindings.len();
        self.bindings.push(Binding { sort, value: None });
        V::new(Var(id, sort))
    }
    // A definition is a fresh, total abbreviation, never an assumption.
    pub fn define(&mut self, x: &mut V, sort: Sort) {
        let var = self.fresh(sort);
        self.bindings.last_mut().unwrap().value = Some(std::mem::replace(x, var));
    }
    pub fn push(&mut self, line: usize, column: usize, kind: &str, facts: &[V], goal: &V) {
        self.goals.push(Goal {
            operation: self.goals.len(),
            line,
            column,
            kind: kind.into(),
            facts: facts.to_vec(),
            conclusion: goal.clone(),
            introduced: Vec::new(),
            scope: self.bindings.len(),
        });
    }
    pub fn validate(&self) -> Result<()> {
        const NODES: usize = 1_000_000;
        let mut fuel = NODES;
        for (i, b) in self.bindings.iter().enumerate() {
            if let Some(v) = &b.value {
                ensure!(
                    v.sort(&self.bindings[..i], 0, &mut fuel).map_err(|e| {
                        anyhow::anyhow!("{e} at binding {i}, used {}/{} nodes", NODES - fuel, NODES)
                    })? == b.sort,
                    "ill-typed VC definition"
                );
            }
        }
        for (i, g) in self.goals.iter().enumerate() {
            ensure!(i == g.operation, "invalid VC operation order");
            ensure!(g.scope <= self.bindings.len(), "invalid scope");
            ensure!(
                g.introduced.len() <= 32
                    && g.introduced.iter().all(|&i| i < g.scope
                        && self.bindings[i].sort == Sort::Int
                        && self.bindings[i].value.is_none()),
                "invalid introduced index"
            );
            for x in g.facts.iter().chain([&g.conclusion]) {
                ensure!(
                    x.sort(&self.bindings[..g.scope], 0, &mut fuel)
                        .map_err(|e| {
                            anyhow::anyhow!(
                                "{e} at {}:{} ({}), used {}/{} nodes",
                                g.line,
                                g.column,
                                g.kind,
                                NODES - fuel,
                                NODES
                            )
                        })?
                        == Sort::Bool,
                    "expected proposition"
                );
            }
        }
        Ok(())
    }
}

mod linear;
pub(crate) use linear::cuts::derive;
mod reduce;
use reduce::{Branch, Budget};

/// A Core leaf is a closed NDJSON theorem for each conjunct. Cases is a
/// preorder traversal of a derivation by cases and integer linear combination.
#[derive(Debug, Clone, Serialize, serde::Deserialize)]
pub enum Proof {
    Core(Vec<String>),
    /// Reconstruct and check a closed Nat reduction in the strict kernel.
    FloatDecide,
    Cases(Vec<Step>),
    ReadBound(ReadBound),
}
#[derive(Debug, Clone, Serialize, serde::Deserialize)]
pub enum Step {
    Split,
    /// Direct hypotheses, literal bounds and substitution from integer equalities.
    Congruence,
    /// Recompute signs from unconditional integer facts and definitions.
    Sign,
    /// Use only unconditional linear inequalities. Keep the full conclusion.
    LinearFacts,
    /// Project scalar premises or establish bounds before splitting a conditional equality.
    Focused,
    /// Substitute unconditional integer equalities before arithmetic.
    Substitute,
    /// Keep integer conditionals opaque for this entire derivation.
    OpaqueIntegers,
    Linear(Vec<(usize, u64)>),
    /// Each row is a nonnegative combination of earlier inequalities,
    /// tightened by the gcd of its nonconstant integer coefficients.
    Cuts(Vec<Vec<(usize, u64)>>),
    /// A positive combination or integer cuts after expanding products.
    Products(Vec<Vec<(usize, u64)>>),
}

/// Validate a whole function once. The immutable borrow keeps the goal
/// order, scopes and sorts fixed throughout search and replay.
#[derive(Clone, Copy)]
pub struct Validated<'a>(&'a Conditions, Option<&'a CaseProfile>);

/// Count attempted branches, including discarded search strategies. These
/// counters are optional and have no influence on the proof or its budget.
#[derive(Default, Serialize)]
pub struct CaseProfile {
    search: CaseCounts,
    replay: CaseCounts,
    #[serde(skip)]
    definitions: Option<std::sync::Mutex<std::collections::BTreeMap<usize, (V, usize)>>>,
}

impl CaseProfile {
    /// Binding IDs are local to one VC. Whole-session profiles keep counts only.
    pub fn per_goal() -> Self {
        Self {
            definitions: Some(Default::default()),
            ..Default::default()
        }
    }

    fn expansion(&self, id: usize, term: &V, steps: usize) {
        if let Some(data) = &self.definitions {
            let mut rows = data.lock().unwrap();
            if rows.len() < 4096 || rows.contains_key(&id) {
                rows.entry(id).or_insert_with(|| (term.clone(), 0)).1 += steps;
            }
        }
    }

    /// Inclusive reduction steps for the most expensive shared definition.
    pub fn hottest_definition(&self) -> Option<(usize, V, usize)> {
        let rows = self.definitions.as_ref()?.lock().unwrap();
        rows.iter()
            .max_by_key(|(_, (_, steps))| *steps)
            .map(|(id, (v, n))| (*id, v.clone(), *n))
    }
}

#[derive(Default, Serialize)]
struct CaseCounts {
    reduction_steps: AtomicUsize,
    cache_hits: AtomicUsize,
    proof_steps: AtomicUsize,
    peak_branches: AtomicUsize,
}

impl CaseCounts {
    fn record(&self, reductions: usize, depth: usize) {
        self.reduction_steps
            .fetch_add(reductions, Ordering::Relaxed);
        self.proof_steps.fetch_add(1, Ordering::Relaxed);
        self.peak_branches.fetch_max(depth, Ordering::Relaxed);
    }
}

// A variable shift produces a tree of integer choices. A bound on its
// result can often be proved from the operand's range alone. Keep the
// entire tree in the conclusion, dropping only non-linear premises.
fn can_use_linear_facts(goal: &V) -> bool {
    match goal.node() {
        And(a, b) | Or(a, b) => can_use_linear_facts(a) && can_use_linear_facts(b),
        Eq(a, b) => linear::hints::inequalities(&a.le(b)),
        Le(a, b) | Lt(a, b)
            if matches!((a.node(), b.node()), (Int(_), If(..)) | (If(..), Int(_))) =>
        {
            true
        }
        _ => linear::hints::inequalities(goal),
    }
}

fn linear_goal(g: &Goal) -> Goal {
    let mut simple = g.clone();
    simple.facts.retain(linear::hints::inequalities);
    simple
}

impl Conditions {
    pub fn validated(&self) -> Result<Validated<'_>> {
        self.validate()?;
        Ok(Validated(self, None))
    }

    pub fn prove(&self, id: usize) -> Result<Proof> {
        self.validated()?.prove(id)
    }

    pub fn verify(&self, id: usize, proof: &Proof) -> Result<()> {
        self.validated()?.verify(id, proof)
    }
}

impl<'a> Validated<'a> {
    /// Count nodes as in validate(), without recharging shared definitions.
    /// Return the index and size of the largest premise for diagnostics.
    pub fn goal_size(&self, id: usize) -> Option<(usize, usize, Option<(usize, usize)>)> {
        let g = self.0.goals.get(id)?;
        let nodes = |x: &V| {
            let mut fuel = usize::MAX;
            x.sort(&self.0.bindings[..g.scope], 0, &mut fuel).ok()?;
            Some(usize::MAX - fuel)
        };
        let conclusion = nodes(&g.conclusion)?;
        let mut total = conclusion;
        let mut largest = None;
        for (index, fact) in g.facts.iter().enumerate() {
            let n = nodes(fact)?;
            total += n;
            if largest.is_none_or(|(_, old)| n > old) {
                largest = Some((index, n));
            }
        }
        Some((total, conclusion, largest))
    }

    pub fn with_profile(mut self, profile: &'a CaseProfile) -> Self {
        self.1 = Some(profile);
        self
    }

    /// Keep a direct kernel proof ahead of any branch certificate, including
    /// one supplied as a search hint by a more general lemma.
    pub fn prove_core(&self, id: usize) -> Result<Option<Proof>> {
        let g = self.0.goals.get(id).context("unknown VC goal")?;
        if g.kind == float::DECIDE {
            float::check_goal(self.0, g)?;
            return Ok(Some(Proof::FloatDecide));
        }
        Ok(core::prove(self.0, g)?.map(Proof::Core))
    }

    pub fn prove(&self, id: usize) -> Result<Proof> {
        if let Some(proof) = self.prove_core(id)? {
            return Ok(proof);
        }
        self.prove_cases(id)
    }

    pub fn prove_cases(&self, id: usize) -> Result<Proof> {
        self.cases_by(id, |rows| Ok(linear::find(rows)))
    }

    /// Ask for nonnegative weights on integer rows [constant, atoms...].
    /// A miss falls back to native elimination. An invalid reply is an error.
    pub fn prove_cases_with_lp(
        &self,
        id: usize,
        mut solve: impl FnMut(usize, &[i64]) -> Result<Vec<i64>>,
    ) -> Result<Proof> {
        self.cases_by(id, |rows| {
            Ok(linear::lp_hint(rows, &mut solve)?.or_else(|| linear::find(rows)))
        })
    }

    fn cases_by(
        &self,
        id: usize,
        mut find: impl FnMut(&[linear::Row]) -> Result<Option<linear::Combination>>,
    ) -> Result<Proof> {
        let g = self.0.goals.get(id).context("unknown VC goal")?;
        ensure!(
            g.kind != float::DECIDE,
            "float_decide requires a kernel proof"
        );
        if congruence::closes(self.0, g) {
            if let Some(stats) = self.1 {
                stats.search.record(0, 1);
            }
            return Ok(Proof::Cases(vec![Step::Congruence]));
        }
        if sign::closes(self.0, g) {
            if let Some(stats) = self.1 {
                stats.search.record(0, 1);
            }
            return Ok(Proof::Cases(vec![Step::Sign]));
        }
        // Avoid enumerating unrelated control-flow and variable shifts to prove
        // a simple range. Replay reconstructs the exact same subset of premises.
        if can_use_linear_facts(&g.conclusion) {
            let simple = linear_goal(g);
            if simple.facts.len() != g.facts.len()
                && let Ok(Proof::Cases(mut steps)) = self.derive_cases(
                    &|| Branch::with_linear_facts(self.0, &simple),
                    false,
                    &mut |rows| Ok(linear::find(rows)),
                )
                && steps.len() < 4096
            {
                steps.insert(0, Step::LinearFacts);
                return Ok(Proof::Cases(steps));
            }
        }
        if let Some(subset) = focus::select(self.0, g)
            && let Ok(Proof::Cases(mut steps)) = self.derive_cases(
                &|| Branch::with_linear_facts(self.0, &subset),
                false,
                &mut |rows| Ok(linear::find(rows)),
            )
            && steps.len() < 4096
        {
            steps.insert(0, Step::Focused);
            return Ok(Proof::Cases(steps));
        }
        if let Some(rewritten) = congruence::rewrite(self.0, g) {
            // A quotient or variable shift may now be a named local. Try its
            // range before expanding unrelated contracts in the full context.
            if can_use_linear_facts(&rewritten.conclusion) {
                let simple = linear_goal(&rewritten);
                if simple.facts.len() != rewritten.facts.len()
                    && let Ok(Proof::Cases(mut steps)) = self.derive_cases(
                        &|| Branch::with_linear_facts(self.0, &simple),
                        false,
                        &mut |rows| Ok(linear::find(rows)),
                    )
                    && steps.len() + 2 <= 4096
                {
                    steps.splice(0..0, [Step::Substitute, Step::LinearFacts]);
                    return Ok(Proof::Cases(steps));
                }
            }
            if let Ok(Proof::Cases(mut steps)) =
                self.derive_cases(&|| Branch::start(self.0, &rewritten), false, &mut |rows| {
                    Ok(linear::find(rows))
                })
                && steps.len() < 4096
            {
                steps.insert(0, Step::Substitute);
                return Ok(Proof::Cases(steps));
            }
        }
        self.derive_cases(&|| Branch::start(self.0, g), false, &mut find)
    }

    fn derive_cases(
        &self,
        start: &impl Fn() -> Branch,
        opaque: bool,
        find: &mut impl FnMut(&[linear::Row]) -> Result<Option<linear::Combination>>,
    ) -> Result<Proof> {
        let mut budget = Budget::new(self.0);
        budget.profile = self.1;
        budget.opaque_integers = opaque;
        let mut steps = if opaque {
            vec![Step::OpaqueIntegers]
        } else {
            vec![]
        };
        let mut stack = vec![start()];
        let step_limit = if opaque { 64 } else { 4096 };
        while let Some(mut branch) = stack.pop() {
            ensure!(
                steps.len() < step_limit,
                "VC proof limit exceeded (proof steps): {}/{step_limit}",
                steps.len()
            );
            ensure!(
                stack.len() < 96,
                "VC proof limit exceeded (pending branches): {}/96",
                stack.len()
            );
            let before = budget.remaining;
            let hits = budget.cache_hits;
            let decision = branch.reduce(&mut budget);
            if let Some(stats) = self.1 {
                stats
                    .search
                    .cache_hits
                    .fetch_add(budget.cache_hits - hits, Ordering::Relaxed);
                stats
                    .search
                    .record(before - budget.remaining, stack.len() + 1);
            }
            let decision = decision?;
            // Before enumerating shifts, try a short derivation independent
            // of their values. Replay needs only the successful derivation.
            if steps.is_empty()
                && budget.integer_choice
                && let Ok(proof) = self.derive_cases(start, true, find)
            {
                return Ok(proof);
            }
            let rows = branch.linear_rows();
            let combination = if opaque {
                linear::find(&rows)
            } else {
                find(&rows)?
            };
            if let Some(combination) = combination {
                steps.push(Step::Linear(combination));
            } else if decision.is_none()
                && !branch.has_logical_split()
                && let Some(cuts) = linear::cuts::find(&rows)
            {
                steps.push(Step::Cuts(cuts));
            } else if let Some(proof) = linear::polynomial::find(&rows) {
                steps.push(Step::Products(proof));
            } else if let Some((a, b)) = branch.split(decision) {
                steps.push(Step::Split);
                stack.extend([b, a]);
            } else {
                bail!("open VC branch")
            }
        }
        Ok(Proof::Cases(steps))
    }

    /// Direct proofs give one strict result per conjunct. A float decision
    /// reduces the entire proposition. Branch certificates have no theorem.
    pub fn verify_with_reports(&self, id: usize, proof: &Proof) -> Result<Vec<crate::AxiomReport>> {
        self.verify_evidence(id, proof, true)
    }

    /// Check evidence against the caller's goal. No search or SMT invocation
    /// occurs here. A branch without a derivation is never accepted.
    pub fn verify(&self, id: usize, proof: &Proof) -> Result<()> {
        self.verify_evidence(id, proof, false).map(drop)
    }

    fn verify_evidence(
        &self,
        id: usize,
        proof: &Proof,
        reports: bool,
    ) -> Result<Vec<crate::AxiomReport>> {
        let g = self.0.goals.get(id).context("unknown VC goal")?;
        match proof {
            Proof::FloatDecide => Ok(vec![float::check_goal(self.0, g)?]),
            _ if g.kind == float::DECIDE => bail!("missing float_decide evidence"),
            Proof::Core(proofs) => core::verify(self.0, g, proofs, reports),
            Proof::ReadBound(bound) => Ok(vec![self.verify_read_bound(id, bound)?]),
            Proof::Cases(steps) => {
                self.verify_cases(g, steps)?;
                Ok(Vec::new())
            }
        }
    }

    fn verify_cases(&self, g: &Goal, steps: &[Step]) -> Result<()> {
        ensure!(
            steps.len() <= 4096,
            "VC proof limit exceeded (replay steps): {}/4096",
            steps.len()
        );
        if matches!(steps, [Step::Sign]) {
            ensure!(sign::closes(self.0, g), "invalid sign proof");
            if let Some(stats) = self.1 {
                stats.replay.record(0, 1);
            }
            return Ok(());
        }
        if matches!(steps, [Step::Congruence]) {
            if let Some(stats) = self.1 {
                stats.replay.record(0, 1);
            }
            ensure!(
                congruence::closes(self.0, g),
                "invalid equality substitution"
            );
            return Ok(());
        }
        let mut budget = Budget::new(self.0);
        budget.profile = self.1;
        let rewritten;
        let (g, steps) = if let [Step::Substitute, rest @ ..] = steps {
            rewritten = congruence::rewrite(self.0, g).context("no integer substitution")?;
            (&rewritten, rest)
        } else {
            (g, steps)
        };
        let (start, steps) = if let [Step::LinearFacts, rest @ ..] = steps {
            ensure!(
                can_use_linear_facts(&g.conclusion),
                "expected a linear or conditional bound"
            );
            (Branch::with_linear_facts(self.0, &linear_goal(g)), rest)
        } else if let [Step::Focused, rest @ ..] = steps {
            let subset = focus::select(self.0, g).context("no scalar premise slice")?;
            (Branch::with_linear_facts(self.0, &subset), rest)
        } else {
            (Branch::start(self.0, g), steps)
        };
        let steps = if let [Step::OpaqueIntegers, rest @ ..] = steps {
            budget.opaque_integers = true;
            rest
        } else {
            steps
        };
        let mut stack = vec![start];
        for step in steps {
            ensure!(
                stack.len() < 96,
                "VC proof limit exceeded (pending branches): {}/96",
                stack.len()
            );
            let Some(mut branch) = stack.pop() else {
                bail!("extra VC proof step")
            };
            let before = budget.remaining;
            let hits = budget.cache_hits;
            let decision = branch.reduce(&mut budget);
            if let Some(stats) = self.1 {
                stats
                    .replay
                    .cache_hits
                    .fetch_add(budget.cache_hits - hits, Ordering::Relaxed);
                stats
                    .replay
                    .record(before - budget.remaining, stack.len() + 1);
            }
            let decision = decision?;
            match step {
                Step::Congruence => bail!("expected a standalone congruence proof"),
                Step::Sign => bail!("expected a standalone sign proof"),
                Step::LinearFacts => bail!("expected premise selection only at the start"),
                Step::Focused => bail!("expected scalar projection only at the start"),
                Step::Substitute => bail!("expected integer substitution only at the start"),
                Step::OpaqueIntegers => bail!("expected opacity only at the start"),
                Step::Split => {
                    let Some((a, b)) = branch.split(decision) else {
                        bail!("invalid VC split")
                    };
                    stack.extend([b, a]);
                }
                Step::Cuts(cuts) => ensure!(
                    linear::cuts::check(&branch.linear_rows(), cuts),
                    "invalid integer cuts"
                ),
                Step::Products(proof) => ensure!(
                    linear::polynomial::check(&branch.linear_rows(), proof),
                    "invalid polynomial combination"
                ),
                Step::Linear(terms) => ensure!(
                    linear::check(&branch.linear_rows(), terms),
                    "invalid linear combination"
                ),
            }
        }
        ensure!(stack.is_empty(), "missing VC proof branch");
        Ok(())
    }
}

pub fn digest(text: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    format!("{:x}", Sha256::digest(text))
}
