//! Typed program verification conditions. The compiler fixes the context
//! and the ordered goals. Proof files can supply evidence only.
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::sync::Arc;
mod balance;
pub mod contracts;
mod core;
pub mod counting;
pub mod gpu;
pub mod prefix;
mod range_cost;
mod read_bound;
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
        ensure!(depth < 96 && *fuel > 0, "VC expression limit exceeded");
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
            scope: self.bindings.len(),
        });
    }
    pub fn validate(&self) -> Result<()> {
        let mut fuel = 1_000_000;
        for (i, b) in self.bindings.iter().enumerate() {
            if let Some(v) = &b.value {
                ensure!(
                    v.sort(&self.bindings[..i], 0, &mut fuel)? == b.sort,
                    "ill-typed VC definition"
                );
            }
        }
        for (i, g) in self.goals.iter().enumerate() {
            ensure!(i == g.operation, "invalid VC operation order");
            ensure!(g.scope <= self.bindings.len(), "invalid scope");
            for x in g.facts.iter().chain([&g.conclusion]) {
                ensure!(
                    x.sort(&self.bindings[..g.scope], 0, &mut fuel)? == Sort::Bool,
                    "expected proposition"
                );
            }
        }
        Ok(())
    }
}

mod linear;
mod reduce;
use reduce::{Branch, Budget};

/// A Core leaf is a closed NDJSON theorem for each conjunct. Cases is a
/// preorder traversal of a derivation by cases and integer linear combination.
#[derive(Debug, Clone, Serialize, serde::Deserialize)]
pub enum Proof {
    Core(Vec<String>),
    Cases(Vec<Step>),
    ReadBound(ReadBound),
}
#[derive(Debug, Clone, Serialize, serde::Deserialize)]
pub enum Step {
    Split,
    Linear(Vec<(usize, u64)>),
}

/// Validate a whole function once. The immutable borrow keeps the goal
/// order, scopes and sorts fixed throughout search and replay.
pub struct Validated<'a>(&'a Conditions);

impl Conditions {
    pub fn validated(&self) -> Result<Validated<'_>> {
        self.validate()?;
        Ok(Validated(self))
    }

    pub fn prove(&self, id: usize) -> Result<Proof> {
        self.validated()?.prove(id)
    }

    pub fn verify(&self, id: usize, proof: &Proof) -> Result<()> {
        self.validated()?.verify(id, proof)
    }
}

impl Validated<'_> {
    /// Keep a direct kernel proof ahead of any branch certificate, including
    /// one supplied as a search hint by a more general lemma.
    pub fn prove_core(&self, id: usize) -> Result<Option<Proof>> {
        let g = self.0.goals.get(id).context("unknown VC goal")?;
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
        let mut budget = Budget::new(self.0);
        let mut steps = vec![];
        let mut stack = vec![Branch::start(self.0, g)];
        while let Some(mut branch) = stack.pop() {
            ensure!(
                steps.len() < 4096 && stack.len() < 96,
                "VC proof limit exceeded"
            );
            let decision = branch.reduce(&mut budget)?;
            if let Some(combination) = find(&branch.linear_rows())? {
                steps.push(Step::Linear(combination));
            } else if let Some((a, b)) = branch.split(decision) {
                steps.push(Step::Split);
                stack.extend([b, a]);
            } else {
                bail!("open VC branch")
            }
        }
        Ok(Proof::Cases(steps))
    }

    /// One strict kernel result per conjunct. Branch certificates have
    /// no kernel theorem and must never be reported as axiom-free proofs.
    pub fn verify_with_reports(&self, id: usize, proof: &Proof) -> Result<Vec<crate::AxiomReport>> {
        if let Proof::ReadBound(bound) = proof {
            return self.verify_read_bound(id, bound).map(|report| vec![report]);
        }
        if let Proof::Core(proofs) = proof {
            let g = self
                .0
                .goals
                .get(id)
                .ok_or_else(|| anyhow::anyhow!("unknown VC goal"))?;
            return core::verify(self.0, g, proofs, true);
        }
        self.verify(id, proof)?;
        Ok(Vec::new())
    }

    /// Check evidence against the caller's goal. No search or SMT invocation
    /// occurs here. A branch without a derivation is never accepted.
    pub fn verify(&self, id: usize, proof: &Proof) -> Result<()> {
        let g = self
            .0
            .goals
            .get(id)
            .ok_or_else(|| anyhow::anyhow!("unknown VC goal"))?;
        let steps = match proof {
            Proof::Core(proofs) => return core::verify(self.0, g, proofs, false).map(drop),
            Proof::ReadBound(bound) => return self.verify_read_bound(id, bound).map(drop),
            Proof::Cases(steps) => steps,
        };
        ensure!(steps.len() <= 4096, "VC proof limit exceeded");
        let mut budget = Budget::new(self.0);
        let mut stack = vec![Branch::start(self.0, g)];
        for step in steps {
            ensure!(stack.len() < 96, "VC proof depth exceeded");
            let Some(mut branch) = stack.pop() else {
                bail!("extra VC proof step")
            };
            let decision = branch.reduce(&mut budget)?;
            match step {
                Step::Split => {
                    let Some((a, b)) = branch.split(decision) else {
                        bail!("invalid VC split")
                    };
                    stack.extend([b, a]);
                }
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
