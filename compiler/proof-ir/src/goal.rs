//! A tactic can inspect checked inputs and construct open terms. It has no
//! access to the original proof or to constants outside the statement's
//! verified dependency closure. Only replay can accept its candidate.
use super::*;
use anyhow::{Context, Result, bail, ensure};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
mod integer;

#[derive(Clone)]
pub struct Term {
    scope: Rc<()>,
    id: ExprId,
}

impl Term {
    /// A local comparison key, meaningful only inside this invocation.
    pub fn index(&self) -> usize {
        self.id.0
    }
}

pub struct Goal {
    options: ProofOptions,
    env: Pending,
    name: String,
    target: ExprId,
    binders: Vec<Binder>,
    assumptions: Vec<(ExprId, ExprId)>,
    scope: Rc<()>,
    available: HashSet<NameId>,
    sides: Option<[ExprId; 2]>,
    // For x : A and A : Sort u, store (A, u) to instantiate {A} from x.
    types: HashMap<ExprId, (ExprId, LevelId)>,
    applications: HashMap<(NameId, ExprId), ExprId>,
    comparisons: HashMap<(ExprId, ExprId), bool>,
    variables: HashMap<u64, ExprId>,
    start: usize,
}

impl Pending {
    pub fn into_goal(self, name: &str) -> Result<Goal> {
        self.into_goal_with_policy(name, AxiomPolicy::AirrStrict)
    }

    pub fn into_goal_with_policy(
        self,
        name: &str,
        options: impl Into<ProofOptions>,
    ) -> Result<Goal> {
        let options = options.into();
        let kernel::Statement {
            hypotheses,
            dependencies,
            equality_members,
        } = self.inspect(name, &options)?;
        let d = self.find(name).context("missing target")?;
        let mut target = d.ty;
        let mut binders = vec![];
        while let Expr::Forall(b) = self.expr(target) {
            binders.push(b.clone());
            target = b.body;
        }
        let mut goal = Goal {
            options,
            start: self.exprs.len(),
            env: self,
            name: name.into(),
            target,
            binders,
            available: dependencies,
            scope: Rc::new(()),
            assumptions: vec![],
            sides: None,
            applications: HashMap::new(),
            comparisons: HashMap::new(),
            variables: HashMap::new(),
            types: HashMap::new(),
        };
        let prop = goal.add(Expr::Sort(LevelId(0)))?;
        let one = LevelId(goal.env.levels.len());
        goal.env.levels.push(Level::Succ(LevelId(0)));
        goal.types.insert(target, (prop, one));
        if let Expr::BVar(i) = *goal.env.expr(target) {
            goal.variables.insert(i, target);
        }
        let depth = goal.binders.len();
        for index in hypotheses {
            let i = usize::try_from(index)?;
            let domain = goal
                .binders
                .get(i)
                .context("invalid hypothesis index")?
                .domain;
            let ty = goal.lift(domain, (depth - i) as u64)?;
            let term = goal.var((depth - i - 1) as u64)?;
            goal.types.insert(ty, (prop, one));
            goal.types.insert(term, (ty, LevelId(0)));
            goal.assumptions.push((ty, term));
        }
        goal.sides = goal.equality(&equality_members);
        Ok(goal)
    }
}

impl Goal {
    pub fn declaration(&self) -> &str {
        &self.name
    }

    /// Render the statement without running a strategy or spending kernel fuel.
    pub fn proof_state(&self) -> ProofState {
        let env = &self.env;
        let binders: Vec<_> = self.binders.iter().map(|b| (b.name, b.domain)).collect();
        let target = state::show(self.target, |x, under| {
            state::raw(&env.names, &env.levels, &env.exprs, x, |i| {
                self.binders
                    .iter()
                    .rev()
                    .nth((i as usize).checked_sub(under)?)
                    .map(|b| state::label(&env.names, b.name))
            })
        });
        ProofState::statement(
            &env.names,
            &env.levels,
            &env.exprs,
            &binders,
            std::iter::once(target),
        )
    }

    fn add(&mut self, expr: Expr) -> Result<ExprId> {
        let id = self.env.exprs.len();
        ensure!(
            id - self.start < kernel::TERM_LIMIT,
            "proof construction limit exceeded"
        );
        self.env.exprs.push(expr);
        Ok(ExprId(id))
    }

    fn var(&mut self, i: u64) -> Result<ExprId> {
        if let Some(&v) = self.variables.get(&i) {
            return Ok(v);
        }
        let v = self.add(Expr::BVar(i))?;
        self.variables.insert(i, v);
        Ok(v)
    }

    // Move a binder's domain into the final context. Do not shift variables
    // introduced inside the domain. Shared nodes can occur at different depths.
    fn lift(&mut self, root: ExprId, amount: u64) -> Result<ExprId> {
        let mut stack = vec![(root, 0u64)];
        let mut seen = HashMap::new();
        while let Some((id, depth)) = stack.pop() {
            if seen.contains_key(&(id, depth)) {
                continue;
            }
            let mut expr = self.env.expr(id).clone();
            let inner = depth + 1;
            let children = match &expr {
                Expr::Lam(b) | Expr::Forall(b) => vec![(b.domain, depth), (b.body, inner)],
                Expr::App(f, x) => vec![(*f, depth), (*x, depth)],
                Expr::Let {
                    ty, value, body, ..
                } => vec![(*ty, depth), (*value, depth), (*body, inner)],
                Expr::BVar(i) if *i >= depth => {
                    let var =
                        self.var(i.checked_add(amount).context("variable index overflow")?)?;
                    seen.insert((id, depth), var);
                    continue;
                }
                Expr::BVar(_) | Expr::Const(..) | Expr::Sort(_) | Expr::Nat(_) | Expr::Str(_) => {
                    seen.insert((id, depth), id);
                    continue;
                }
                _ => bail!("unsupported hypothesis type"),
            };
            if children.iter().any(|key| !seen.contains_key(key)) {
                stack.push((id, depth));
                stack.extend(children);
                continue;
            }
            match &mut expr {
                Expr::Lam(b) | Expr::Forall(b) => {
                    b.domain = seen[&(b.domain, depth)];
                    b.body = seen[&(b.body, inner)];
                }
                Expr::App(f, x) => {
                    *f = seen[&(*f, depth)];
                    *x = seen[&(*x, depth)];
                }
                Expr::Let {
                    ty, value, body, ..
                } => {
                    *ty = seen[&(*ty, depth)];
                    *value = seen[&(*value, depth)];
                    *body = seen[&(*body, inner)];
                }
                _ => unreachable!(),
            }
            seen.insert((id, depth), self.add(expr)?);
        }
        Ok(seen[&(root, 0)])
    }

    fn equality(&mut self, members: &HashSet<NameId>) -> Option<[ExprId; 2]> {
        let Expr::App(f, rhs) = *self.env.expr(self.target) else {
            return None;
        };
        let Expr::App(f, lhs) = *self.env.expr(f) else {
            return None;
        };
        let Expr::App(f, ty) = *self.env.expr(f) else {
            return None;
        };
        let Expr::Const(name, levels) = self.env.expr(f) else {
            return None;
        };
        if !members.contains(name)
            || !matches!(self.env.declaration(*name)?.kind, Kind::Inductive { .. })
        {
            return None;
        }
        let [level] = levels.as_ref() else {
            return None;
        };
        let mut sides = [lhs, rhs];
        for x in &mut sides {
            if let Expr::BVar(i) = *self.env.expr(*x) {
                *x = *self.variables.entry(i).or_insert(*x);
            }
            self.types.entry(*x).or_insert((ty, *level));
        }
        Some(sides)
    }

    pub(super) fn term(&self, id: ExprId) -> Term {
        Term {
            scope: self.scope.clone(),
            id,
        }
    }

    fn local(&self, term: &Term) -> Result<ExprId> {
        ensure!(
            Rc::ptr_eq(&self.scope, &term.scope),
            "candidate belongs to another proof scope"
        );
        Ok(term.id)
    }

    pub fn target(&self) -> Term {
        self.term(self.target)
    }

    pub fn hypotheses(&self) -> impl Iterator<Item = (Term, Term)> + '_ {
        self.assumptions
            .iter()
            .map(|&(ty, term)| (self.term(ty), self.term(term)))
    }

    /// Translate only a current hypothesis back into its original binder
    /// number. The term's arena index is never meaningful to the caller.
    pub fn hypothesis_slot(&self, term: &Term) -> Result<usize> {
        let id = self.local(term)?;
        ensure!(
            self.assumptions.iter().any(|&(_, local)| local == id),
            "expected a local hypothesis from this proof goal"
        );
        let Expr::BVar(i) = self.env.expr(id) else {
            bail!("invalid hypothesis")
        };
        Ok(self.binders.len() - 1 - *i as usize)
    }

    pub fn equality_sides(&self) -> Option<[Term; 2]> {
        self.sides.map(|sides| sides.map(|id| self.term(id)))
    }

    /// Only read a literal already in this scope. Do not normalize a term
    /// or silently truncate an arbitrary-precision numeral for a worker.
    pub fn nat_value(&self, x: &Term) -> Result<Option<i64>> {
        Ok(match self.env.expr(self.local(x)?) {
            Expr::Nat(digits) => digits.parse().ok(),
            _ => None,
        })
    }

    // Reuse the checked carrier and universe of a Nat equality. This keeps
    // candidate construction within the original statement's dependencies.
    fn nat_carrier(&self) -> Option<(ExprId, LevelId)> {
        let pair = *self.types.get(&self.sides?[0])?;
        let Expr::Const(name, levels) = self.env.expr(pair.0) else {
            return None;
        };
        (levels.is_empty() && *name == self.env.find("Nat")?.name).then_some(pair)
    }

    pub fn mk_nat(&mut self, n: i64) -> Result<Option<Term>> {
        let Some(pair) = self.nat_carrier() else {
            return Ok(None);
        };
        if n < 0 {
            return Ok(None);
        }
        let id = self.add(Expr::Nat(n.to_string().into()))?;
        self.types.insert(id, pair);
        Ok(Some(self.term(id)))
    }

    /// Preserve the candidate's arithmetic in the proof. Only the kernel
    /// decides whether the result is definitionally equal to the goal.
    pub fn mk_nat_binary(&mut self, op: &str, a: &Term, b: &Term) -> Result<Option<Term>> {
        let (a, b) = (self.local(a)?, self.local(b)?);
        let Some(pair) = self.nat_carrier() else {
            return Ok(None);
        };
        if !matches!(op, "Nat.add" | "Nat.mul")
            || self.types.get(&a) != Some(&pair)
            || self.types.get(&b) != Some(&pair)
        {
            return Ok(None);
        }
        let Some(name) = self.env.find(op).map(|d| d.name) else {
            return Ok(None);
        };
        if !self.available.contains(&name) {
            return Ok(None);
        }
        let f = self.add(Expr::Const(name, Box::new([])))?;
        let lhs = self.add(Expr::App(f, a))?;
        let id = self.add(Expr::App(lhs, b))?;
        self.types.insert(id, pair);
        Ok(Some(self.term(id)))
    }

    /// Build f.{u} A x from x : A when f starts with {A : Sort u} (x : A).
    /// The kernel checks the resulting application against the fixed goal.
    pub fn mk_app(&mut self, name: &str, arg: &Term) -> Result<Option<Term>> {
        let x = self.local(arg)?;
        let Some(d) = self.env.find(&name.replace("::", ".")) else {
            return Ok(None);
        };
        let n = d.name;
        if !self.available.contains(&n) {
            return Ok(None);
        }
        if let Some(&id) = self.applications.get(&(n, x)) {
            return Ok(Some(self.term(id)));
        }
        let Some(&(ty, level)) = self.types.get(&x) else {
            return Ok(None);
        };
        let [u] = d.level_params.as_slice() else {
            return Ok(None);
        };
        let Expr::Forall(a) = self.env.expr(d.ty) else {
            return Ok(None);
        };
        let Expr::Sort(l) = self.env.expr(a.domain) else {
            return Ok(None);
        };
        let Expr::Forall(b) = self.env.expr(a.body) else {
            return Ok(None);
        };
        if !matches!(a.info, BinderInfo::Implicit | BinderInfo::StrictImplicit)
            || !matches!(self.env.level(*l), Level::Param(v) if v == u)
            || b.info != BinderInfo::Default
            || !matches!(self.env.expr(b.domain), Expr::BVar(0))
        {
            return Ok(None);
        }
        let returns_a = matches!(self.env.expr(b.body), Expr::BVar(1));
        let f = self.add(Expr::Const(n, Box::new([level])))?;
        let applied = self.add(Expr::App(f, ty))?;
        let result = self.add(Expr::App(applied, x))?;
        if returns_a {
            self.types.insert(result, (ty, level));
        }
        self.applications.insert((n, x), result);
        Ok(Some(self.term(result)))
    }

    // Close both expressions over precisely the same binders. The kernel
    // reopens corresponding lambdas with one common fresh local.
    fn close(&mut self, mut body: ExprId) -> Result<ExprId> {
        for i in (0..self.binders.len()).rev() {
            let mut binder = self.binders[i].clone();
            binder.body = body;
            body = self.add(Expr::Lam(binder))?;
        }
        Ok(body)
    }

    pub fn is_def_eq(&mut self, lhs: &Term, rhs: &Term) -> Result<bool> {
        let (a, b) = (self.local(lhs)?, self.local(rhs)?);
        if a == b {
            return Ok(true);
        }
        let key = if a.0 < b.0 { (a, b) } else { (b, a) };
        if let Some(&answer) = self.comparisons.get(&key) {
            return Ok(answer);
        }
        ensure!(
            self.comparisons.len() < kernel::TERM_LIMIT,
            "proof comparison limit exceeded"
        );
        let start = self.env.exprs.len();
        let answer = (|| {
            let left = self.close(a)?;
            let right = self.close(b)?;
            self.env.convertible(&self.name, left, right, &self.options)
        })();
        // Temporary lambda nodes are never exposed to the tactic.
        self.env.exprs.truncate(start);
        let answer = answer?;
        self.comparisons.insert(key, answer);
        Ok(answer)
    }

    /// Rebuild the lambda spine from the statement, never from the old value.
    pub fn solve(mut self, candidate: &Term) -> Result<Solution> {
        let body = self.close(self.local(candidate)?)?;
        let root = self.env.find(&self.name).context("missing target")?.name;
        let Kind::Theorem { value, .. } = &mut self.env.declarations[&root].kind else {
            bail!("expected a theorem");
        };
        *value = body;
        // An explicit proof can use definitions absent from the statement.
        // Include only dependencies actually reached by the kernel.
        let checked = self
            .options
            .checker(&self.env)
            .check_named(&self.name, true)?;
        self.available
            .extend(checked.dependencies().map(|d| d.name));
        self.env.complete_groups(&mut self.available);
        Ok(Solution {
            options: self.options,
            report: checked.axiom_report(),
            env: Arc::new(self.env),
            name: self.name,
            root,
            body,
            deps: self.available,
        })
    }

    pub fn emit(self, candidate: &Term) -> Result<String> {
        self.solve(candidate)?.emit()
    }
}

/// A checked in-memory candidate. Serialization is deferred until export.
pub struct Solution {
    options: ProofOptions,
    report: AxiomReport,
    env: Arc<Pending>,
    name: String,
    root: NameId,
    body: ExprId,
    deps: HashSet<NameId>,
}

impl Pending {
    /// Check the entire applied proof before retaining its export closure.
    pub fn solve_claim(self, name: &str, options: impl Into<ProofOptions>) -> Result<Solution> {
        Arc::new(self).solve_shared_claim(name, options.into())
    }

    /// Only the read-only terms are shared. Always create a new checker,
    /// permission audit and resource ledger for this request.
    pub fn solve_shared_claim(
        self: Arc<Self>,
        name: &str,
        options: ProofOptions,
    ) -> Result<Solution> {
        let checked = options.checker(&self).check_named(name, true)?;
        let report = checked.axiom_report();
        let mut deps = checked.dependencies().map(|d| d.name).collect();
        self.complete_groups(&mut deps);
        let root = self.find(name).context("missing claim")?;
        let body = root.value().context("missing proof")?;
        let root = root.name;
        Ok(Solution {
            options,
            report,
            env: self,
            name: name.into(),
            root,
            body,
            deps,
        })
    }
}

impl Solution {
    pub fn axiom_report(&self) -> &AxiomReport {
        &self.report
    }

    pub fn emit(&self) -> Result<String> {
        let out = self.env.export(self.root, self.body, &self.deps)?;
        let fresh = Pending::read(out.as_bytes())?;
        let verified =
            self.env
                .verify_as_with_policy(&self.name, &fresh, &self.name, self.options.clone())?;
        ensure!(
            verified.axiom_report() == self.report,
            "exported proof dependencies changed"
        );
        Ok(out)
    }
}
