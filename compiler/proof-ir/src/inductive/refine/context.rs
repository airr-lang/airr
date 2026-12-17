//! A writable strategy sees only this attempt's local slots and pending goals.
//! No tactic or snapshot survives in the emitted proof.
use super::rewrite::Rewrite;
use super::*;

struct Snapshot {
    parts: Vec<Part>,
    goals: Vec<(Id, Id)>,
    exprs: usize,
    names: usize,
}

/// An isolated first-order invocation. Indices are local to the invocation.
/// Only the host can turn them into opaque AirR handles.
pub struct Refinement {
    path: String,
    statement: (ExprId, usize),
    options: ProofOptions,
    b: Builder,
    locals: IndexMap<String, usize>,
    telescope: Vec<(NameId, ExprId)>,
    nat: ExprId,
    slots: Vec<Id>,
    parts: Vec<Part>,
    goals: Vec<(Id, Id)>,
    hypotheses: Vec<(Id, Id)>,
    fuel: usize,
    saved: Vec<Snapshot>,
}

impl Attempt<'_> {
    pub(super) fn run_context(
        &mut self,
        call: &ProofCall,
        slots: &[Id],
        script: &mut Script<'_, '_>,
        optional: bool,
    ) -> Result<()> {
        *self.fuel = self
            .fuel
            .checked_sub(self.b.exprs.len() + self.parts.len() + self.goals.len() + slots.len())
            .context("proof refinement work limit exceeded")?;
        let mut ctx = Refinement {
            path: script.path.to_owned(),
            statement: script.statement,
            options: script.select.options.clone(),
            b: self.b.clone(),
            locals: self.locals.clone(),
            telescope: self.telescope.clone(),
            nat: self.nat,
            slots: slots.to_vec(),
            parts: self.parts.clone(),
            goals: self.goals.clone(),
            hypotheses: vec![],
            fuel: *self.fuel,
            saved: vec![],
        };
        ctx.hypotheses = ctx.with_attempt(|a, slots| {
            let mut hyps = vec![];
            for (i, &slot) in slots.iter().enumerate() {
                let ty = a.telescope[i].1;
                // Keep proof binders, including intro, let and induction hypotheses.
                // A variable of type T is evidence only when T : Prop.
                match a.b.exprs[ty.0] {
                    Expr::Sort(_) => continue,
                    Expr::Forall(ref b) if matches!(a.b.exprs[b.body.0], Expr::Sort(_)) => continue,
                    Expr::BVar(n) => {
                        let j = i
                            .checked_sub(usize::try_from(n)? + 1)
                            .context("invalid proof variable")?;
                        if !matches!(a.b.exprs[a.telescope[j].1.0], Expr::Sort(LevelId(0))) {
                            continue;
                        }
                    }
                    _ if a.same_leaf(ty, a.nat) => continue,
                    _ => (),
                }
                hyps.push((a.read(ty, &slots[..i], 0)?, slot));
            }
            Ok(hyps)
        })?;
        let (ctx, outcome) = (script.select.context)(script.path, call, ctx)?;
        *self.fuel = ctx.fuel;
        if optional && outcome.is_err() {
            return Ok(());
        }
        // A failed alternative is discarded by Builder::refine after the
        // observer has seen the actual remaining goals at the failure.
        *self.b = ctx.b;
        self.parts = ctx.parts;
        self.goals = ctx.goals;
        outcome.map_err(|why| Mismatch(format!("{}: {why}", call.action.text)).into())
    }
}

impl Refinement {
    fn with_attempt<T>(
        &mut self,
        f: impl FnOnce(&mut Attempt<'_>, &[Id]) -> Result<T>,
    ) -> Result<T> {
        use std::mem::take;
        let mut a = Attempt {
            b: &mut self.b,
            annotation: None,
            locals: take(&mut self.locals),
            telescope: take(&mut self.telescope),
            nat: self.nat,
            parts: take(&mut self.parts),
            goals: take(&mut self.goals),
            opening: None,
            active: None,
            step: None,
            insertion: None,
            fuel: &mut self.fuel,
        };
        let result = f(&mut a, &self.slots);
        self.locals = a.locals;
        self.telescope = a.telescope;
        self.parts = a.parts;
        self.goals = a.goals;
        result
    }

    pub fn goals(&self) -> impl Iterator<Item = Id> + '_ {
        self.goals.iter().rev().map(|&(slot, _)| slot)
    }
    pub fn target(&self) -> Option<Id> {
        self.goals.last().map(|&(_, ty)| ty)
    }
    pub fn goal_target(&self, slot: Id) -> Option<Id> {
        self.goals
            .iter()
            .find(|&&(id, _)| id == slot)
            .map(|&(_, ty)| ty)
    }
    pub fn hypotheses(&self) -> &[(Id, Id)] {
        &self.hypotheses
    }

    fn check(&self, x: Id) -> Result<()> {
        ensure!(x < self.parts.len(), "invalid proof expression");
        Ok(())
    }

    fn snapshot(&mut self) -> Result<Snapshot> {
        self.fuel = self
            .fuel
            .checked_sub(self.parts.len() + self.goals.len())
            .context("proof refinement work limit exceeded")?;
        Ok(Snapshot {
            parts: self.parts.clone(),
            goals: self.goals.clone(),
            exprs: self.b.exprs.len(),
            names: self.b.names.len(),
        })
    }

    fn rollback(&mut self, state: Snapshot) {
        self.parts = state.parts;
        self.goals = state.goals;
        self.b.exprs.truncate(state.exprs);
        self.b.names.truncate(state.names);
    }

    pub fn save(&mut self) -> Result<usize> {
        let state = self.snapshot()?;
        let id = self.saved.len();
        self.saved.push(state);
        Ok(id)
    }
    pub fn restore(&mut self, id: usize) -> Result<()> {
        let s = self.saved.get(id).context("invalid proof snapshot")?;
        self.fuel = self
            .fuel
            .checked_sub(s.parts.len() + s.goals.len())
            .context("proof refinement work limit exceeded")?;
        self.parts.clone_from(&s.parts);
        self.goals.clone_from(&s.goals);
        self.b.exprs.truncate(s.exprs);
        self.b.names.truncate(s.names);
        self.saved.truncate(id + 1);
        Ok(())
    }

    // A failed unification may already have filled shared holes. Roll back
    // even if the AirR tactic catches the failure and continues searching.
    fn trial(
        &mut self,
        f: impl FnOnce(&mut Attempt<'_>, &[Id]) -> Result<()>,
    ) -> Result<Result<(), String>> {
        let checkpoint = self.snapshot()?;
        match self.with_attempt(f) {
            Ok(()) => Ok(Ok(())),
            Err(e) if e.is::<Mismatch>() => {
                self.rollback(checkpoint);
                Ok(Err(e.to_string()))
            }
            Err(e) => Err(e),
        }
    }

    pub fn is_def_eq(&mut self, a: Id, b: Id) -> Result<bool> {
        self.check(a)?;
        self.check(b)?;
        if self.trial(|ctx, _| ctx.unify(a, b))?.is_ok() {
            return Ok(true);
        }
        // After rolling back a partial match, the kernel can compare terms
        // with no remaining holes (e.g. 2 + 3 and 5). Close both over exactly
        // the current telescope, including any branch-local hypotheses.
        let start = self.b.exprs.len();
        let terms = self.with_attempt(|ctx, _| Ok([ctx.emit(a, 0)?, ctx.emit(b, 0)?]));
        let [left, right] = match terms {
            Ok(ids) => ids,
            Err(e) if e.is::<Mismatch>() => {
                self.b.exprs.truncate(start);
                return Ok(false);
            }
            Err(e) => return Err(e),
        };
        self.fuel = self
            .fuel
            .checked_sub(self.b.exprs.len() + 3 * self.telescope.len())
            .context("proof refinement work limit exceeded")?;
        let mut env = self.b.clone();
        self.b.exprs.truncate(start);
        let [left, right] = [left, right].map(|mut body| {
            for &(name, ty) in self.telescope.iter().rev() {
                body = env.binder(name, ty, body, BinderInfo::Default, true);
            }
            body
        });
        let name = env.path(&self.path)?;
        // The temporary arena reserves the original theorem, just like
        // into_goal. No proof under construction can be used as evidence.
        let (mut ty, count) = self.statement;
        for &(name, domain) in self.telescope[..count].iter().rev() {
            ty = env.pi(name, domain, ty);
        }
        env.declare(
            name,
            vec![],
            ty,
            Kind::Theorem {
                value: ty,
                all: vec![name],
            },
        )?;
        env.pending()
            .convertible(&self.path, left, right, &self.options)
    }

    pub fn sides(&mut self, ty: Id) -> Result<Option<[Id; 2]>> {
        self.check(ty)?;
        self.with_attempt(|a, _| a.sides(ty))
    }

    pub fn nat_value(&mut self, term: Id) -> Result<Option<i64>> {
        self.check(term)?;
        self.with_attempt(|a, _| {
            let term = a.root(term)?;
            if let Part::Leaf(id) = a.parts[term]
                && let Expr::Nat(digits) = &a.b.exprs[id.0]
            {
                return Ok(digits.parse().ok());
            }
            Ok(None)
        })
    }

    /// Use the same typed application and rollback as
    /// `apply(Exists::intro, n)`. The instantiated body remains a goal.
    pub fn witness(&mut self, n: u64) -> Result<Result<(), String>> {
        self.apply(
            &[
                ProofPath {
                    text: "Exists::intro".into(),
                    token: 0,
                    arity: 1,
                },
                ProofPath {
                    text: n.to_string(),
                    token: 0,
                    arity: 0,
                },
            ],
            true,
        )
    }

    pub fn close_local(&mut self, term: Id) -> Result<Result<(), String>> {
        let Some(&(domain, _)) = self.hypotheses.iter().find(|&&(_, slot)| slot == term) else {
            return Ok(Err("expected a local proof".into()));
        };
        let want = self.target().context("no remaining proof goal")?;
        if !self.is_def_eq(want, domain)? {
            return Ok(Err("local proof type mismatch".into()));
        }
        self.with_attempt(|a, _| {
            let (slot, _) = a.goals.pop().context("no remaining proof goal")?;
            a.assign(slot, term)
        })?;
        Ok(Ok(()))
    }

    pub fn close_refl(&mut self, value: Id) -> Result<Result<(), String>> {
        self.check(value)?;
        let want = self.target().context("no remaining proof goal")?;
        let Some([lhs, rhs]) = self.sides(want)? else {
            return Ok(Err("expected an equality goal".into()));
        };
        let checkpoint = self.snapshot()?;
        if !self.is_def_eq(lhs, value)? || !self.is_def_eq(rhs, value)? {
            self.rollback(checkpoint);
            return Ok(Err("Eq::refl does not match the goal".into()));
        }
        self.with_attempt(|a, _| {
            let (slot, _) = a.goals.pop().context("no remaining proof goal")?;
            a.close_refl(slot, want, value)
        })?;
        Ok(Ok(()))
    }

    pub fn apply(&mut self, terms: &[ProofPath], premises: bool) -> Result<Result<(), String>> {
        self.trial(|a, slots| {
            let (slot, want) = a.goals.pop().context("no remaining proof goal")?;
            let mut terms = terms;
            a.fill(slot, want, &mut terms, 0, premises, 0, slots)?;
            ensure!(terms.is_empty(), "unexpected proof argument");
            Ok(())
        })
    }

    pub fn rewrite(&mut self, rule: &[ProofPath]) -> Result<Result<bool, String>> {
        self.probe_rewrite(Rewrite::Rule(rule))
    }

    pub fn rewrite_local(&mut self, proof: Id) -> Result<Result<bool, String>> {
        let Some(&(ty, _)) = self.hypotheses.iter().find(|&&(_, slot)| slot == proof) else {
            return Ok(Err("expected a local proof".into()));
        };
        self.probe_rewrite(Rewrite::Local { proof, ty })
    }

    pub fn simplify(&mut self) -> Result<Result<bool, String>> {
        self.probe_rewrite(Rewrite::Simplify)
    }

    pub fn normalize_nat(&mut self, rules: &[&str]) -> Result<Result<(), String>> {
        self.trial(|a, _| a.normalize_nat(rules))
    }

    /// Return the row width, premise count, goal row, then premise rows.
    pub fn nat_linear_rows(&mut self) -> Result<Result<Vec<i64>, String>> {
        let hypotheses = self.hypotheses.clone();
        match self.with_attempt(|a, slots| a.nat_linear_rows(slots, &hypotheses)) {
            Ok(rows) => Ok(Ok(rows)),
            Err(e) if e.is::<Mismatch>() => Ok(Err(e.to_string())),
            Err(e) => Err(e),
        }
    }

    /// Rebuild the inequalities from the current goal before replaying a certificate.
    pub fn nat_combination(
        &mut self,
        rules: &[&str],
        weights: &[i64],
    ) -> Result<Result<(), String>> {
        let hypotheses = self.hypotheses.clone();
        self.trial(|a, slots| a.nat_combination(slots, &hypotheses, rules, weights))
    }

    /// A miss retains neither assignments nor fresh holes. Work is still charged.
    fn probe_rewrite(&mut self, rule: Rewrite<'_>) -> Result<Result<bool, String>> {
        let checkpoint = self.snapshot()?;
        let result = self.with_attempt(|a, slots| a.rewrite_main(rule, slots));
        if !matches!(result, Ok(true)) {
            self.rollback(checkpoint);
        }
        match result {
            Ok(changed) => Ok(Ok(changed)),
            Err(e) if e.is::<Mismatch>() => Ok(Err(e.to_string())),
            Err(e) => Err(e),
        }
    }

    /// Compare without assigning a metavariable shared with another goal.
    pub fn same_target(&mut self, old: Id) -> Result<bool> {
        self.check(old)?;
        let current = self.target().context("no remaining proof goal")?;
        self.with_attempt(|a, _| a.identical(old, current))
    }
}
