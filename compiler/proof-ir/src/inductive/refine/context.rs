//! A writable strategy sees only this attempt's local slots and pending goals.
//! No tactic or snapshot survives in the emitted proof.
use super::rewrite::Rewrite;
use super::*;
mod expressions;
mod frontier;
mod goals;
mod search;

struct Snapshot {
    parts: Vec<Part>,
    goals: Vec<(Id, Id)>,
    exprs: usize,
    names: usize,
    levels: usize,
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
    frontier: Option<Box<frontier::Frontier>>,
    focused: Vec<goals::Focus>,
    failure_hint: Option<crate::WorkerHint>,
    failure_search: Option<Box<crate::SearchReport>>,
}

impl Attempt<'_> {
    fn refinement(&mut self, slots: &[Id], script: &Script<'_, '_>) -> Result<Refinement> {
        *self.fuel = self
            .fuel
            .checked_sub(self.b.exprs.len() + self.parts.len() + self.goals.len() + slots.len())
            .context("proof refinement work limit exceeded")?;
        Ok(Refinement {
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
            frontier: None,
            focused: vec![],
            failure_hint: None,
            failure_search: None,
        })
    }

    // An explicit reflexivity proof only needs a read-only comparison.
    // Avoid cloning the whole elaboration environment for each side.
    pub(super) fn convertible(
        &mut self,
        a: Id,
        b: Id,
        path: &str,
        statement: (ExprId, usize),
        options: &ProofOptions,
    ) -> Result<bool> {
        let start = self.b.exprs.len();
        let names = self.b.names.len();
        let levels = self.b.levels.len();
        let terms = self
            .emit(a, 0)
            .and_then(|left| self.emit(b, 0).map(|right| [left, right]));
        let result = match terms {
            Ok([left, right]) => self.compare_closed(left, right, path, statement, options),
            Err(e) if e.is::<Mismatch>() => Ok(false),
            Err(e) => Err(e),
        };
        self.b.exprs.truncate(start);
        self.b.names.truncate(names);
        self.b.levels.truncate(levels);
        result
    }

    fn compare_closed(
        &mut self,
        left: ExprId,
        right: ExprId,
        path: &str,
        statement: (ExprId, usize),
        options: &ProofOptions,
    ) -> Result<bool> {
        // Charge the source and the closing binders. The immutable library
        // is not copied. The kernel meters its actual use on every request.
        *self.fuel = self
            .fuel
            .checked_sub(self.b.source_terms() + 3 * self.telescope.len())
            .context("proof refinement work limit exceeded")?;
        let env = &mut *self.b;
        let [left, right] = [left, right].map(|mut body| {
            for &(name, ty) in self.telescope.iter().rev() {
                body = env.binder(name, ty, body, BinderInfo::Default, true);
            }
            body
        });
        let name = env.path(path)?;
        // The temporary declaration reserves the original theorem, just like
        // into_goal. No proof under construction can be used as evidence.
        let (mut ty, count) = statement;
        // A type family contributes the universe of its codomain, just
        // as a Sort(_) or Type(_) binder contributes its own universe.
        let levels = self.telescope[..count]
            .iter()
            .filter_map(|&(_, domain)| {
                let u = match env.exprs[domain.0] {
                    Expr::Sort(u) => u,
                    _ => env.family_type(domain)?.1,
                };
                env.level_parameter(u).map(|(p, _)| p)
            })
            .collect::<indexmap::IndexSet<_>>();
        for &(name, domain) in self.telescope[..count].iter().rev() {
            ty = env.pi(name, domain, ty);
        }
        env.declare(
            name,
            levels.into_iter().collect(),
            ty,
            Kind::Theorem {
                value: ty,
                all: vec![name],
            },
        )?;
        let result = env.with_pending(|input| input.convertible(path, left, right, options));
        env.declarations.pop();
        result
    }

    /// Registered rules use the same speculative equality transport as
    /// ProofContext. Unproved conditions never become assumptions.
    pub(super) fn simp_registered(
        &mut self,
        slots: &[Id],
        script: &Script<'_, '_>,
        rules: &[Vec<ProofPath>],
        siblings: usize,
        initial: Id,
    ) -> Result<()> {
        let mut ctx = self.refinement(slots, script)?;
        ctx.extend_hypotheses(0)?;
        let mut history = Vec::new();
        while ctx.goals.len() > siblings {
            let goal = ctx.target().unwrap();
            let mut closed = false;
            for (ty, local) in ctx.hypotheses.clone() {
                if ctx.same_term(goal, ty)? && ctx.close_local(local)?.is_ok() {
                    closed = true;
                    break;
                }
            }
            if closed {
                continue;
            }
            for &id in &history {
                if ctx.same_goals(id)? {
                    bail!(Mismatch("simp rewrite cycle".into()));
                }
            }
            if history.len() >= 64 {
                bail!(Mismatch("simp exhausted 64 steps".into()));
            }
            history.push(ctx.save()?);
            if matches!(ctx.simplify()?, Ok(true)) {
                continue;
            }
            let mut changed = false;
            for rule in rules {
                if matches!(ctx.simp_rule(rule)?, Ok(true)) {
                    changed = true;
                    break;
                }
            }
            if !changed {
                if ctx.goals.len() == siblings + 1 && ctx.same_term(goal, initial)? {
                    bail!(Mismatch("simp made no progress".into()));
                }
                break;
            }
        }
        *self.fuel = ctx.fuel;
        *self.b = ctx.b;
        self.parts = ctx.parts;
        self.goals = ctx.goals;
        Ok(())
    }

    pub(super) fn run_context(
        &mut self,
        call: &ProofCall,
        slots: &[Id],
        script: &mut Script<'_, '_>,
        optional: bool,
    ) -> Result<()> {
        let mut ctx = self.refinement(slots, script)?;
        ctx.extend_hypotheses(0)?;
        let (ctx, outcome) = (script.select.context)(script.path, call, ctx)?;
        ensure!(ctx.focused.is_empty(), "unfinished proof callback");
        *self.fuel = ctx.fuel;
        if optional && outcome.is_err() {
            return Ok(());
        }
        // A failed alternative is discarded by Builder::refine after the
        // observer has seen the actual remaining goals at the failure.
        *self.b = ctx.b;
        self.parts = ctx.parts;
        self.goals = ctx.goals;
        outcome.map_err(|why| {
            let error = anyhow::Error::new(Mismatch(format!("{}: {why}", call.action.text)));
            let error = match ctx.failure_search {
                Some(report) => error.context(*report),
                None => error,
            };
            match ctx.failure_hint {
                Some(hint) => error.context(hint),
                None => error,
            }
        })
    }
}

impl Refinement {
    fn extend_hypotheses(&mut self, start: usize) -> Result<()> {
        let added = self.with_attempt(|a, slots| {
            let mut hyps = vec![];
            for (i, &slot) in slots.iter().enumerate().skip(start) {
                if a.shadowed(i) {
                    continue;
                }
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
        self.hypotheses.extend(added);
        Ok(())
    }

    /// Only the final failing alternative can contribute a diagnostic hint.
    pub fn set_failure_hint(&mut self, hint: crate::WorkerHint) {
        self.failure_hint = Some(hint);
    }

    pub fn set_failure_search(&mut self, report: Box<crate::SearchReport>) {
        self.failure_search = Some(report);
    }

    fn with_attempt<T>(
        &mut self,
        f: impl FnOnce(&mut Attempt<'_>, &[Id]) -> Result<T>,
    ) -> Result<T> {
        use std::mem::take;
        let mut a = Attempt {
            infer_from_premises: false,
            b: &mut self.b,
            annotation: None,
            locals: take(&mut self.locals),
            telescope: take(&mut self.telescope),
            nat: self.nat,
            parts: take(&mut self.parts),
            active_constants: Vec::new(),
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
    /// Re-elaborate the printed application in an isolated telescope before
    /// returning it. A failed diagnostic cannot affect proof refinement.
    pub fn checked_suggestion(
        &mut self,
        slot: Id,
        goal: Id,
        aliases: &[(String, String)],
    ) -> Option<String> {
        self.check(slot).ok()?;
        self.check(goal).ok()?;
        self.with_attempt(|a, _| {
            if let Ok(Some(step)) = a.suggest_with(goal, Some((slot, aliases))) {
                return Ok(Some(step));
            }
            a.suggest(goal)
        })
        .ok()
        .flatten()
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

    pub fn local_slot(&self, name: &str) -> Option<Id> {
        self.locals.get(name).map(|&i| self.slots[i])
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
            levels: self.b.levels.len(),
        })
    }

    fn rollback(&mut self, state: Snapshot) {
        self.parts = state.parts;
        self.goals = state.goals;
        self.b.exprs.truncate(state.exprs);
        self.b.names.truncate(state.names);
        self.b.levels.truncate(state.levels);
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
        self.b.levels.truncate(s.levels);
        self.saved.truncate(id + 1);
        Ok(())
    }

    // A failed unification may already have filled shared holes. Roll back
    // even if the AirR tactic catches the failure and continues searching.
    fn trial<T>(
        &mut self,
        f: impl FnOnce(&mut Attempt<'_>, &[Id]) -> Result<T>,
    ) -> Result<Result<T, String>> {
        self.transaction(|ctx| ctx.with_attempt(f))
    }

    fn transaction<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<Result<T, String>> {
        let checkpoint = self.snapshot()?;
        match f(self) {
            Ok(value) => Ok(Ok(value)),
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
        let matched = self.transaction(|ctx| {
            let mut assigned = std::collections::HashSet::new();
            ctx.with_attempt(|attempt, _| {
                attempt.unify_tracking(a, b, |hole| {
                    assigned.insert(hole);
                })
            })?;
            if !assigned.is_empty() && ctx.assigned_goal(&assigned) {
                bail!(Mismatch("unification cannot fill a pending goal".into()));
            }
            Ok(())
        })?;
        if matched.is_ok() {
            return Ok(true);
        }
        self.convertible(a, b)
    }

    /// Treat unsolved variables as rigid. Never assign a shared hole.
    pub fn is_def_eq_readonly(&mut self, a: Id, b: Id) -> Result<bool> {
        self.check(a)?;
        self.check(b)?;
        if self.with_attempt(|ctx, _| ctx.identical(a, b))? {
            return Ok(true);
        }
        self.convertible(a, b)
    }

    /// Probe the assigning comparison, undoing even a successful match.
    pub fn can_unify(&mut self, a: Id, b: Id) -> Result<bool> {
        let state = self.snapshot()?;
        let result = self.is_def_eq(a, b);
        self.rollback(state);
        result
    }

    fn convertible(&mut self, a: Id, b: Id) -> Result<bool> {
        let (path, statement, options) = (self.path.clone(), self.statement, self.options.clone());
        self.with_attempt(|ctx, _| ctx.convertible(a, b, &path, statement, &options))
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
        self.witness_nat_literal(&n.to_string())
    }

    /// Validate the complete decimal literal before constructing a proof path.
    pub fn witness_nat_literal(&mut self, digits: &str) -> Result<Result<(), String>> {
        Builder::check_nat_literal(digits)?;
        self.apply(
            &[
                ProofPath {
                    text: "Exists::intro".into(),
                    token: 0,
                    arity: 1,
                },
                ProofPath {
                    text: digits.into(),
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
        self.apply_terms(terms, premises, false)
    }

    fn apply_terms(
        &mut self,
        terms: &[ProofPath],
        premises: bool,
        infer: bool,
    ) -> Result<Result<(), String>> {
        self.trial(|a, slots| {
            a.infer_from_premises = infer;
            let (slot, want) = a.goals.pop().context("no remaining proof goal")?;
            let mut terms = terms;
            a.fill(slot, want, &mut terms, 0, premises, 0, slots)?;
            ensure!(terms.is_empty(), "unexpected proof argument");
            Ok(())
        })
    }

    /// Omit just the new arguments fixed by matching the conclusion.
    /// Ordinary apply keeps these goals for scripts that supply them explicitly.
    pub fn apply_inferred(&mut self, terms: &[ProofPath]) -> Result<Result<(), String>> {
        self.infer_arguments(|ctx| ctx.apply_terms(terms, true, true))
    }

    /// Apply a local implication or an already constructed function. Its
    /// identity comes from the current telescope, never from a printed name.
    pub fn apply_expr_inferred(&mut self, term: Id) -> Result<Result<(), String>> {
        self.check(term)?;
        self.infer_arguments(|ctx| {
            ctx.trial(|a, slots| {
                let (slot, want) = a.goals.pop().context("no remaining proof goal")?;
                let actual = a.infer(term, slots, &mut vec![], 0)?;
                let site = ApplicationSite {
                    text: "expression",
                    slot,
                    want,
                    arity: 0,
                    apply: true,
                    rewrite: None,
                    depth: 0,
                    locals: slots,
                };
                a.finish_application(site, term, actual, &mut &[][..])
            })
        })
    }

    fn infer_arguments(
        &mut self,
        apply: impl FnOnce(&mut Self) -> Result<Result<(), String>>,
    ) -> Result<Result<(), String>> {
        let siblings = self
            .goals
            .len()
            .checked_sub(1)
            .context("no remaining proof goal")?;
        let result = apply(self)?;
        if result.is_ok() {
            let mut pending = self.goals.split_off(siblings);
            pending.retain(|&(arg, _)| matches!(self.parts[arg], Part::Hole(None)));
            // A data argument (e.g. the middle index of transitivity)
            // can be inferred when a later premise matches a hypothesis.
            // Keep it as an obligation until then. The last goal runs first.
            if pending.len() > 1 {
                let mut shared = std::collections::HashSet::new();
                self.with_attempt(|a, _| {
                    for &(_, ty) in &pending {
                        a.visit_proof(ty, |i, p| {
                            if matches!(p, Part::Hole(None)) {
                                shared.insert(i);
                            }
                            Ok(())
                        })?;
                    }
                    Ok(())
                })?;
                pending.sort_by_key(|(slot, _)| !shared.contains(slot));
            }
            self.goals.extend(pending);
        }
        Ok(result)
    }

    pub fn rewrite(&mut self, rule: &[ProofPath]) -> Result<Result<bool, String>> {
        self.probe_rewrite(Rewrite::Rule(rule))
    }

    pub fn rewrite_local(&mut self, proof: Id) -> Result<Result<bool, String>> {
        let Some(&(ty, _)) = self.hypotheses.iter().find(|&&(_, slot)| slot == proof) else {
            return Ok(Err("expected a local proof".into()));
        };
        self.probe_rewrite(Rewrite::Term {
            proof,
            ty: Some(ty),
        })
    }

    pub fn simplify(&mut self) -> Result<Result<bool, String>> {
        self.probe_rewrite(Rewrite::Simplify)
    }

    pub fn simp_rule(&mut self, rule: &[ProofPath]) -> Result<Result<bool, String>> {
        self.rewrite(rule)
    }

    pub fn simp_local(&mut self, proof: Id) -> Result<Result<bool, String>> {
        self.check(proof)?;
        self.probe_rewrite(Rewrite::Term { proof, ty: None })
    }

    pub fn normalize_nat(&mut self, rules: &[&str]) -> Result<Result<(), String>> {
        self.trial(|a, _| a.normalize_nat(rules))
    }

    pub fn integer_elimination(&mut self, rules: &[&str]) -> Result<Result<(), String>> {
        let hypotheses = self.hypotheses.clone();
        self.trial(|a, _| a.integer_elimination(&hypotheses, rules, false))
    }

    /// Expand Nat products before elimination. Replay against the original terms.
    pub fn nat_polynomial_elimination(&mut self, rules: &[&str]) -> Result<Result<(), String>> {
        let hypotheses = self.hypotheses.clone();
        self.trial(|a, _| a.integer_elimination(&hypotheses, rules, true))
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
        self.trial(|a, slots| a.nat_combination(slots, &hypotheses, rules, weights, None))
    }

    /// A positive common denominator followed by one numerator per premise.
    /// The last rule cancels the positive factor after normalization.
    pub fn nat_scaled_combination(
        &mut self,
        rules: &[&str],
        certificate: &[i64],
    ) -> Result<Result<(), String>> {
        let Some((&denominator, weights)) = certificate.split_first() else {
            return Ok(Err("linear search found no certificate".into()));
        };
        let Some((&cancel, rules)) = rules.split_last() else {
            return Ok(Err("missing cancellation lemma".into()));
        };
        let hypotheses = self.hypotheses.clone();
        self.trial(|a, slots| {
            a.nat_combination(
                slots,
                &hypotheses,
                rules,
                weights,
                Some((denominator, cancel)),
            )
        })
    }

    /// Only integer coefficients cross the worker boundary. Keep the
    /// original goal in this attempt until its proof is reconstructed.
    pub fn nat_sos(
        &mut self,
        rules: &[&str],
        search: impl FnOnce(&[i64]) -> Result<Vec<i64>>,
    ) -> Result<Result<(), String>> {
        let hypotheses = self.hypotheses.clone();
        self.trial(|a, slots| a.nat_sos(slots, &hypotheses, rules, search))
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
        let current = self.target().context("no remaining proof goal")?;
        self.same_term(old, current)
    }

    pub fn same_term(&mut self, old: Id, current: Id) -> Result<bool> {
        self.check(old)?;
        self.check(current)?;
        self.with_attempt(|a, _| a.identical(old, current))
    }

    pub fn has_mvars(&mut self, term: Id) -> Result<bool> {
        self.check(term)?;
        self.with_attempt(|a, _| {
            let mut open = false;
            a.visit_proof(term, |_, part| {
                open |= matches!(part, Part::Hole(None));
                Ok(())
            })?;
            Ok(open)
        })
    }

    /// Compare the ordered obligations on the active path. Comparing only the
    /// head would prune the second half of a conjunction such as P ∧ P.
    pub fn same_goals(&mut self, saved: usize) -> Result<bool> {
        let snapshot = self.saved.get(saved).context("invalid proof snapshot")?;
        if snapshot.goals.len() != self.goals.len() {
            return Ok(false);
        }
        let states = std::mem::take(&mut self.saved);
        let prior = &states[saved];
        let result = self.with_attempt(|a, _| {
            for (i, &(old, ty)) in prior.goals.iter().enumerate() {
                let (goal, current) = a.goals[i];
                if matches!(prior.parts[old], Part::Hole(None))
                    != matches!(a.parts[goal], Part::Hole(None))
                {
                    return Ok(false);
                }
                // Do not dereference a formerly open hole on both sides.
                // Its assignment may constrain another pending obligation.
                let mut changed = false;
                a.visit_proof(ty, |id, part| {
                    changed |= matches!(part, Part::Hole(Some(_)))
                        && matches!(prior.parts.get(id), Some(Part::Hole(None)));
                    Ok(())
                })?;
                if changed || !a.identical(ty, current)? {
                    return Ok(false);
                }
            }
            Ok(true)
        });
        self.saved = states;
        result
    }
}
