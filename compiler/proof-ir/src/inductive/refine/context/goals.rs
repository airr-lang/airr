//! A focused tactic sees a single queue, but still shares the inference
//! variables of the enclosing proof. A meta callback builds a replacement
//! for one goal and cannot edit the enclosing queue.
use super::*;
use std::collections::{HashMap, HashSet};

pub(super) struct Focus {
    // The refiner pops the last entry first. Collect results in user order
    // until the final merge so all_goals never visits its own output.
    pending: Vec<(Id, Id)>,
    output: Vec<(Id, Id)>,
    first_part: usize,
    outer: usize,
    hypotheses: usize,
}

impl Focus {
    pub(super) fn bytes(&self) -> usize {
        size_of::<Self>()
            + std::mem::size_of_val(self.pending.as_slice())
            + std::mem::size_of_val(self.output.as_slice())
    }
}

impl Refinement {
    /// Slot IDs are append-only between successful child callbacks. Two
    /// branches introducing a local at the same depth get distinct IDs.
    pub fn search_scope(&self) -> Option<usize> {
        self.slots.last().copied()
    }

    /// Link a previously solved sibling into the current proof graph.
    /// No new assumption is made. The kernel checks the resulting term.
    pub fn reuse_sibling(&mut self, ty: Id, proof: Id) -> Result<bool> {
        self.check(ty)?;
        self.check(proof)?;
        self.with_attempt(|a, _| {
            let &(goal, want) = a.goals.last().context("missing sibling goal")?;
            if !a.identical(ty, want)? {
                return Ok(false);
            }
            a.assign(goal, proof)?;
            a.goals.pop();
            Ok(true)
        })
    }

    /// Specialize the declared recursor at the current proposition. Its
    /// minor premises become ordinary focused goals, so they share the
    /// search budget and no constructor-local proof can escape its branch.
    pub fn induction_goals(&mut self, subject: Option<&str>) -> Result<Result<String, String>> {
        self.trial(|a, slots| {
            let (goal, want) = a.goals.pop().context("missing induction goal")?;
            let mut used = HashSet::new();
            a.visit_proof(want, |_, part| {
                match part {
                    Part::Local(i) => {
                        used.insert(i);
                    }
                    Part::Hole(None) => bail!(Mismatch("induction requires a fixed target".into())),
                    _ => {}
                }
                Ok(())
            })?;
            let mut choice = None;
            for (i, &local) in slots.iter().enumerate() {
                let name = a.locals.get_index(i).context("missing local")?.0.clone();
                if subject.is_some_and(|n| n != name) || !used.contains(&i) {
                    continue;
                }
                let ty = a.read(a.telescope[i].1, &slots[..i], 0)?;
                let (family, params) = if a.named_leaf(ty, "Nat")? {
                    (ty, vec![])
                } else if let Some((head, elem)) = a.application(ty)?
                    && a.named_leaf(head, "List")?
                {
                    (head, vec![elem])
                } else {
                    continue;
                };
                if choice.is_some() {
                    bail!(Mismatch(
                        "multiple induction variables, select induction(variable)".into()
                    ));
                }
                choice = Some((name, local, ty, family, params));
            }
            let Some((subject, local, ty, family, mut args)) = choice else {
                bail!(Mismatch(format!(
                    "induction expects a Nat or List variable in the goal, got {}",
                    subject.unwrap_or("none")
                )));
            };
            let var = a.push(Part::Bound(0))?;
            let motive = a.replace(want, local, var, var, 0)?.1;
            args.push(a.push(Part::Lambda(ty, motive))?);
            let family = a.root(family)?;
            let Part::Leaf(id) = a.parts[family] else {
                bail!("invalid induction family")
            };
            let Expr::Const(name, ref us) = a.b.exprs[id.0] else {
                bail!("invalid induction family")
            };
            let mut levels = vec![LevelId(0)];
            levels.extend(us.iter().copied());
            let name = a.b.name(name, "rec");
            let rec =
                a.b.declarations
                    .get(&name)
                    .context("missing induction recursor")?;
            let Kind::Recursor { rules, .. } = &rec.kind else {
                bail!("expected a recursor")
            };
            let count = rules.len();
            let mut template = implicit::Implicits {
                level_params: rec.level_params.clone(),
                levels: levels.clone(),
                ..Default::default()
            };
            let mut ty = rec.ty;
            let prefix = args.len();
            let mut children = Vec::new();
            for j in 0..prefix + count {
                let Expr::Forall(binder) = &a.b.exprs[ty.0] else {
                    bail!("missing recursor binder")
                };
                let domain = binder.domain;
                ty = binder.body;
                if j >= prefix {
                    let premise = a.read_template(domain, &args, 0, 0, &mut template)?;
                    let hole = a.push(Part::Hole(None))?;
                    children.push((hole, premise));
                    args.push(hole);
                }
            }
            args.push(local);
            let rec = a.leaf(Expr::Const(name, levels.into_boxed_slice()))?;
            let proof = a.applications(rec, &args)?;
            a.assign(goal, proof)?;
            a.goals.extend(children.into_iter().rev());
            Ok(subject)
        })
    }

    /// Keep a diagnostic for the failing premise before rolling back its
    /// assignments. The caller still observes the original state afterwards.
    pub fn describe_target(&mut self) -> Result<Option<String>> {
        self.with_attempt(|a, _| Ok(a.goals.last().map(|&(_, ty)| a.describe(ty))))
    }

    pub fn describe_term(&mut self, id: Id) -> Result<String> {
        self.check(id)?;
        self.with_attempt(|a, _| Ok(a.describe(id)))
    }

    /// Also show pending siblings inside this search, but never include
    /// goals outside its outer focus. Bound diagnostic work on wide trees.
    pub fn search_goals(&mut self, depth: usize, report: &mut crate::SearchReport) -> Result<()> {
        let pending: Vec<_> = self
            .goals
            .iter()
            .rev()
            .chain(
                self.focused
                    .iter()
                    .rev()
                    .take(depth)
                    .flat_map(|f| f.pending.iter().rev()),
            )
            .filter(|&&(g, _)| matches!(self.parts[g], Part::Hole(None)))
            .map(|&(_, ty)| ty)
            .take(9)
            .collect();
        self.with_attempt(|a, _| {
            report.truncated = pending.len() > 8;
            report.remaining_goals = pending.iter().take(8).map(|&ty| a.describe(ty)).collect();
            Ok(())
        })
    }

    pub fn unsolved_goals(&self) -> impl Iterator<Item = Id> + '_ {
        self.goals()
            .filter(|&g| matches!(self.parts[g], Part::Hole(None)))
    }

    // apply keeps explicit arguments for scripts that supply them by hand.
    // A main-goal query only skips the assigned prefix. A request for all
    // unsolved goals also removes assigned entries between pending ones.
    pub fn prune_solved_goals(&mut self, all: bool) {
        if all {
            self.goals
                .retain(|&(g, _)| matches!(self.parts[g], Part::Hole(None)));
        } else {
            while let Some(&(g, _)) = self.goals.last()
                && matches!(self.parts[g], Part::Hole(Some(_)))
            {
                self.goals.pop();
            }
        }
    }

    pub(super) fn assigned_goal(&self, assigned: &HashSet<Id>) -> bool {
        self.goals
            .iter()
            .chain(
                self.focused
                    .iter()
                    .flat_map(|f| f.pending.iter().chain(&f.output)),
            )
            .any(|(slot, _)| assigned.contains(slot))
    }

    /// The caller checkpoints before entering, and restores on any failure.
    pub fn begin_focus(&mut self) -> bool {
        self.focused.push(Focus {
            pending: std::mem::take(&mut self.goals),
            output: vec![],
            first_part: self.parts.len(),
            outer: self.slots.len(),
            hypotheses: self.hypotheses.len(),
        });
        self.next_focus()
    }

    pub fn next_focus(&mut self) -> bool {
        let scope = self.focused.last_mut().expect("active proof focus");
        // A search callback can introduce new locals for each child.
        self.locals.truncate(scope.outer);
        self.telescope.truncate(scope.outer);
        self.slots.truncate(scope.outer);
        self.hypotheses.truncate(scope.hypotheses);
        scope.output.extend(self.goals.drain(..).rev());
        while let Some((g, ty)) = scope.pending.pop() {
            if matches!(self.parts[g], Part::Hole(None)) {
                self.goals.push((g, ty));
                return true;
            }
        }
        false
    }

    pub fn end_focus(&mut self) {
        let mut scope = self.focused.pop().expect("active proof focus");
        self.locals.truncate(scope.outer);
        self.telescope.truncate(scope.outer);
        self.slots.truncate(scope.outer);
        self.hypotheses.truncate(scope.hypotheses);
        scope.pending.extend(self.goals.drain(..));
        scope.pending.extend(scope.output.into_iter().rev());
        scope
            .pending
            .retain(|&(g, _)| matches!(self.parts[g], Part::Hole(None)));
        self.goals = scope.pending;
    }

    /// Introduce the leading binders of a focused goal. The host requires
    /// the callback to finish the body before releasing any siblings.
    pub fn introduce_all(&mut self) -> Result<()> {
        ensure!(
            self.goals.len() == 1 && !self.focused.is_empty(),
            "expected a focused goal"
        );
        if self.has_mvars(self.goals[0].1)? {
            return Ok(());
        }
        let mut slots = std::mem::take(&mut self.slots);
        let outer = slots.len();
        self.with_attempt(|a, _| {
            loop {
                let (slot, want) = a.goals[0];
                let id = a.root(want)?;
                match a.parts[id] {
                    Part::Arrow(..) => (),
                    Part::Quantified(q, ..) if !q.is_exists() => (),
                    _ => break,
                }
                let (domain, result, universal, ty) = a.introduction(id)?;
                let body = a.push(Part::Hole(None))?;
                let outer = slots.len();
                let lambda = a.push(Part::Intro {
                    outer,
                    domain,
                    body,
                })?;
                a.assign(slot, lambda)?;
                a.bind(&format!("#intro{outer}"), ty, &mut slots)?;
                let result = if universal {
                    a.instantiate(result, slots[outer], 0, 0)?
                } else {
                    result
                };
                a.goals[0] = (body, result);
            }
            Ok(())
        })?;
        self.slots = slots;
        self.extend_hypotheses(outer)
    }

    /// Drop the internal checkpoint and all callback-local saved states.
    pub fn discard_snapshots_from(&mut self, mark: usize) {
        self.saved.truncate(mark);
    }

    // Inside lift_meta_tactic the parent stays first, followed by new goals
    // in creation order. This list is private until replace_goals succeeds.
    pub fn new_goal(&mut self, ty: Id) -> Result<Result<Id, String>> {
        self.check(ty)?;
        let start = self
            .focused
            .last()
            .context("missing goal scope")?
            .first_part;
        self.trial(|a, slots| {
            let sort = a.infer(ty, slots, &mut vec![], 0)?;
            if a.sort_of(sort)? != LevelId(0) {
                bail!(Mismatch("expected a proposition for a new goal".into()));
            }
            // This first-order API shares existing inference arguments. It
            // does not allow the type of one new premise to depend on another
            // pending proof, including the parent itself.
            let parent = a.goals[0].0;
            a.visit_proof(ty, |id, part| {
                if matches!(part, Part::Hole(None)) && (id == parent || id >= start) {
                    bail!(Mismatch("goal type depends on an unassigned proof".into()));
                }
                Ok(())
            })?;
            let slot = a.push(Part::Hole(None))?;
            a.goals.push((slot, ty));
            Ok(slot)
        })
    }

    pub fn checked_assign(&mut self, goal: Id, term: Id) -> Result<Result<(), String>> {
        self.check(term)?;
        let want = self
            .goal_target(goal)
            .context("goal outside the current split")?;
        if !matches!(self.parts[goal], Part::Hole(None)) {
            return Ok(Err("proof goal already assigned".into()));
        }
        self.transaction(|ctx| {
            let ty = ctx.with_attempt(|a, slots| a.infer(term, slots, &mut vec![], 0))?;
            if !ctx.is_def_eq_readonly(want, ty)? {
                bail!(Mismatch("proof assignment type mismatch".into()));
            }
            ctx.with_attempt(|a, _| a.assign(goal, term))
        })
    }

    /// A callback may choose the order, never the set of obligations. Check
    /// references in the proof itself, even when several premises have the
    /// same proposition or a child was solved by an intermediate assignment.
    pub fn replace_goals(&mut self, order: &[Id]) -> Result<Result<(), String>> {
        let start = self
            .focused
            .last()
            .context("missing goal scope")?
            .first_part;
        let (parent, _) = self.goals[0];
        if !matches!(self.parts[parent], Part::Hole(Some(_))) {
            return Ok(Err("meta tactic did not assign the parent goal".into()));
        }
        self.trial(|a, _| {
            let mut required = HashMap::new();
            for &(g, ty) in &a.goals[1..] {
                if matches!(a.parts[g], Part::Hole(None)) {
                    required.insert(g, ty);
                }
            }
            let mut reached = HashSet::new();
            a.visit_proof(parent, |id, part| {
                if matches!(part, Part::Hole(None)) && id >= start {
                    if !required.contains_key(&id) {
                        bail!(Mismatch("unreported hole in parent proof".into()));
                    }
                    reached.insert(id);
                }
                Ok(())
            })?;
            if reached.len() != required.len() {
                bail!(Mismatch(
                    "new goal is not referenced by the parent proof".into()
                ));
            }
            let mut pending = Vec::with_capacity(required.len());
            for &id in order {
                a.tick()?;
                let Some(ty) = required.remove(&id) else {
                    bail!(Mismatch("duplicate, solved or unrelated subgoal".into()));
                };
                pending.push((id, ty));
            }
            if !required.is_empty() {
                bail!(Mismatch("missing subgoal in meta tactic result".into()));
            }
            pending.reverse();
            a.goals = pending;
            Ok(())
        })
    }
}
