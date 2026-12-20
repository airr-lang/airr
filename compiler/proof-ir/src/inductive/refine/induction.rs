//! Split an inductive subject. Only induction exposes recursive results.
use super::*;

impl Attempt<'_> {
    fn lambda(&mut self, domain: Id, body: Id) -> Result<Id> {
        self.push(Part::Lambda(domain, body))
    }

    pub(super) fn split(
        &mut self,
        split: &ProofSplit,
        want: Id,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
    ) -> Result<Id> {
        let &i = self
            .locals
            .get(&split.subject)
            .context("unknown split variable")?;
        if self.b.is_int(self.telescope[i].1) {
            return self.int_split(split, i, want, slots, script);
        }
        if !self.same_leaf(self.telescope[i].1, self.nat) {
            if !matches!(self.b.exprs[self.telescope[i].1.0], Expr::App(..))
                && split
                    .branches
                    .first()
                    .is_some_and(|b| b.label.text == "zero")
            {
                bail!("expected a Nat variable, got {}", split.subject);
            }
            return self.container_split(split, i, want, slots, script);
        }
        let (zero_branch, succ_branch) = split.nat_branches()?;
        // An implicit argument shared with a sibling goal cannot be solved
        // with a predecessor or a hypothesis local to one constructor.
        let checkpoint = self.b.exprs.len();
        self.emit(want, 0)?;
        self.b.exprs.truncate(checkpoint);
        let outer = slots.len();
        let n = slots[i];
        let nat = self.push(Part::Leaf(self.nat))?;
        let zero = self.leaf(Expr::Nat("0".into()))?;
        let succ = self.leaf(Expr::Const(self.global("Nat.succ")?, Box::new([])))?;
        let k = self.push(Part::Local(outer))?;
        // Abstract the selected variable only, leaving the other parameters
        // fixed. The motive and both minor premises share this abstraction.
        let (base, at_k) = self.replace(want, n, zero, k, 0)?;
        let next = self.push(Part::App(succ, k))?;
        let (at_next, _) = self.replace(want, n, next, k, 0)?;
        let initial = self.block(
            base,
            &zero_branch.steps,
            Some(&zero_branch.label),
            Some(zero_branch.end),
            slots,
            script,
        )?;
        let k_name = succ_branch.params.first().context("missing predecessor")?;
        self.bind(k_name, self.nat, slots)?;
        if let Some(ih) = succ_branch.params.get(1) {
            let ty = self.emit(at_k, 0)?;
            self.bind(ih, ty, slots)?;
        }
        let value = self.block(
            at_next,
            &succ_branch.steps,
            Some(&succ_branch.label),
            Some(succ_branch.end),
            slots,
            script,
        )?;
        self.truncate_scope(outer, slots);
        let step = if split.induction {
            self.lambda(at_k, value)?
        } else {
            // Insert the ignored argument *after* elaborating the branch.
            // A strategy in cases must never see an induction hypothesis.
            let proof = self.push(Part::Local(outer + 1))?;
            let ignore = self.lambda(at_k, proof)?;
            let constant = self.lambda(at_next, ignore)?;
            self.push(Part::App(constant, value))?
        };
        let step = self.lambda(nat, step)?;
        let motive = self.lambda(nat, at_k)?;
        let rec = self.leaf(Expr::Const(self.global("Nat.rec")?, Box::new([LevelId(0)])))?;
        self.applications(rec, &[motive, initial, step, n])
    }
    fn int_split(
        &mut self,
        split: &ProofSplit,
        i: usize,
        want: Id,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
    ) -> Result<Id> {
        ensure!(
            !split.induction && split.branches.len() == 2,
            "expected cases with ofNat and negSucc branches"
        );
        let checkpoint = self.b.exprs.len();
        self.emit(want, 0)?;
        self.b.exprs.truncate(checkpoint);
        let outer = slots.len();
        let value = slots[i];
        let var = self.push(Part::Local(outer))?;
        let int = self.push(Part::Leaf(self.telescope[i].1))?;
        let nat = self.push(Part::Leaf(self.nat))?;
        let (_, body) = self.replace(want, value, value, var, 0)?;
        let motive = self.lambda(int, body)?;
        let rec = self.leaf(Expr::Const(self.global("Int.rec")?, Box::new([LevelId(0)])))?;
        let mut args = vec![motive];
        for (branch, ctor) in split.branches.iter().zip(["ofNat", "negSucc"]) {
            ensure!(
                branch.label.text == ctor && branch.params.len() == 1,
                "expected {ctor} branch with one Nat argument"
            );
            let op = self.leaf(Expr::Const(
                self.global(&format!("Int.{ctor}"))?,
                Box::new([]),
            ))?;
            let term = self.push(Part::App(op, var))?;
            let (goal, _) = self.replace(want, value, term, var, 0)?;
            self.bind(&branch.params[0], self.nat, slots)?;
            let proof = self.block(
                goal,
                &branch.steps,
                Some(&branch.label),
                Some(branch.end),
                slots,
                script,
            )?;
            self.truncate_scope(outer, slots);
            args.push(self.lambda(nat, proof)?);
        }
        args.push(value);
        self.applications(rec, &args)
    }
}
