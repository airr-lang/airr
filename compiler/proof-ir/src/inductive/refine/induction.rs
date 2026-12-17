//! Both forms eliminate a Nat with Nat.rec. Only induction makes the
//! recursive result available to the successor proof.
use super::*;

impl Attempt<'_> {
    fn lambda(&mut self, domain: Id, body: Id) -> Result<Id> {
        self.push(Part::Lambda(domain, body))
    }

    pub(super) fn nat_split(
        &mut self,
        split: &NatSplit,
        want: Id,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
    ) -> Result<Id> {
        let &i = self
            .locals
            .get(&split.subject)
            .context("unknown split variable")?;
        ensure!(
            self.same_leaf(self.telescope[i].1, self.nat),
            "expected a Nat variable, got {}",
            split.subject
        );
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
            &split.zero.1,
            Some(&split.zero.0),
            Some(split.zero_end),
            slots,
            script,
        )?;
        self.bind(&split.predecessor, self.nat, slots)?;
        if let Some(ih) = &split.hypothesis {
            let ty = self.emit(at_k, 0)?;
            self.bind(ih, ty, slots)?;
        }
        let value = self.block(
            at_next,
            &split.succ.1,
            Some(&split.succ.0),
            Some(split.succ_end),
            slots,
            script,
        )?;
        self.truncate_scope(outer, slots);
        let step = if split.hypothesis.is_some() {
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
}
