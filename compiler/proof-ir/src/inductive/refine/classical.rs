//! Elaborate explicit calls to the pinned extensionality and classical rules.
//! The kernel checks the resulting applications and their axiom dependencies.
use super::*;

impl Attempt<'_> {
    pub(super) fn named_leaf(&mut self, id: Id, path: &str) -> Result<bool> {
        let id = self.root(id)?;
        Ok(matches!(self.parts[id], Part::Leaf(e) if matches!(
            self.b.exprs[e.0], Expr::Const(n, _) if self.global(path).ok() == Some(n))))
    }

    fn set_element(&mut self, ty: Id) -> Result<Id> {
        if let Some((set, elem)) = self.application(ty)?
            && self.named_leaf(set, "Set")?
        {
            return Ok(elem);
        }
        bail!(Mismatch(format!(
            "expected a set type, got {}",
            self.describe(ty)
        )))
    }

    pub(super) fn fill_empty(&mut self, slot: Id, want: Id) -> Result<()> {
        let domain = self.set_element(want)?;
        let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
        let pred = self.push(Part::Lambda(domain, bottom))?;
        let ctor = self.leaf(Expr::Const(
            self.global("Set.ofPred")?,
            Box::new([LevelId(0)]),
        ))?;
        let set = self.applications(ctor, &[domain, pred])?;
        self.assign(slot, set)
    }

    pub(super) fn set_predicate(&mut self, set: Id) -> Result<Option<Id>> {
        if let Some((f, pred)) = self.application(set)?
            && let Some((ctor, _)) = self.application(f)?
            && self.named_leaf(ctor, "Set.ofPred")?
        {
            let pred = self.root(pred)?;
            if let Part::Lambda(_, body) = self.parts[pred] {
                return Ok(Some(body));
            }
        }
        Ok(None)
    }

    // Instantiation with the empty set may expose a redex even inside
    // another binder. The constant predicate has no variables to shift.
    pub(super) fn empty_membership(&mut self, f: Id) -> Result<Option<Id>> {
        if let Some((applied, set)) = self.application(f)?
            && let Some((op, _)) = self.application(applied)?
            && self.named_leaf(op, "Set.Mem")?
            && let Some(body) = self.set_predicate(set)?
            && self.named_leaf(body, "False")?
        {
            return Ok(Some(body));
        }
        Ok(None)
    }

    fn membership_body(&mut self, domain: Id, set: Id) -> Result<Id> {
        // Reuse the predicate's binder as the new forall binder. All other
        // free variables already refer to absolute telescope slots.
        if let Some(body) = self.set_predicate(set)? {
            return Ok(body);
        }
        let mem = self.leaf(Expr::Const(self.global("Set.Mem")?, Box::new([LevelId(0)])))?;
        let x = self.push(Part::Bound(0))?;
        self.applications(mem, &[domain, set, x])
    }

    pub(super) fn fill_classical(
        &mut self,
        rule: &str,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        arity: usize,
        apply: bool,
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        if matches!(rule, "Classical::choose" | "Classical::choose_spec") {
            ensure!(arity == 1, "{rule} expects one existence proof");
            let proof = self.push(Part::Hole(None))?;
            let ty = self.push(Part::Hole(None))?;
            self.fill(proof, ty, terms, 0, false, depth + 1, locals)?;
            let ty = self.root(ty)?;
            let Part::Quantified(
                kind @ (Quantifier::Exists | Quantifier::ExistsAt(_)),
                _,
                domain,
                body,
            ) = self.parts[ty]
            else {
                bail!(Mismatch(format!(
                    "{rule} requires an existential proposition"
                )))
            };
            let predicate = self.push(Part::Lambda(domain, body))?;
            let args = [domain, predicate, proof];
            let choose = self.b.witness_const("Classical.choose", kind)?;
            let op = self.push(Part::Leaf(choose))?;
            let witness = self.applications(op, &args)?;
            if rule == "Classical::choose" {
                self.unify(want, domain)?;
                return self.assign(slot, witness);
            }
            let actual = self.instantiate(body, witness, 0, 0)?;
            self.unify(want, actual)?;
            let spec = self.b.witness_const("Classical.choose_spec", kind)?;
            let op = self.push(Part::Leaf(spec))?;
            let result = self.applications(op, &args)?;
            return self.assign(slot, result);
        }
        if rule == "Classical::em" {
            ensure!(
                arity == 0,
                "Classical::em infers the proposition from its goal"
            );
            let Some((left, neg)) = self.application(want)? else {
                bail!(Mismatch(
                    "Classical::em expects a goal of the form P || !P".into()
                ))
            };
            let Some((or, p)) = self.application(left)? else {
                bail!(Mismatch(
                    "Classical::em expects a goal of the form P || !P".into()
                ))
            };
            ensure!(
                self.named_leaf(or, "Or")?,
                "Classical::em expects a disjunction"
            );
            let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
            let expected = self.push(Part::Arrow(p, bottom))?;
            self.unify(expected, neg)?;
            let op = self.leaf(Expr::Const(self.global("Classical.em")?, Box::new([])))?;
            let proof = self.push(Part::App(op, p))?;
            return self.assign(slot, proof);
        }
        ensure!(
            arity == 1 || (arity == 0 && apply),
            "expected one premise of {rule}"
        );
        let hole = self.push(Part::Hole(None))?;
        let (goal, proof) = if rule == "funext" {
            self.function_extensionality(want, hole)?
        } else if rule == "Set::ext" {
            let Some((carrier, a, b)) = self.equality_parts(want)? else {
                bail!(Mismatch("Set::ext requires a set equality".into()))
            };
            let domain = self.set_element(carrier)?;
            let lhs = self.membership_body(domain, a)?;
            let rhs = self.membership_body(domain, b)?;
            let iff = self.leaf(Expr::Const(self.global("Iff")?, Box::new([])))?;
            let body = self.applications(iff, &[lhs, rhs])?;
            let name = self.b.name(NameId(0), "x");
            let goal = self.push(Part::Quantified(Quantifier::Forall, name, domain, body))?;
            let op = self.leaf(Expr::Const(self.global("Set.ext")?, Box::new([LevelId(0)])))?;
            (goal, self.applications(op, &[domain, a, b, hole])?)
        } else {
            ensure!(
                rule == "Classical::byContradiction",
                "unknown proof rule {rule}"
            );
            let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
            let neg = self.push(Part::Arrow(want, bottom))?;
            let goal = self.push(Part::Arrow(neg, bottom))?;
            let op = self.leaf(Expr::Const(
                self.global("Classical.byContradiction")?,
                Box::new([]),
            ))?;
            (goal, self.applications(op, &[want, hole])?)
        };
        if arity == 1 {
            self.fill(hole, goal, terms, 0, false, depth + 1, locals)?;
        } else {
            self.goals.push((hole, goal));
        }
        self.assign(slot, proof)
    }
}
