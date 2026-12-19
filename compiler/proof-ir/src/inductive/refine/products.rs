//! Reduce projections after opening a quantifier. Keep the original statement
//! in the kernel, which independently checks each definitional equality.
use super::*;

impl Attempt<'_> {
    fn projection_of(&mut self, term: Id, name: &str) -> Result<Option<Id>> {
        if let Some((f, pair)) = self.application(term)?
            && let Some((f, _)) = self.application(f)?
            && let Some((op, _)) = self.application(f)?
            && self.named_leaf(op, name)?
        {
            return Ok(Some(pair));
        }
        Ok(None)
    }

    fn fin_projection_of(&mut self, term: Id, name: &str, limit: Id) -> Result<Option<Id>> {
        if let Some((f, index)) = self.application(term)?
            && let Some((op, n)) = self.application(f)?
            && self.named_leaf(op, name)?
            && self.identical(limit, n)?
        {
            return Ok(Some(index));
        }
        Ok(None)
    }

    pub(super) fn data_app(&mut self, f: Id, x: Id, depth: usize) -> Result<Id> {
        let op = self.root(f)?;
        if let Part::Lambda(_, body) = self.parts[op] {
            return self.instantiate(body, x, 0, depth + 1);
        }
        if self.named_leaf(f, "Not")? {
            let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
            return self.push(Part::Arrow(x, bottom));
        }
        if let Some((g, a)) = self.application(f)? {
            if let Some((ne, carrier)) = self.application(g)?
                && self.named_leaf(ne, "Ne")?
            {
                let eq = self.b.exists_const("Eq")?;
                let op = self.push(Part::Leaf(eq))?;
                let same = self.applications(op, &[carrier, a, x])?;
                let bottom = self.leaf(Expr::Const(self.global("False")?, Box::new([])))?;
                return self.push(Part::Arrow(same, bottom));
            }
            // instantiate lifts the argument across any nested binders.
            if let Some((mem, _)) = self.application(g)?
                && self.named_leaf(mem, "Set.Mem")?
                && let Some(body) = self.set_predicate(a)?
            {
                return self.instantiate(body, x, 0, depth + 1);
            }
            let operand = self.root(x)?;
            if (self.named_leaf(g, "Fin.val")? || self.named_leaf(g, "Fin.is_lt")?)
                && let Some((mk, proof)) = self.application(x)?
                && let Some((mk, value)) = self.application(mk)?
                && let Some((mk, n)) = self.application(mk)?
                && self.named_leaf(mk, "Fin.mk")?
                && self.identical(a, n)?
            {
                return Ok(if self.named_leaf(g, "Fin.val")? {
                    value
                } else {
                    proof
                });
            }
            // Set.ofPred (fun p => Set.Mem R p) reduces to R. Only a
            // telescope local can move out unchanged across this lambda.
            if self.named_leaf(g, "Set.ofPred")?
                && let Part::Lambda(_, body) = self.parts[operand]
                && let Some((mem, var)) = self.application(body)?
                && matches!(self.parts[var], Part::Bound(0))
                && let Some((applied, set)) = self.application(mem)?
                && let Some((op, _)) = self.application(applied)?
                && self.named_leaf(op, "Set.Mem")?
                && matches!(self.parts[set], Part::Local(_))
            {
                return Ok(set);
            }
            if let Some((op, _)) = self.application(g)?
                && let Some((mk, b)) = self.application(x)?
                && let Some((mk, a)) = self.application(mk)?
                && let Some((mk, _)) = self.application(mk)?
                && let Some((mk, _)) = self.application(mk)?
            {
                if self.named_leaf(mk, "Subtype.mk")? {
                    if self.named_leaf(op, "Subtype.val")? {
                        return Ok(a);
                    }
                    if self.named_leaf(op, "Subtype.property")? {
                        return Ok(b);
                    }
                } else if self.named_leaf(mk, "Prod.mk")? {
                    if self.named_leaf(op, "Prod.fst")? {
                        return Ok(a);
                    }
                    if self.named_leaf(op, "Prod.snd")? {
                        return Ok(b);
                    }
                }
            }
            if let Some((mk, n)) = self.application(g)?
                && self.named_leaf(mk, "Fin.mk")?
                && let Some(i) = self.fin_projection_of(a, "Fin.val", n)?
                && let Some(j) = self.fin_projection_of(x, "Fin.is_lt", n)?
                && self.identical(i, j)?
            {
                return Ok(i);
            }
            // Pair eta requires both fields of the very same pair.
            if let Some((h, _)) = self.application(g)?
                && let Some((mk, _)) = self.application(h)?
                && self.named_leaf(mk, "Prod.mk")?
                && let Some(p) = self.projection_of(a, "Prod.fst")?
                && let Some(q) = self.projection_of(x, "Prod.snd")?
                && self.identical(p, q)?
            {
                return Ok(p);
            }
        }
        self.push(Part::App(f, x))
    }
}
