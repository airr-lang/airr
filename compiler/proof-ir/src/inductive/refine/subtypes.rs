//! Subtype parameters must agree all the way down to the defining predicate.
use super::*;

impl Attempt<'_> {
    fn subtype_parts(&mut self, ty: Id) -> Result<(Id, Id)> {
        if let Some((f, predicate)) = self.application(ty)?
            && let Some((op, carrier)) = self.application(f)?
            && self.named_leaf(op, "Subtype")?
        {
            return Ok((carrier, predicate));
        }
        bail!(Mismatch(format!(
            "expected a subtype, got {}",
            self.describe(ty)
        )))
    }

    fn subtype_op(&mut self, path: &str, a: Id, predicate: Id) -> Result<Id> {
        let f = self.b.exists_const(path)?;
        let f = self.push(Part::Leaf(f))?;
        self.applications(f, &[a, predicate])
    }

    pub(super) fn fill_subtype(
        &mut self,
        text: &str,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        arity: usize,
        apply: bool,
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        let value = match text {
            ".val" | ".property" => {
                ensure!(arity == 1, "expected one subtype value");
                let x = self.push(Part::Hole(None))?;
                let ty = self.push(Part::Hole(None))?;
                self.fill(x, ty, terms, 0, false, depth + 1, locals)?;
                let (a, predicate) = self.subtype_parts(ty)?;
                let val = self.subtype_op("Subtype.val", a, predicate)?;
                let value = self.data_app(val, x, depth)?;
                if text == ".val" {
                    self.unify(want, a)?;
                    value
                } else {
                    let actual = self.data_app(predicate, value, depth)?;
                    self.unify(want, actual)?;
                    let property = self.subtype_op("Subtype.property", a, predicate)?;
                    self.data_app(property, x, depth)?
                }
            }
            "Subtype::mk" => {
                ensure!(
                    arity == 2,
                    "Subtype::mk expects a value and a membership proof"
                );
                let x = self.push(Part::Hole(None))?;
                let h = self.push(Part::Hole(None))?;
                let target = self.root(want)?;
                let (a, predicate) = if matches!(self.parts[target], Part::Hole(None)) {
                    // A projection may leave the expected subtype open. Recover
                    // the predicate from the evidence and check its argument.
                    let a = self.push(Part::Hole(None))?;
                    self.fill(x, a, terms, 0, false, depth + 1, locals)?;
                    let ty = self.push(Part::Hole(None))?;
                    self.fill(h, ty, terms, 0, false, depth + 1, locals)?;
                    let (predicate, elem) =
                        if let Some((lt, i, n)) = state::nat_lt(ty, |id| self.view(id)) {
                            // In i < n the element is the first argument. Rebuild
                            // the predicate fun k => k < n under its own binder.
                            let k = self.push(Part::Bound(0))?;
                            let n = self.under_binder(n, depth + 1)?;
                            let body = self.applications(lt, &[k, n])?;
                            (self.push(Part::Lambda(a, body))?, i)
                        } else {
                            self.application(ty)?
                                .context("expected membership evidence")?
                        };
                    self.unify(x, elem)?;
                    let subtype = self.subtype_op("Subtype", a, predicate)?;
                    self.unify(want, subtype)?;
                    (a, predicate)
                } else {
                    let (a, predicate) = self.subtype_parts(want)?;
                    self.fill(x, a, terms, 0, false, depth + 1, locals)?;
                    let ty = self.data_app(predicate, x, depth)?;
                    self.fill(h, ty, terms, 0, false, depth + 1, locals)?;
                    (a, predicate)
                };
                let mk = self.subtype_op("Subtype.mk", a, predicate)?;
                self.applications(mk, &[x, h])?
            }
            "Subtype::ext" => {
                ensure!(
                    arity == 1 || (arity == 0 && apply),
                    "Subtype::ext expects equality of the values"
                );
                let (ty, left, right) = self
                    .equality_parts(want)?
                    .context("expected a subtype equality")?;
                let (a, predicate) = self.subtype_parts(ty)?;
                let val = self.subtype_op("Subtype.val", a, predicate)?;
                let x = self.data_app(val, left, depth)?;
                let y = self.data_app(val, right, depth)?;
                let eq = self.b.exists_const("Eq")?;
                let eq = self.push(Part::Leaf(eq))?;
                let premise = self.applications(eq, &[a, x, y])?;
                let h = self.push(Part::Hole(None))?;
                if arity == 0 {
                    self.goals.push((h, premise));
                } else {
                    self.fill(h, premise, terms, 0, false, depth + 1, locals)?;
                }
                let ext = self.subtype_op("Subtype.ext", a, predicate)?;
                self.applications(ext, &[left, right, h])?
            }
            _ => unreachable!(),
        };
        self.assign(slot, value)
    }
}
