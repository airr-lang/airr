//! Subtype parameters must agree all the way down to the defining predicate.
use super::*;

impl Attempt<'_> {
    pub(super) fn subtype_parts(&mut self, ty: Id) -> Result<(Id, Id)> {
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
        let level = self.carrier_level(a)?;
        let name = self.global(path)?;
        let f = self.b.node(Expr::Const(name, Box::new([level])));
        let f = self.push(Part::Leaf(f))?;
        self.applications(f, &[a, predicate])
    }

    // Subtype<S> stores the predicate Set.Mem S. The argument p = S
    // uses the same representation as the type in the statement.
    pub(super) fn fill_subtype_predicate(
        &mut self,
        slot: Id,
        carrier: Id,
        mut terms: &[ProofPath],
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        let prop = self.leaf(Expr::Sort(LevelId(0)))?;
        let expected = self.push(Part::Arrow(carrier, prop))?;
        ensure!(
            ProofPath::term_len(terms)? == terms.len(),
            "invalid argument p"
        );
        if terms
            .first()
            .is_some_and(|p| p.closure_parameter().is_some())
        {
            return self.fill(slot, expected, &mut terms, 0, false, depth, locals);
        }
        let value = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(value, ty, &mut terms, 0, false, depth, locals)?;
        if let Some((set, a)) = self.application(ty)?
            && self.named_leaf(set, "Set")?
        {
            self.unify(carrier, a)?;
            let predicate = if let Some(body) = self.set_predicate(value)? {
                self.push(Part::Lambda(carrier, body))?
            } else {
                let level = self.carrier_level(carrier)?;
                let Level::Succ(u) = self.b.levels[level.0] else {
                    bail!(Mismatch("set elements must live in Type".into()));
                };
                let mem = self.leaf(Expr::Const(self.global("Set.Mem")?, Box::new([u])))?;
                self.applications(mem, &[carrier, value])?
            };
            return self.assign(slot, predicate);
        }
        self.unify(expected, ty)?;
        self.assign(slot, value)
    }

    // When the constructor occurs under a projection, its result type can
    // still be unknown. Recover the predicate from the membership proof.
    pub(super) fn infer_subtype(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
        carrier: Id,
        named: Option<&[ProofPath]>,
    ) -> Result<()> {
        let ApplicationSite {
            slot,
            want,
            depth,
            locals,
            arity,
            ..
        } = site;
        ensure!(
            arity == 2,
            "cannot infer implicit parameter p of Subtype::mk"
        );
        let x = self.push(Part::Hole(None))?;
        let h = self.push(Part::Hole(None))?;
        self.fill(x, carrier, terms, 0, false, depth + 1, locals)?;
        let predicate = if let Some(value) = named {
            let p = self.push(Part::Hole(None))?;
            self.fill_subtype_predicate(p, carrier, value, depth + 1, locals)?;
            let ty = self.data_app(p, x, depth)?;
            self.fill(h, ty, terms, 0, false, depth + 1, locals)?;
            p
        } else {
            let ty = self.push(Part::Hole(None))?;
            self.fill(h, ty, terms, 0, false, depth + 1, locals)?;
            self.membership_predicate(ty, carrier, x, depth)?
        };
        let subtype = self.subtype_op("Subtype", carrier, predicate)?;
        self.unify(want, subtype)?;
        let mk = self.subtype_op("Subtype.mk", carrier, predicate)?;
        let value = self.applications(mk, &[x, h])?;
        self.assign(slot, value)
    }

    fn membership_predicate(&mut self, ty: Id, carrier: Id, x: Id, depth: usize) -> Result<Id> {
        let (predicate, elem) = if let Some((lt, i, n)) = state::nat_lt(ty, |id| self.view(id)) {
            // In i < n the element is the first argument.
            let k = self.push(Part::Bound(0))?;
            let n = self.under_binder(n, depth + 1)?;
            let body = self.applications(lt, &[k, n])?;
            (self.push(Part::Lambda(carrier, body))?, i)
        } else {
            self.application(ty)?
                .context("expected membership evidence")?
        };
        self.unify(x, elem)?;
        Ok(predicate)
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
                if text == ".val"
                    && let Some((op, n)) = self.application(ty)?
                    && self.named_leaf(op, "Fin")?
                {
                    let nat = self.push(Part::Leaf(self.nat))?;
                    self.unify(want, nat)?;
                    let val = self.leaf(Expr::Const(self.global("Fin.val")?, Box::new([])))?;
                    let val = self.push(Part::App(val, n))?;
                    let value = self.data_app(val, x, depth)?;
                    return self.assign(slot, value);
                }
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
                let level = self.carrier_level(a)?;
                let eq = self.leaf(Expr::Const(self.global("Eq")?, Box::new([level])))?;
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
