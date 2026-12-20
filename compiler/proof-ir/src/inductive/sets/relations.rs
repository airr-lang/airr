//! Ordered pairs, relations as sets of pairs and extensions of predicates.
//! All indices outside the generated expressions refer to absolute slots.
use super::*;

impl Sets<'_> {
    // Recover the same bound from a projected subtype or from evidence i < n.
    fn strict_bound(&mut self, ty: ExprId, slot: usize) -> Result<Option<(ExprId, Subset)>> {
        let view = |id| state::raw(&self.b.names, &self.b.levels, &self.b.exprs, id, |_| None);
        if let Some((_, i, n)) = state::nat_lt(ty, view) {
            return Ok(Some((i, Subset::Initial(self.fin_limit(n, slot)?))));
        }
        Ok(None)
    }

    pub(super) fn membership_set(&mut self, ty: ExprId, slot: usize) -> Result<Subset> {
        if let Some((_, subset)) = self.strict_bound(ty, slot)? {
            return Ok(subset);
        }
        let Expr::App(pred, _) = self.b.exprs[ty.0] else {
            anyhow::bail!("expected a membership proof")
        };
        self.subtype_slot(pred, slot)
    }

    fn subtype_slot(&mut self, predicate: ExprId, slot: usize) -> Result<Subset> {
        if let Expr::Lam(ref binder) = self.b.exprs[predicate.0]
            && let Some((i, subset)) = self.strict_bound(binder.body, slot + 1)?
            && matches!(self.b.exprs[i.0], Expr::BVar(0))
        {
            return Ok(subset);
        }
        if let Expr::App(f, set) = self.b.exprs[predicate.0]
            && let Expr::App(mem, _) = self.b.exprs[f.0]
            && let Expr::BVar(i) = self.b.exprs[set.0]
            && let Expr::Const(name, _) = self.b.exprs[mem.0]
            && name == self.b.path("Set.Mem")?
        {
            return slot
                .checked_sub(usize::try_from(i)? + 1)
                .map(Subset::Named)
                .context("unbound set");
        }
        anyhow::bail!("expected membership in a named set or a strict bound i < n")
    }

    pub(super) fn data_type(&mut self, domain: ExprId, slot: usize, depth: usize) -> Result<Ty> {
        ensure!(depth <= 32, "data type nesting limit exceeded");
        let base = match self.b.exprs[domain.0] {
            Expr::Forall(ref f) if matches!(&self.b.names[f.name.0], Name::Str(NameId(0), text) if text.as_ref() == ProofPath::FUNCTION) =>
            {
                let (arg, ret) = (f.domain, f.body);
                let a = self.data_type(arg, slot, depth + 1)?;
                let b = self.data_type(ret, slot + 1, depth + 1)?;
                Base::Function(self.types.insert_full((a, b)).0)
            }
            Expr::BVar(i) => {
                let index = slot
                    .checked_sub(usize::try_from(i)? + 1)
                    .context("unbound type")?;
                let (_, ty) = self
                    .telescope
                    .get(index)
                    .context("expected a type parameter")?;
                ensure!(
                    matches!(self.b.exprs[ty.0], Expr::Sort(l)
                    if matches!(self.b.levels[l.0], Level::Succ(_) | Level::Param(_))),
                    "expected Type"
                );
                Base::Generic(index)
            }
            Expr::App(f, n)
                if let Expr::Const(name, _) = self.b.exprs[f.0]
                    && matches!(&self.b.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Fin") =>
            {
                Base::Fin(self.fin_limit(n, slot)?)
            }
            Expr::App(f, x) if self.b.is_set_const(f) => {
                return Ok(self.data_type(x, slot, depth + 1)?.set());
            }
            Expr::App(f, predicate)
                if let Expr::App(subtype, _) = self.b.exprs[f.0]
                    && let Expr::Const(name, _) = self.b.exprs[subtype.0]
                    && matches!(&self.b.names[name.0], Name::Str(NameId(0), s) if s.as_ref() == "Subtype") =>
            {
                Base::Subtype(self.subtype_slot(predicate, slot)?)
            }
            Expr::App(f, y)
                if let Expr::App(prod, x) = self.b.exprs[f.0]
                    && self.b.is_product_const(prod) =>
            {
                let a = self.data_type(x, slot, depth + 1)?;
                let b = self.data_type(y, slot, depth + 1)?;
                return Ok(self.product(a, b));
            }
            Expr::Const(n, _) if matches!(self.b.exprs[self.nat.0], Expr::Const(m, _) if n == m) => {
                Base::Data(self.nat)
            }
            Expr::Const(n, _)
                if matches!(&self.b.names[n.0], Name::Str(NameId(0), s)
                    if matches!(s.as_ref(), "Int" | "Bool" | "UInt64")) =>
            {
                Base::Data(domain)
            }
            _ => anyhow::bail!("expected a data type"),
        };
        Ok(Ty { base, sets: 0 })
    }

    pub(super) fn product(&mut self, a: Ty, b: Ty) -> Ty {
        let (i, _) = self.types.insert_full((a, b));
        Ty {
            base: Base::Product(i),
            sets: 0,
        }
    }

    pub(super) fn components(&self, ty: Ty) -> Result<(Ty, Ty)> {
        if let Base::Product(i) = ty.base
            && ty.sets == 0
        {
            return Ok(self.types[i]);
        }
        anyhow::bail!("expected an ordered pair")
    }

    pub(super) fn pair<'t>(&mut self, a: Term<'t>, b: Term<'t>) -> Result<Term<'t>> {
        ensure!(
            a.ty.base != Base::Infer && b.ty.base != Base::Infer,
            "cannot infer pair component type"
        );
        Ok(Term {
            ty: self.product(a.ty, b.ty),
            value: Value::Pair(Rc::new(a), Rc::new(b)),
        })
    }

    pub(super) fn coordinate<'t>(&self, pair: &Term<'t>, side: usize) -> Result<Term<'t>> {
        let (a, b) = self.components(pair.ty)?;
        if let Value::Pair(x, y) = &pair.value {
            return Ok(if side == 0 { x } else { y }.as_ref().clone());
        }
        Ok(Term {
            ty: if side == 0 { a } else { b },
            value: Value::Projection(side, Rc::new(pair.clone())),
        })
    }

    pub(super) fn predicate(&mut self, text: &str) -> Result<(usize, Ty, Ty)> {
        let (slot, domain) = self.local(text).context("unknown relation")?;
        if let Expr::Forall(first) = &self.b.exprs[domain.0]
            && let Expr::Forall(second) = &self.b.exprs[first.body.0]
            && matches!(self.b.exprs[second.body.0], Expr::Sort(LevelId(0)))
        {
            let (a, b) = (first.domain, second.domain);
            let a = self.data_type(a, slot, 0)?;
            let b = self.data_type(b, slot + 1, 0)?;
            return Ok((slot, a, b));
        }
        anyhow::bail!("extension expects a binary predicate")
    }

    pub(super) fn relation_member(
        &mut self,
        p: &Term,
        relation: &Term,
        len: usize,
    ) -> Result<ExprId> {
        let (ty, side) = match &relation.value {
            Value::Inverse(r) => {
                let x = self.coordinate(p, 1)?;
                let y = self.coordinate(p, 0)?;
                let swapped = self.pair(x, y)?;
                return self.member(&swapped, r, len);
            }
            Value::Extension(slot) => {
                let x = self.value(&self.coordinate(p, 0)?, len)?;
                let y = self.value(&self.coordinate(p, 1)?, len)?;
                let predicate = self.b.node(Expr::BVar((len - 1 - slot) as u64));
                return Ok(self.b.apply(predicate, &[x, y]));
            }
            Value::Side(side, r) => {
                let (a, b) = self.components(r.ty.element()?)?;
                (if *side == 0 { b } else { a }, Some((*side, r)))
            }
            Value::Composition(_, r) => (self.components(r.ty.element()?)?.1, None),
            _ => anyhow::bail!("expected a relation"),
        };
        let domain = self.domain(ty, len)?;
        let name = self.bind(ty);
        let witness = Term {
            ty,
            value: Value::Local(len),
        };
        let body = if let Some((side, r)) = side {
            let pair = if side == 0 {
                self.pair(p.clone(), witness)?
            } else {
                self.pair(witness, p.clone())?
            };
            self.member(&pair, r, len + 1)?
        } else {
            let Value::Composition(s, r) = &relation.value else {
                unreachable!()
            };
            let left = self.pair(self.coordinate(p, 0)?, witness.clone())?;
            let right = self.pair(witness, self.coordinate(p, 1)?)?;
            let lhs = self.member(&left, r, len + 1)?;
            let rhs = self.member(&right, s, len + 1)?;
            self.connective("And", lhs, rhs)?
        };
        self.bound.pop();
        self.b.quantifier(Quantifier::Exists, name, domain, body)
    }
}
