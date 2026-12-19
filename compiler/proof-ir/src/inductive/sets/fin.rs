//! Track a finite index's bound across nested quantifiers and projections.
use super::*;

impl Sets<'_> {
    pub(super) fn bound_expression(
        &mut self,
        mut input: &[ProofPath],
        len: usize,
    ) -> Result<Limit> {
        for part in input.iter() {
            if part.arity == 0
                && !part.is_arithmetic_term()
                && !part.text.as_bytes().first().is_some_and(u8::is_ascii_digit)
            {
                ensure!(
                    self.local(&part.text).is_some(),
                    "unknown bound {}",
                    part.text
                );
            }
        }
        let term = self.parse(&mut input, 0)?;
        ensure!(
            input.is_empty() && term.ty == self.natural(),
            "expected a Nat bound"
        );
        let n = self.value(&term, len)?;
        self.fin_limit(n, len)
    }

    // Intern applications by their two children, using absolute slots for
    // variables. The same n + 1 can have different binder depths and IDs in
    // a Fin type, the predicate of an initial segment and an inequality.
    pub(super) fn fin_limit(&mut self, n: ExprId, slot: usize) -> Result<Limit> {
        self.limit_at(n, slot, 0, 0)
    }

    fn limit_at(&mut self, n: ExprId, slot: usize, inner: u64, depth: usize) -> Result<Limit> {
        ensure!(depth <= 64, "index bound nesting limit exceeded");
        Ok(match self.b.exprs[n.0] {
            // Subtype.val includes its predicate. Keep the predicate's own
            // variables relative and move only references to outer binders.
            Expr::BVar(i) if i < inner => Limit::Bound(i),
            Expr::BVar(i) => Limit::Local(
                slot.checked_sub(usize::try_from(i - inner)? + 1)
                    .context("unbound index limit")?,
            ),
            Expr::Nat(ref digits) => {
                Limit::Closed(*self.atoms.entry(Atom::Number(digits.clone())).or_insert(n))
            }
            Expr::Const(name, ref levels) => Limit::Closed(
                *self
                    .atoms
                    .entry(Atom::Constant(name, levels.clone()))
                    .or_insert(n),
            ),
            Expr::App(f, x) => {
                let f = self.limit_at(f, slot, inner, depth + 1)?;
                let x = self.limit_at(x, slot, inner, depth + 1)?;
                Limit::App(self.pairs.insert_full((f, x)).0)
            }
            Expr::Lam(ref binder) if binder.info == BinderInfo::Default => {
                let (domain, body) = (binder.domain, binder.body);
                let a = self.limit_at(domain, slot, inner, depth + 1)?;
                let b = self.limit_at(body, slot, inner + 1, depth + 1)?;
                Limit::Lambda(self.pairs.insert_full((a, b)).0)
            }
            _ => anyhow::bail!("expected a Nat expression for the index bound"),
        })
    }

    pub(super) fn limit(&mut self, bound: Limit, len: usize) -> Result<ExprId> {
        ensure!(
            self.b.source_terms() < kernel::TERM_LIMIT,
            "proof term limit exceeded"
        );
        Ok(match bound {
            Limit::Local(slot) => {
                let index = len.checked_sub(slot + 1).context("unbound index limit")?;
                self.b.node(Expr::BVar(index as u64))
            }
            Limit::Bound(i) => self.b.node(Expr::BVar(i)),
            Limit::Closed(value) => value,
            Limit::Lambda(index) => {
                let (a, b) = self.pairs[index];
                let domain = self.limit(a, len)?;
                let body = self.limit(b, len + 1)?;
                self.b
                    .binder(NameId(0), domain, body, BinderInfo::Default, true)
            }
            Limit::App(index) => {
                let (f, x) = self.pairs[index];
                let f = self.limit(f, len)?;
                let x = self.limit(x, len)?;
                self.b.node(Expr::App(f, x))
            }
        })
    }

    pub(super) fn fin_field(&mut self, field: &str, x: &Term, len: usize) -> Result<ExprId> {
        let Ty {
            base: Base::Fin(bound),
            sets: 0,
        } = x.ty
        else {
            anyhow::bail!("expected a Fin index");
        };
        let n = self.limit(bound, len)?;
        let value = self.value(x, len)?;
        let op = self.b.path(field)?;
        let op = self.b.node(Expr::Const(op, Box::new([])));
        Ok(self.b.apply(op, &[n, value]))
    }

    // Recover n from the evidence. Keep both arguments in the statement so
    // the kernel checks that the evidence proves the bound for this value.
    pub(super) fn fin_mk<'t>(
        &mut self,
        input: &mut &'t [ProofPath],
        depth: usize,
    ) -> Result<Term<'t>> {
        let x = self.parse(input, depth + 1)?;
        ensure!(x.ty == self.natural(), "Fin::mk expects a natural index");
        let (proof, rest) = input.split_first().context("missing Fin bound")?;
        *input = rest;
        let (limit, evidence) = if proof.text == ".is_lt" && proof.arity == 1 {
            let i = self.parse(input, depth + 1)?;
            let Ty {
                base: Base::Fin(bound),
                sets: 0,
            } = i.ty
            else {
                anyhow::bail!("expected a Fin index");
            };
            (bound, Membership::Property(Rc::new(i)))
        } else {
            ensure!(proof.arity == 0, "expected a Fin bound hypothesis");
            let (slot, ty) = self
                .local(&proof.text)
                .context("expected a Fin bound hypothesis")?;
            let (_, _, n) = state::nat_lt(ty, |id| {
                state::raw(&self.b.names, &self.b.levels, &self.b.exprs, id, |_| None)
            })
            .context("Fin::mk expects a strict bound")?;
            (self.fin_limit(n, slot)?, Membership::Hypothesis(slot))
        };
        Ok(Term {
            ty: Ty {
                base: Base::Fin(limit),
                sets: 0,
            },
            value: Value::FinMk(Rc::new(x), evidence),
        })
    }
}
