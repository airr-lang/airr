//! Specialize funext and congrFun to ordinary nondependent functions.
use super::*;

struct Functions {
    domain: Id,
    codomain: Id,
    left: Id,
    right: Id,
}

impl Attempt<'_> {
    // Elaborate the body in a temporary telescope. Reopening its emitted
    // term under one binder abstracts just the input, including occurrences
    // inside the predicate supplied to Classical.choose.
    pub(super) fn fill_closure(
        &mut self,
        name: &str,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        let target = self.root(want)?;
        let expected = self.parts[target];
        let (domain, range) = match expected {
            // A checked library may name the argument of a nondependent
            // function, as in the summand (n : Nat) → Nat.
            Part::Quantified(Quantifier::Forall, marker, domain, range)
                if state::label(&self.b.names, marker) == ProofPath::FUNCTION
                    || (self.data_domain(range)? && !self.uses_binder(range)?) =>
            {
                (domain, range)
            }
            Part::Arrow(domain, range) if self.predicate_type(range)? => (domain, range),
            _ => bail!(Mismatch(
                "a closure requires an expected function type".into()
            )),
        };
        let ty = self.emit(domain, 0)?;
        let mut inner = locals.to_vec();
        let outer = self.locals.len();
        self.bind(name, ty, &mut inner)?;
        let body = (|| {
            let expected = self.root(range)?;
            if matches!(self.parts[expected], Part::Leaf(id) if matches!(self.b.exprs[id.0], Expr::Sort(LevelId(0))))
            {
                // Check the returned proposition as we would a local annotation.
                let (formula, rest) = terms.split_at(ProofPath::term_len(terms)?);
                *terms = rest;
                return self.formula(formula);
            }
            let body = self.push(Part::Hole(None))?;
            self.fill(body, range, terms, 0, false, depth + 1, &inner)?;
            self.emit(body, 0)
        })();
        self.truncate_scope(outer, &mut inner);
        let body = self.read_under(body?, locals, 0, 1)?;
        let value = self.push(Part::Lambda(domain, body))?;
        self.assign(slot, value)
    }

    pub(super) fn fill_congr_arg(
        &mut self,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        let (mut function, rest) = terms.split_at(ProofPath::term_len(terms)?);
        *terms = rest;
        let h = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(h, ty, terms, 0, false, depth + 1, locals)?;
        let (a, x, y) = self
            .equality_parts(ty)?
            .context("congrArg requires an equality")?;
        let b = self.push(Part::Hole(None))?;
        let marker = self.b.name(NameId(0), ProofPath::FUNCTION);
        let arrow = self.push(Part::Quantified(Quantifier::Forall, marker, a, b))?;
        let f = self.push(Part::Hole(None))?;
        self.fill(f, arrow, &mut function, 0, false, depth + 1, locals)?;
        let fx = self.data_app(f, x, depth)?;
        let fy = self.data_app(f, y, depth)?;

        let eq = self.b.exists_const("Eq")?;
        let Expr::Const(_, levels) = &self.b.exprs[eq.0] else {
            unreachable!()
        };
        let one = levels[0];
        let eq = self.push(Part::Leaf(eq))?;
        let actual = self.applications(eq, &[b, fx, fy])?;
        self.unify(want, actual)?;
        let op = self.leaf(Expr::Const(self.global("congrArg")?, Box::new([one, one])))?;
        let proof = self.applications(op, &[a, b, x, y, f, h])?;
        self.assign(slot, proof)
    }

    fn functions(&mut self, ty: Id, rule: &str) -> Result<Functions> {
        if let Some((carrier, left, right)) = self.equality_parts(ty)? {
            let carrier = self.root(carrier)?;
            if let Part::Arrow(domain, codomain) = self.parts[carrier]
                && self.predicate_type(codomain)?
            {
                return Ok(Functions {
                    domain,
                    codomain,
                    left,
                    right,
                });
            }
            if let Part::Quantified(Quantifier::Forall, marker, domain, codomain) =
                self.parts[carrier]
                && state::label(&self.b.names, marker) == ProofPath::FUNCTION
            {
                return Ok(Functions {
                    domain,
                    codomain,
                    left,
                    right,
                });
            }
        }
        bail!(Mismatch(format!("{rule} requires a function equality")))
    }

    fn at_input(&mut self, f: Id, input: Id) -> Result<Id> {
        let f = self.root(f)?;
        if let Part::Lambda(_, body) = self.parts[f] {
            self.instantiate(body, input, 0, 0)
        } else {
            self.push(Part::App(f, input))
        }
    }

    fn pointwise(&mut self, rule: &str, data: Functions, x: Id) -> Result<(Id, Id)> {
        let Functions {
            domain,
            codomain,
            left,
            right,
        } = data;
        let lhs = self.at_input(left, x)?;
        let rhs = self.at_input(right, x)?;
        let u = self.carrier_level(domain)?;
        let v = if self.predicate_type(codomain)? {
            self.b.level(Level::Succ(LevelId(0)))
        } else {
            self.carrier_level(codomain)?
        };
        let eq = self.leaf(Expr::Const(self.global("Eq")?, Box::new([v])))?;
        let goal = self.applications(eq, &[codomain, lhs, rhs])?;
        let family = self.push(Part::Lambda(domain, codomain))?;
        let op = self.leaf(Expr::Const(self.global(rule)?, Box::new([u, v])))?;
        let proof = self.applications(op, &[domain, family, left, right])?;
        Ok((goal, proof))
    }

    pub(super) fn function_extensionality(&mut self, want: Id, hole: Id) -> Result<(Id, Id)> {
        let data = self.functions(want, "funext")?;
        let domain = data.domain;
        let x = self.push(Part::Bound(0))?;
        let (body, proof) = self.pointwise("funext", data, x)?;
        let name = self.b.name(NameId(0), "x");
        let goal = self.push(Part::Quantified(Quantifier::Forall, name, domain, body))?;
        Ok((goal, self.push(Part::App(proof, hole))?))
    }

    pub(super) fn fill_congr_fun(
        &mut self,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        let proof = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(proof, ty, terms, 0, false, depth + 1, locals)?;
        let data = self.functions(ty, "congrFun")?;
        let input = self.push(Part::Hole(None))?;
        self.fill(input, data.domain, terms, 0, false, depth + 1, locals)?;
        let (actual, op) = self.pointwise("congrFun", data, input)?;
        self.unify(want, actual)?;
        let result = self.applications(op, &[proof, input])?;
        self.assign(slot, result)
    }
}
