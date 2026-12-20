//! Elaborate callbacks, closures, composition, funext and congrFun.
use super::*;

struct Functions {
    domain: Id,
    codomain: Id,
    left: Id,
    right: Id,
}

impl Attempt<'_> {
    pub(super) fn local_type_family(&self, name: &str) -> bool {
        self.locals
            .get(name)
            .and_then(|&i| self.b.family_type(self.telescope[i].1))
            .is_some_and(|(_, level)| level != LevelId(0))
    }

    // Keep ordinary calls (including named type arguments) on their
    // original signature. A dependent callback needs the indexed one.
    pub(super) fn has_dependent_callback(
        &mut self,
        mut terms: &[ProofPath],
        arity: usize,
        locals: &[Id],
    ) -> Result<bool> {
        for _ in 0..arity {
            let (arg, rest) = terms.split_at(ProofPath::term_len(terms)?);
            terms = rest;
            // A closure has no type until we know the callback domain.
            // Named family arguments can supply it, e.g. Pi.map on id.
            if let [label, value] = arg
                && label.argument_name().is_some()
                && self.local_type_family(&value.text)
            {
                return Ok(true);
            }
            if let [head] = arg
                && let Some(&i) = self.locals.get(&head.text)
                && let ty = self.telescope[i].1
                && matches!(self.b.exprs[ty.0], Expr::Forall(_))
                && let ty = self.read(ty, &locals[..i], 0)?
                && let Part::Quantified(_, _, _, body) = self.parts[ty]
                && self.uses_binder(body)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // Composition with constructors or partially applied data operations
    // uses the ordinary implicit argument solver for both operands.
    pub(super) fn fill_composition(
        &mut self,
        site: ApplicationSite<'_>,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        let ApplicationSite {
            slot,
            want,
            depth,
            locals,
            ..
        } = site;
        let marker = self.b.name(NameId(0), ProofPath::FUNCTION);
        let mut operand = |mid: Option<Id>| -> Result<_> {
            let value = self.push(Part::Hole(None))?;
            // In comp(f, |x| ...), the expected input of the composition
            // and the domain of f determine the entire closure type.
            let ty = if let Some(mid) = mid
                && terms
                    .first()
                    .is_some_and(|p| p.closure_parameter().is_some())
                && let target = self.root(want)?
                && let Part::Quantified(Quantifier::Forall, _, a, _) = self.parts[target]
            {
                self.push(Part::Quantified(Quantifier::Forall, marker, a, mid))?
            } else {
                self.push(Part::Hole(None))?
            };
            self.fill(value, ty, terms, 0, false, depth + 1, locals)?;
            let ty = self.root(ty)?;
            let part = self.parts[ty];
            match part {
                Part::Arrow(a, b) | Part::Quantified(Quantifier::Forall, _, a, b)
                    if !self.uses_binder(b)? =>
                {
                    Ok((value, a, b))
                }
                _ => bail!("comp expects nondependent functions"),
            }
        };
        let (f, mid, c) = operand(None)?;
        let (g, a, b) = operand(Some(mid))?;
        self.unify(mid, b)?;
        let result = self.push(Part::Quantified(Quantifier::Forall, marker, a, c))?;
        self.unify(want, result)?;
        let x = self.push(Part::Bound(0))?;
        let f = self.under_binder(f, depth)?;
        let g = self.under_binder(g, depth)?;
        let gx = self.data_app(g, x, depth)?;
        let body = self.data_app(f, gx, depth)?;
        let value = self.push(Part::Lambda(a, body))?;
        self.assign(slot, value)
    }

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
                    || ((self.data_domain(range)? || self.predicate_type(range)?)
                        && !self.uses_binder(range)?) =>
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
            // The codomain lives under the function binder. Open it at
            // the same temporary local used to elaborate the closure body.
            let range = if self.uses_binder(range)? {
                self.instantiate(range, inner[outer], 0, depth)?
            } else {
                range
            };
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

        // congrArg can change the universe, e.g. projecting an optional
        // value into its carrier or mapping a pair to its first component.
        let domain = self.infer(a, locals, &mut vec![], 0)?;
        let codomain = self.infer(b, locals, &mut vec![], 0)?;
        let (u, v) = (self.sort_of(domain)?, self.sort_of(codomain)?);
        let eq = self.leaf(Expr::Const(self.global("Eq")?, Box::new([v])))?;
        let actual = self.applications(eq, &[b, fx, fy])?;
        self.unify(want, actual)?;
        let op = self.leaf(Expr::Const(self.global("congrArg")?, Box::new([u, v])))?;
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
