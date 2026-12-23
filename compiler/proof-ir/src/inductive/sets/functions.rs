//! Function applications and the sets defined by their input/output pairs.
use super::*;

impl Sets<'_> {
    // Infer the type of |x| x from the set. For |x| g(f(x)), work from
    // the bound variable outwards and check each intermediate type.
    pub(super) fn image_arguments<'t>(
        &mut self,
        input: &mut &'t [ProofPath],
        depth: usize,
    ) -> Result<(Term<'t>, Term<'t>)> {
        let Some(x) = input.first().and_then(ProofPath::closure_parameter) else {
            return Ok((self.parse(input, depth)?, self.parse(input, depth)?));
        };
        let (closure, rest) = input.split_at(ProofPath::term_len(input)?);
        *input = rest;
        let set = self.parse(input, depth)?;
        let f = match &closure[1..] {
            [v] if v.arity == 0 && v.text == x => {
                let ty = set.ty.element()?;
                ensure!(ty.base != Base::Infer, "cannot infer identity domain");
                Term {
                    ty: self.arrow(ty, ty),
                    value: Value::Identity,
                }
            }
            [functions @ .., v] if v.arity == 0 && v.text == x => {
                ensure!(
                    depth + functions.len() < 32,
                    "set expression nesting limit exceeded"
                );
                let mut chain = None;
                for f in functions.iter().rev() {
                    ensure!(
                        f.arity == 1 && f.text != x,
                        "expected a unary function of the bound variable"
                    );
                    let (slot, domain) =
                        self.local(&f.text).context("expected a local function")?;
                    let outer = Term {
                        ty: self.data_type(domain, slot, 0)?,
                        value: Value::Local(slot),
                    };
                    chain = Some(match chain {
                        Some(inner) => self.compose_functions(outer, inner)?,
                        None => outer,
                    });
                }
                chain.context("missing function")?
            }
            _ => anyhow::bail!("expected an identity or function applied to the bound variable"),
        };
        Ok((f, set))
    }

    pub(super) fn compose_functions<'t>(&mut self, g: Term<'t>, f: Term<'t>) -> Result<Term<'t>> {
        let (a, b) = self.signature(f.ty)?;
        let (mid, c) = self.signature(g.ty)?;
        ensure!(mid == b, "comp requires matching intermediate types");
        Ok(Term {
            ty: self.arrow(a, c),
            value: Value::Composition(Rc::new(g), Rc::new(f)),
        })
    }

    pub(super) fn arrow(&mut self, a: Ty, b: Ty) -> Ty {
        Ty {
            base: Base::Function(self.types.insert_full((a, b)).0),
            sets: 0,
        }
    }

    pub(super) fn signature(&self, ty: Ty) -> Result<(Ty, Ty)> {
        if let Base::Function(i) = ty.base
            && ty.sets == 0
        {
            return Ok(self.types[i]);
        }
        anyhow::bail!("expected a function")
    }

    pub(super) fn call<'t>(&self, f: &Term<'t>, arg: &Term<'t>) -> Result<Term<'t>> {
        let (input, ty) = self.signature(f.ty)?;
        ensure!(input == arg.ty, "function argument type mismatch");
        Ok(Term {
            ty,
            value: Value::Apply(Rc::new(f.clone()), Rc::new(arg.clone())),
        })
    }

    // Both ways of associating composition produce the same chain of
    // applications, even under the binder introduced by graph membership.
    pub(super) fn applied_value(&mut self, f: &Term, arg: ExprId, len: usize) -> Result<ExprId> {
        Ok(match &f.value {
            Value::Identity => arg,
            Value::Composition(g, h) => {
                let mid = self.applied_value(h, arg, len)?;
                self.applied_value(g, mid, len)?
            }
            _ => {
                let op = self.value(f, len)?;
                self.b.node(Expr::App(op, arg))
            }
        })
    }

    fn output_eq(&mut self, f: &Term, a: &Term, b: &Term, len: usize) -> Result<ExprId> {
        let ty = self.domain(b.ty, len)?;
        let value = self.value(&self.call(f, a)?, len)?;
        let out = self.value(b, len)?;
        let eq = self.equality(b.ty)?;
        Ok(self.b.apply(eq, &[ty, value, out]))
    }

    pub(super) fn function_member(&mut self, x: &Term, set: &Term, len: usize) -> Result<ExprId> {
        match &set.value {
            Value::Graph(f) => {
                let a = self.coordinate(x, 0)?;
                let b = self.coordinate(x, 1)?;
                self.output_eq(f, &a, &b, len)
            }
            Value::Preimage(f, range) => self.member(&self.call(f, x)?, range, len),
            Value::Image(f, _) | Value::Range(f) => {
                let (ty, _) = self.signature(f.ty)?;
                let domain = self.domain(ty, len)?;
                let name = self.bind(ty);
                let witness = Term {
                    ty,
                    value: Value::Local(len),
                };
                let output = self.output_eq(f, &witness, x, len + 1)?;
                let body = if let Value::Image(_, source) = &set.value {
                    let input = self.member(&witness, source, len + 1)?;
                    self.connective("And", input, output)?
                } else {
                    output
                };
                self.bound.pop();
                let u = self.sort(ty)?;
                self.b
                    .quantifier(Quantifier::ExistsAt(u), name, domain, body)
            }
            Value::ClosedSupersets(f, source) => {
                // A binary operation needs a second input from the same
                // candidate. Each membership premise occupies a binder too.
                let contains = self.subset(source, x, len)?;
                let ty = x.ty.element()?;
                let domain = self.domain(ty, len)?;
                let name = self.bind(ty);
                let a = Term {
                    ty,
                    value: Value::Local(len),
                };
                let premise = self.member(&a, x, len + 1)?;
                let fa = self.call(f, &a)?;
                let conclusion = if fa.ty == ty {
                    self.member(&fa, x, len + 2)?
                } else {
                    let second = self.bind(ty);
                    let b = Term {
                        ty,
                        value: Value::Local(len + 2),
                    };
                    let domain = self.domain(ty, len + 2)?;
                    let premise = self.member(&b, x, len + 3)?;
                    let result = self.member(&self.call(&fa, &b)?, x, len + 4)?;
                    self.bound.pop();
                    let body = self.b.pi(NameId(0), premise, result);
                    self.b.pi(second, domain, body)
                };
                self.bound.pop();
                let body = self.b.pi(NameId(0), premise, conclusion);
                let closed = self.b.pi(name, domain, body);
                self.connective("And", contains, closed)
            }
            _ => anyhow::bail!("expected a set defined by a function"),
        }
    }
}
