//! Function applications and the sets defined by their input/output pairs.
use super::*;

impl Sets<'_> {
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
        let eq = self.b.exists_const("Eq")?;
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
            Value::Image(f, source) => {
                let ty = source.ty.element()?;
                let domain = self.domain(ty, len)?;
                let name = self.bind(ty);
                let witness = Term {
                    ty,
                    value: Value::Local(len),
                };
                let input = self.member(&witness, source, len + 1)?;
                let output = self.output_eq(f, &witness, x, len + 1)?;
                self.bound.pop();
                let body = self.connective("And", input, output)?;
                self.b.quantifier(Quantifier::Exists, name, domain, body)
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
