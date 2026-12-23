//! Rebuild a closed real comparison using only Nat, independently of
//! BigRational. The value of each term is (positive - negative)/denominator.
use super::*;
use crate::vc::float::real::{Comparison, Real, Relation};

#[derive(Clone, Copy)]
struct Fraction {
    p: ExprId,
    n: ExprId,
    d: ExprId,
}

impl Arithmetic {
    fn difference(&mut self, a: Fraction, b: Fraction) -> Fraction {
        let p = self.mul(a.p, b.d);
        let q = self.mul(b.n, a.d);
        let n = self.mul(a.n, b.d);
        let m = self.mul(b.p, a.d);
        Fraction {
            p: self.add(p, q),
            n: self.add(n, m),
            d: self.mul(a.d, b.d),
        }
    }

    fn fraction(&mut self, x: &Real) -> Result<Fraction> {
        let zero = self.n(0);
        let one = self.n(1);
        Ok(match x {
            Real::Reduction(_) => bail!("a vector reduction is not a closed rational"),
            Real::Integer(v) => {
                let v0 = self.n(v.unsigned_abs());
                if *v < 0 {
                    Fraction {
                        p: zero,
                        n: v0,
                        d: one,
                    }
                } else {
                    Fraction {
                        p: v0,
                        n: zero,
                        d: one,
                    }
                }
            }
            Real::Float(f, x) => {
                let Node::Int(r) = x.node() else {
                    bail!("open real operand")
                };
                let a = self.decode(*f, *r)?;
                let special = self.or(a.infinity, a.nan);
                let finite = self.not(special);
                self.field_checks.push(finite);
                let mag = self.units(*f, a.magnitude, a.hint);
                let neg = self.mul(mag, a.negative);
                let k = self.n(f.unit_shift().into());
                Fraction {
                    p: self.sub(mag, neg),
                    n: neg,
                    d: self.power(k),
                }
            }
            Real::Abs(x) => {
                let a = self.fraction(x)?;
                let u = self.sub(a.p, a.n);
                let v = self.sub(a.n, a.p);
                Fraction {
                    p: self.add(u, v),
                    n: zero,
                    d: a.d,
                }
            }
            Real::Max(x, y) => {
                let a = self.fraction(x)?;
                let b = self.fraction(y)?;
                let delta = self.difference(a, b);
                let take_b = self.le(delta.p, delta.n);
                Fraction {
                    p: self.select(take_b, b.p, a.p),
                    n: self.select(take_b, b.n, a.n),
                    d: self.select(take_b, b.d, a.d),
                }
            }
            Real::Binary(op, x, y) => {
                let a = self.fraction(x)?;
                let mut b = self.fraction(y)?;
                match op {
                    Op::Add => self.difference(
                        a,
                        Fraction {
                            p: b.n,
                            n: b.p,
                            d: b.d,
                        },
                    ),
                    Op::Sub => self.difference(a, b),
                    Op::Mul | Op::Div => {
                        if *op == Op::Div {
                            let u = self.sub(b.p, b.n);
                            let v = self.sub(b.n, b.p);
                            let d = self.add(u, v);
                            let nonzero = self.le(one, d);
                            self.field_checks.push(nonzero);
                            let pos = self.le(b.n, b.p);
                            let p = self.mul(pos, b.d);
                            b = Fraction {
                                p,
                                n: self.sub(b.d, p),
                                d,
                            };
                        }
                        let pp = self.mul(a.p, b.p);
                        let nn = self.mul(a.n, b.n);
                        let pn = self.mul(a.p, b.n);
                        let np = self.mul(a.n, b.p);
                        Fraction {
                            p: self.add(pp, nn),
                            n: self.add(pn, np),
                            d: self.mul(a.d, b.d),
                        }
                    }
                    Op::Sqrt | Op::Fma | Op::Ftz => bail!("expected a binary rational operation"),
                }
            }
        })
    }
}

pub(in crate::vc::float) fn check_real(c: &Comparison) -> Result<AxiomReport> {
    let mut a = Arithmetic::new()?;
    let x = a.fraction(&c.left)?;
    let y = a.fraction(&c.right)?;
    let delta = a.difference(x, y);
    let result = match c.relation {
        Relation::Le => a.le(delta.p, delta.n),
        Relation::Eq => a.eq(delta.p, delta.n),
        Relation::Lt => {
            let reversed = a.le(delta.n, delta.p);
            a.not(reversed)
        }
    };
    let valid = if c.value { result } else { a.not(result) };
    a.theorem("float_exact", valid);
    let mut lib = a.terms.0.library(Default::default());
    Ok(lib.check_named("float_exact", true)?.axiom_report())
}
