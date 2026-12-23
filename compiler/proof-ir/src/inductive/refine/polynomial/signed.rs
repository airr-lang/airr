//! Certify an Int polynomial as the difference of two Nat polynomials.
//! Every node carries evidence for value + ofNat(neg) = ofNat(pos).
use super::*;

// Extra lemmas supplied by Ring.Basic after the six Nat rules.
pub(super) const RULES: usize = 9;

#[derive(Clone, Copy)]
pub(super) struct Difference {
    pub value: Id,
    pub pos: Id,
    pub neg: Id,
    pub proof: Id,
}

pub(super) struct Signed {
    atom: Id,
    positive: Id,
    negative: Id,
    plus: Id,
    product: Id,
    power_zero: Id,
    power_one: Id,
    power_step: Id,
    forms: HashMap<Id, Difference>,
    // Only the two Nat projections of an integer variable are atomic.
    pub projections: Vec<Id>,
    pub squares: Vec<(Id, Difference)>,
}

impl Signed {
    pub(super) fn new(
        atom: Id,
        positive: Id,
        negative: Id,
        plus: Id,
        product: Id,
        [power_zero, power_one, power_step]: [Id; 3],
    ) -> Self {
        Self {
            atom,
            positive,
            negative,
            plus,
            product,
            power_zero,
            power_one,
            power_step,
            forms: HashMap::new(),
            projections: vec![],
            squares: vec![],
        }
    }

    fn negate(&self, a: &mut Attempt<'_>, value: Id, x: Difference) -> Result<Difference> {
        let proof = a.applications(self.negative, &[x.value, x.pos, x.neg, x.proof])?;
        Ok(Difference {
            value,
            pos: x.neg,
            neg: x.pos,
            proof,
        })
    }

    pub(super) fn split(
        &mut self,
        a: &mut Attempt<'_>,
        value: Id,
        depth: usize,
    ) -> Result<Difference> {
        a.tick()?;
        if depth >= 48 {
            bail!(mismatch("integer polynomial expression too deep"));
        }
        let value = a.root(value)?;
        if let Some(&known) = self.forms.get(&value) {
            return Ok(known);
        }
        let result = self.expand(a, value, depth)?;
        self.forms.insert(value, result);
        Ok(result)
    }

    fn combine(
        &self,
        a: &mut Attempt<'_>,
        value: Id,
        x: Difference,
        y: Difference,
        mul: bool,
    ) -> Result<Difference> {
        let proof = a.applications(
            if mul { self.product } else { self.plus },
            &[
                x.value, x.pos, x.neg, y.value, y.pos, y.neg, x.proof, y.proof,
            ],
        )?;
        let add = a.named_term("Nat.add")?;
        let (pos, neg) = if mul {
            let times = a.named_term("Nat.mul")?;
            let pp = a.applications(times, &[x.pos, y.pos])?;
            let nn = a.applications(times, &[x.neg, y.neg])?;
            let pn = a.applications(times, &[x.pos, y.neg])?;
            let np = a.applications(times, &[x.neg, y.pos])?;
            (
                a.applications(add, &[pp, nn])?,
                a.applications(add, &[pn, np])?,
            )
        } else {
            (
                a.applications(add, &[x.pos, y.pos])?,
                a.applications(add, &[x.neg, y.neg])?,
            )
        };
        Ok(Difference {
            value,
            pos,
            neg,
            proof,
        })
    }

    fn power(
        &mut self,
        a: &mut Attempt<'_>,
        value: Id,
        base: Id,
        n: u64,
        depth: usize,
    ) -> Result<Difference> {
        let pow = a.named_term("Int.pow")?;
        let zero = a.leaf(Expr::Nat("0".into()))?;
        let one = a.leaf(Expr::Nat("1".into()))?;
        if n == 0 {
            return Ok(Difference {
                value,
                pos: one,
                neg: zero,
                proof: a.applications(self.power_zero, &[base])?,
            });
        }
        let x = self.split(a, base, depth + 1)?;
        let mut current = Difference {
            value: a.applications(pow, &[base, one])?,
            proof: a.applications(self.power_one, &[base, x.pos, x.neg, x.proof])?,
            ..x
        };
        if n == 2 {
            // Give elimination the same square bound as an explicit x*x.
            let mul = a.named_term("Int.mul")?;
            let square = a.applications(mul, &[base, base])?;
            self.squares
                .push((base, self.combine(a, square, x, x, true)?));
        }
        let mut k = one;
        for i in 2..=n {
            let next_k = a.leaf(Expr::Nat(i.to_string().into()))?;
            let next = if i == n {
                value
            } else {
                a.applications(pow, &[base, next_k])?
            };
            let mul = a.named_term("Int.mul")?;
            let lhs = a.applications(mul, &[current.value, base])?;
            let d = self.combine(a, lhs, current, x, true)?;
            let proof = a.applications(self.power_step, &[base, k, d.pos, d.neg, d.proof])?;
            current = Difference {
                value: next,
                proof,
                ..d
            };
            k = next_k;
        }
        Ok(current)
    }

    fn expand(&mut self, a: &mut Attempt<'_>, value: Id, depth: usize) -> Result<Difference> {
        if let Some((head, arg)) = a.application(value)? {
            if a.named_leaf(head, "Int.ofNat")? {
                let proof = a.applications(self.positive, &[arg])?;
                return Ok(Difference {
                    value,
                    pos: arg,
                    neg: a.leaf(Expr::Nat("0".into()))?,
                    proof,
                });
            }
            if a.named_leaf(head, "Int.neg")? {
                let x = self.split(a, arg, depth + 1)?;
                return self.negate(a, value, x);
            }
            let succ = a.named_leaf(head, "Int.negSucc")?;
            if succ || a.named_leaf(head, "Int.negOfNat")? {
                let n = if succ {
                    let one = a.leaf(Expr::Nat("1".into()))?;
                    let add = a.named_term("Nat.add")?;
                    a.applications(add, &[arg, one])?
                } else {
                    arg
                };
                let cast = a.named_term("Int.ofNat")?;
                let t = a.applications(cast, &[n])?;
                let x = self.split(a, t, depth + 1)?;
                return self.negate(a, value, x);
            }
        }
        if let Some((op, left, right)) = a.nat_binop(value)? {
            if a.global("Int.pow").ok() == Some(op) {
                let n = a
                    .small_literal(right)?
                    .filter(|n| *n <= 8)
                    .ok_or_else(|| mismatch("expected a literal exponent from 0 to 8"))?;
                return self.power(a, value, left, n, depth);
            }
            let sub = a.global("Int.sub").ok() == Some(op);
            let mul = a.global("Int.mul").ok() == Some(op);
            if sub || mul || a.global("Int.add").ok() == Some(op) {
                let x = self.split(a, left, depth + 1)?;
                let mut y = self.split(a, right, depth + 1)?;
                if sub {
                    let neg = a.named_term("Int.neg")?;
                    let t = a.applications(neg, &[right])?;
                    y = self.negate(a, t, y)?;
                }
                let result = self.combine(a, value, x, y, mul)?;
                if mul && a.identical(left, right)? {
                    self.squares.push((left, result));
                }
                return Ok(result);
            }
        }
        let neg = a.named_term("Int.neg")?;
        let negated = a.applications(neg, &[value])?;
        let cast = a.named_term("AirR.Int.toNat")?;
        let pos = a.applications(cast, &[value])?;
        let neg = a.applications(cast, &[negated])?;
        let proof = a.applications(self.atom, &[value])?;
        self.projections.extend([pos, neg]);
        Ok(Difference {
            value,
            pos,
            neg,
            proof,
        })
    }
}

pub(super) fn equate(a: &mut Attempt<'_>, rules: &[&str], x: Id, y: Id) -> Result<Id> {
    let (poly, signed) = rules
        .split_at_checked(6)
        .context("missing polynomial rules")?;
    let [
        atom,
        positive,
        negative,
        plus,
        product,
        zero,
        one,
        step,
        balanced,
    ] = signed
    else {
        bail!(mismatch("expected integer polynomial rules"));
    };
    let mut s = Signed::new(
        a.named_term(atom)?,
        a.named_term(positive)?,
        a.named_term(negative)?,
        a.named_term(plus)?,
        a.named_term(product)?,
        [a.named_term(zero)?, a.named_term(one)?, a.named_term(step)?],
    );
    let u = s.split(a, x, 0)?;
    let v = s.split(a, y, 0)?;
    let add = a.named_term("Nat.add")?;
    let left = a.applications(add, &[u.pos, v.neg])?;
    let right = a.applications(add, &[v.pos, u.neg])?;
    let mut p = Polynomial::new(a, poly)?;
    // Equal pairs already balance. Avoid expanding high powers a second time.
    let eq = if p.a.identical(left, right)? {
        p.a.push(Part::App(p.refl, left))?
    } else {
        p.atoms = s.projections;
        p.equate(left, right)?
    };
    let rule = a.named_term(balanced)?;
    a.applications(
        rule,
        &[x, u.pos, u.neg, y, v.pos, v.neg, u.proof, v.proof, eq],
    )
}
