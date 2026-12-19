//! Reconstruct a weighted sum of squares in a fixed monomial basis. The worker
//! only sees coefficients of the goal and the allowed premise products.
use super::{linear::Bound, *};
use certificate::Verified;
use std::collections::BTreeMap;

mod certificate;
mod constraints;

use constraints::Premise;
type Terms = BTreeMap<Vec<Id>, i64>;

struct Quadratic {
    basis: Vec<Id>,
    // Upper triangle, with the full coefficient of each mixed monomial.
    coefficients: Vec<Vec<i64>>,
    quartic: bool,
}

impl Quadratic {
    fn new(basis: Vec<Id>) -> Self {
        let n = basis.len();
        Self {
            basis,
            coefficients: vec![vec![0; n]; n],
            quartic: false,
        }
    }

    fn request(&self, premises: &[Premise]) -> Vec<i64> {
        if self.quartic {
            let a = &self.coefficients;
            return vec![-3, a[0][0], a[0][1], a[0][2], a[1][2], a[2][2]];
        }
        let n = self.basis.len();
        if n <= 9 && premises.len() <= 12 && premises.iter().all(Premise::diagonal) {
            let mut data = vec![-1, n as i64, premises.len() as i64];
            data.extend((0..n).map(|i| self.coefficients[i][i]));
            for (i, row) in self.coefficients.iter().enumerate() {
                data.extend(&row[i + 1..]);
            }
            for premise in premises {
                let start = data.len();
                data.resize(start + n, 0);
                for &(i, _, c) in &premise.entries {
                    data[start + i] = c;
                }
            }
            return data;
        }
        let mut data = vec![-4, n as i64, premises.len() as i64, 0];
        // The low seven bits encode the position in a 10 by 10 matrix.
        let encode = |i: usize, j: usize, c: i64| 128 * c + (10 * i + j) as i64;
        for (i, row) in self.coefficients.iter().enumerate() {
            for (j, &c) in row.iter().enumerate().skip(i) {
                if c != 0 {
                    data.push(encode(i, j, c));
                }
            }
        }
        data[3] = (data.len() - 4) as i64;
        for premise in premises {
            data.push(premise.entries.len() as i64);
            data.extend(premise.entries.iter().map(|&(i, j, c)| encode(i, j, c)));
        }
        data
    }
}

impl Polynomial<'_, '_> {
    pub(super) fn terms(&mut self, left: Id, right: Id) -> Result<Terms> {
        let mut terms = BTreeMap::new();
        for (term, sign) in [(right, 1), (left, -1)] {
            let (key, _) = self.normalize(term, 0)?;
            self.collect_monomials(key, &mut vec![], &mut terms, sign)?;
        }
        terms.retain(|_, v| *v != 0);
        Ok(terms)
    }

    // Homogenize a univariate polynomial using y = 1. In two variables
    // every remaining monomial must already have total degree four.
    fn binary_quartic(&mut self, terms: Terms) -> Result<Quadratic> {
        let mut vars: Vec<_> = terms.keys().flatten().copied().collect();
        vars.sort_unstable();
        vars.dedup();
        let x = vars[0];
        let y = match vars.as_slice() {
            [_] => self.a.leaf(Expr::Nat("1".into()))?,
            [_, y] if terms.keys().all(|xs| xs.len() == 4) => *y,
            _ => bail!(mismatch(
                "expected a polynomial of degree at most two, a univariate quartic or a homogeneous binary quartic"
            )),
        };
        let xx = self.a.applications(self.mul, &[x, x])?;
        let xy = self.a.applications(self.mul, &[x, y])?;
        let yy = self.a.applications(self.mul, &[y, y])?;
        let mut q = Quadratic::new(vec![xx, xy, yy]);
        q.quartic = true;
        for (factors, c) in terms {
            let degree = factors.iter().filter(|&&id| id == x).count();
            let (i, j) = [(2, 2), (1, 2), (0, 2), (0, 1), (0, 0)][degree];
            q.coefficients[i][j] += c;
        }
        Ok(q)
    }

    // Read the same canonical Horner form used by ring.
    fn collect_monomials(
        &mut self,
        key: Key,
        factors: &mut Vec<Id>,
        terms: &mut Terms,
        sign: i64,
    ) -> Result<()> {
        self.a.tick()?;
        match self.nodes[key].form {
            Form::Constant(0) => (),
            Form::Constant(c) => {
                if c > 1_000_000_000 {
                    bail!(mismatch("square coefficient exceeds 1000000000"));
                }
                *terms.entry(factors.clone()).or_default() += sign * c as i64;
            }
            Form::Horner(x, head, tail) => {
                if factors.len() == 4 {
                    bail!(mismatch("expected a polynomial of degree at most four"));
                }
                factors.push(x);
                self.collect_monomials(head, factors, terms, sign)?;
                factors.pop();
                self.collect_monomials(tail, factors, terms, sign)?;
            }
        }
        Ok(())
    }
}

impl Attempt<'_> {
    fn scaled_term(&mut self, mul: Id, k: i64, x: Id) -> Result<Id> {
        if k == 1 {
            return Ok(x);
        }
        let factor = self.leaf(Expr::Nat(k.to_string().into()))?;
        self.applications(mul, &[factor, x])
    }

    pub(in super::super) fn nat_sos(
        &mut self,
        slots: &[Id],
        hypotheses: &[(Id, Id)],
        rules: &[&str],
        search: impl FnOnce(&[i64]) -> Result<Vec<i64>>,
    ) -> Result<()> {
        let [
            base @ ..,
            cancel,
            gap_name,
            nonneg,
            forward,
            reverse,
            product,
        ] = rules
        else {
            bail!(mismatch("missing square lemmas"));
        };
        let [poly @ .., scale, _, _] = base else {
            bail!(mismatch("missing combination lemmas"));
        };
        let &(_, target) = self.goals.last().context("missing proof goal")?;
        let Some((left, right, false)) = self.nat_inequality(target)? else {
            bail!(mismatch("expected a non-strict polynomial Nat inequality"));
        };
        let basis: Vec<_> = slots
            .iter()
            .enumerate()
            .filter_map(|(i, &id)| self.same_leaf(self.telescope[i].1, self.nat).then_some(id))
            .collect();
        if basis.len() > 8 {
            bail!(mismatch("square search supports at most 8 Nat locals"));
        }
        let mut normalizer = Polynomial::new(self, poly)?;
        let (q, mut premises) = normalizer.constrained_goal(&basis, left, right, hypotheses)?;
        let cert = search(&q.request(&premises))?;
        let Verified { d, slack, squares } = q.verify(&cert, &mut premises)?;
        let add = self.named_term("Nat.add")?;
        let mul = self.named_term("Nat.mul")?;
        let gap = self.named_term(gap_name)?;
        let nonneg = self.named_term(nonneg)?;
        let zero = self.leaf(Expr::Nat("0".into()))?;
        let two = self.leaf(Expr::Nat("2".into()))?;
        let mut s = zero;
        let mut bounds = vec![];
        for premise in premises {
            if let Some(bound) =
                self.premise_bound(premise, [scale, gap_name, forward, reverse, product])?
            {
                bounds.push(bound);
            }
        }
        for (i, &t) in q.basis.iter().enumerate() {
            if slack[i] > 0 {
                let square = self.applications(mul, &[t, t])?;
                let term = self.scaled_term(mul, slack[i], square)?;
                s = self.applications(add, &[s, term])?;
            }
        }
        // Split a signed form into two Nat sums. Prove (x-y)^2 >= 0
        // via 2xy <= x^2+y^2, avoiding truncated subtraction.
        for square in squares {
            let mut sides = [None, None];
            for (&t, c) in q.basis.iter().zip(square.factors) {
                if c == 0 {
                    continue;
                }
                let term = self.scaled_term(mul, c.abs(), t)?;
                let side = &mut sides[usize::from(c < 0)];
                *side = Some(match *side {
                    None => term,
                    Some(sum) => self.applications(add, &[sum, term])?,
                });
            }
            let (left, right, proof) = match sides {
                [Some(x), Some(y)] => {
                    let xy = self.applications(mul, &[x, y])?;
                    let xx = self.applications(mul, &[x, x])?;
                    let yy = self.applications(mul, &[y, y])?;
                    (
                        self.applications(mul, &[two, xy])?,
                        self.applications(add, &[xx, yy])?,
                        self.applications(gap, &[x, y])?,
                    )
                }
                [Some(t), None] | [None, Some(t)] => {
                    let sq = self.applications(mul, &[t, t])?;
                    (zero, sq, self.applications(nonneg, &[sq])?)
                }
                [None, None] => bail!(mismatch("empty square form")),
            };
            bounds.push(Bound {
                left,
                right,
                proof,
                weight: square.weight,
            });
        }
        self.finish_bounds(
            base,
            (left, right),
            bounds,
            s,
            (d != 1).then_some((d, *cancel)),
        )
    }
}
