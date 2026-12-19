use super::*;

impl Attempt<'_> {
    pub(super) fn monomial(&mut self, mul: Id, factors: &[Id]) -> Result<Id> {
        let Some((&first, rest)) = factors.split_first() else {
            return self.leaf(Expr::Nat("1".into()));
        };
        rest.iter()
            .try_fold(first, |term, &x| self.applications(mul, &[term, x]))
    }

    // Materialize only the selected products. Signed equality multipliers
    // use a proof of the chosen orientation, never a negative Nat scalar.
    pub(in super::super) fn premise_bound(
        &mut self,
        p: Premise,
        [scale, gap, forward, reverse, product]: [&str; 5],
    ) -> Result<Option<Bound>> {
        let Some(source) = p.source else {
            return Ok(None);
        };
        if p.weight == 0 {
            return Ok(None);
        }
        let Source {
            left: a,
            right: b,
            mut proof,
            equality,
        } = source;
        if equality {
            let rule = self.named_term(if p.reverse { reverse } else { forward })?;
            proof = self.applications(rule, &[a, b, proof])?;
        }
        let (a, b) = if p.reverse { (b, a) } else { (a, b) };
        let add = self.named_term("Nat.add")?;
        let mul = self.named_term("Nat.mul")?;
        let factor = match p.factor {
            Factor::Monomial(m) if m.is_empty() => {
                return Ok(Some(Bound {
                    left: a,
                    right: b,
                    proof,
                    weight: p.weight,
                }));
            }
            Factor::Monomial(m) => self.monomial(mul, &m)?,
            Factor::Square(x, y, plus) => {
                let y = match y {
                    Some(y) => y,
                    None => self.leaf(Expr::Nat("1".into()))?,
                };
                if !plus {
                    // (x-y)^2 is represented by l <= r. Its product
                    // with b-a is (r*b+l*a)-(r*a+l*b).
                    let two = self.leaf(Expr::Nat("2".into()))?;
                    let xy = self.applications(mul, &[x, y])?;
                    let l = self.applications(mul, &[two, xy])?;
                    let xx = self.applications(mul, &[x, x])?;
                    let yy = self.applications(mul, &[y, y])?;
                    let r = self.applications(add, &[xx, yy])?;
                    let ra = self.applications(mul, &[r, a])?;
                    let lb = self.applications(mul, &[l, b])?;
                    let rb = self.applications(mul, &[r, b])?;
                    let la = self.applications(mul, &[l, a])?;
                    let gap = self.named_term(gap)?;
                    let gap = self.applications(gap, &[x, y])?;
                    let product = self.named_term(product)?;
                    return Ok(Some(Bound {
                        left: self.applications(add, &[ra, lb])?,
                        right: self.applications(add, &[rb, la])?,
                        proof: self.applications(product, &[a, b, l, r, proof, gap])?,
                        weight: p.weight,
                    }));
                }
                let sum = self.applications(add, &[x, y])?;
                self.applications(mul, &[sum, sum])?
            }
        };
        let scale = self.named_term(scale)?;
        Ok(Some(Bound {
            left: self.applications(mul, &[factor, a])?,
            right: self.applications(mul, &[factor, b])?,
            proof: self.applications(scale, &[a, b, factor, proof])?,
            weight: p.weight,
        }))
    }
}
