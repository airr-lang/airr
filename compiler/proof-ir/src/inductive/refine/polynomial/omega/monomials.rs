//! nlinarith uses one column per normalized Nat monomial. The search
//! sees coefficients, but every bound retains its original proof.
use super::*;
use std::collections::BTreeSet;

#[derive(PartialOrd, Ord, PartialEq, Eq)]
enum Product {
    Square,
    Times(Id),
}

#[derive(Default)]
pub(super) struct Basis {
    // Column zero is the constant. The remaining columns correspond
    // one-to-one to Omega::atoms, in order of first occurrence.
    factors: Vec<Vec<Id>>,
}

impl Basis {
    fn row(
        &mut self,
        p: &mut Polynomial<'_, '_>,
        atoms: &mut Vec<Id>,
        left: Id,
        right: Id,
        required: bool,
    ) -> Result<Option<Vec<i128>>> {
        // terms(l,r) computes r-l. Elimination uses left-right <= 0.
        let terms = match p.terms(right, left) {
            Ok(terms) => terms,
            Err(e) if !required && e.is::<Mismatch>() => return Ok(None),
            Err(e) => return Err(e),
        };
        let mut row = vec![0; 65];
        for (factors, coefficient) in terms {
            let Some((&first, rest)) = factors.split_first() else {
                row[0] = i128::from(coefficient);
                continue;
            };
            let column = if let Some(i) = self.factors.iter().position(|xs| xs == &factors) {
                i + 1
            } else {
                if atoms.len() == 64 {
                    bail!(mismatch("more than 64 monomials"));
                }
                let term = rest
                    .iter()
                    .try_fold(first, |x, &y| p.a.applications(p.mul, &[x, y]))?;
                self.factors.push(factors);
                atoms.push(term);
                atoms.len()
            };
            row[column] = i128::from(coefficient);
        }
        Ok(Some(row))
    }

    pub(super) fn rows(
        &mut self,
        o: &mut Omega<'_, '_, '_>,
        bounds: &[Bound],
    ) -> Result<Vec<Vec<i128>>> {
        if bounds.len() > 128 {
            bail!(mismatch("more than 128 bounds"));
        }
        let mut p = Polynomial::new(o.a, o.poly)?;
        if let Some(signed) = &o.signed {
            p.atoms.clone_from(&signed.projections);
        }
        let mut matrix = Vec::with_capacity(bounds.len());
        for (i, b) in bounds.iter().enumerate() {
            // Keep proof indices aligned when skipping an unrelated
            // non-polynomial premise. Never skip the denied goal.
            let goal = i + 1 == bounds.len();
            let row = self.row(&mut p, &mut o.atoms, b.left, b.right, goal)?;
            matrix.push(row.unwrap_or_else(|| vec![0; 65]));
        }
        Ok(matrix)
    }

    // Rewrite a linear equality l = r under a square or a product already
    // present in the input. This proves l*l = r*r or l*z = r*z.
    // Only the original columns participate, so rewrites cannot cascade.
    fn contexts(&self, row: &[i128], original: usize) -> BTreeSet<Product> {
        let mut contexts = BTreeSet::new();
        let terms = &self.factors[..original];
        for (xs, &coefficient) in terms.iter().zip(&row[1..]) {
            if coefficient == 0 {
                continue;
            }
            let [x] = xs.as_slice() else {
                return BTreeSet::new();
            };
            for product in terms {
                match product.as_slice() {
                    [a, b] if x == a && x == b => contexts.insert(Product::Square),
                    [a, b] if x == a => contexts.insert(Product::Times(*b)),
                    [a, b] if x == b => contexts.insert(Product::Times(*a)),
                    _ => continue,
                };
            }
        }
        contexts
    }

    pub(super) fn rewrite_products(
        &mut self,
        o: &mut Omega<'_, '_, '_>,
        bounds: &mut Vec<Bound>,
        matrix: &mut Vec<Vec<i128>>,
    ) -> Result<bool> {
        let mut p = Polynomial::new(o.a, o.poly)?;
        if let Some(signed) = &o.signed {
            p.atoms.clone_from(&signed.projections);
        }
        let original = self.factors.len();
        let start = bounds.len();
        let mut attempts = 0;
        for &(i, h) in &o.equations {
            let Bound {
                left: l, right: r, ..
            } = bounds[i];
            for context in self.contexts(&matrix[i], original) {
                // Add at most 16 derived equalities in a single retry.
                if attempts == 16 || bounds.len() + 2 > 128 {
                    return Ok(bounds.len() > start);
                }
                attempts += 1;
                let (x, y, hx) = match context {
                    Product::Square => (l, r, h),
                    Product::Times(z) => (z, z, p.a.applications(p.refl, &[z])?),
                };
                let left = p.a.applications(p.mul, &[l, x])?;
                let right = p.a.applications(p.mul, &[r, y])?;
                let Some(row) = self.row(&mut p, &mut o.atoms, left, right, false)? else {
                    continue;
                };
                let refl = p.a.applications(p.refl, &[right])?;
                let eq =
                    p.a.applications(p.eval_mul, &[l, x, r, y, right, h, hx, refl])?;
                let proof = p.a.applications(o.r.nat_le, &[left, right, eq])?;
                bounds.push(Bound { left, right, proof });
                let proof = p.a.applications(o.r.nat_ge, &[left, right, eq])?;
                bounds.push(Bound {
                    left: right,
                    right: left,
                    proof,
                });
                matrix.push(row.clone());
                matrix.push(row.into_iter().map(|c| -c).collect());
            }
        }
        Ok(bounds.len() > start)
    }
}
