//! Export the same signed polynomial as SOS, with telescope positions
//! translated to the original order of Nat variables. No arena IDs escape.
use super::*;
use airr_host_std::proof_search::SparsePolynomials;
use std::collections::BTreeMap;

impl Attempt<'_> {
    pub(in super::super) fn sparse_rows(
        &mut self,
        slots: &[Id],
        hypotheses: &[(Id, Id)],
        rules: &[&str],
    ) -> Result<SparsePolynomials> {
        let &(_, target) = self.goals.last().context("missing proof goal")?;
        let mut variables = BTreeMap::new();
        for (i, &id) in slots.iter().enumerate() {
            self.tick()?;
            if self.same_leaf(self.telescope[i].1, self.nat) {
                let index = u32::try_from(variables.len())?;
                ensure!(
                    index < SparsePolynomials::MAX_VARIABLES,
                    "too many polynomial variables"
                );
                variables.insert(id, index);
            }
        }
        let mut normalizer = Polynomial::new(self, rules)?;
        let mut rows = vec![];
        let mut count = 0;
        for (i, ty) in std::iter::once(target)
            .chain(hypotheses.iter().map(|x| x.0))
            .enumerate()
        {
            let Some((left, right, strict)) = normalizer.a.nat_inequality(ty)? else {
                if i == 0 {
                    bail!(mismatch("expected a polynomial Nat inequality"));
                }
                continue;
            };
            ensure!(
                rows.len() < SparsePolynomials::MAX_ROWS,
                "too many polynomial rows"
            );
            let mut row = BTreeMap::new();
            let terms = normalizer.terms(left, right).map_err(|error| {
                if error.is::<Mismatch>() {
                    anyhow::Error::new(Mismatch(format!("polynomial row {}: {error}", rows.len())))
                } else {
                    error
                }
            })?;
            for (monomial, coefficient) in terms {
                normalizer.a.tick()?;
                let mut factors = monomial
                    .iter()
                    .map(|x| {
                        variables
                            .get(x)
                            .copied()
                            .context("unbound polynomial variable")
                    })
                    .collect::<Result<Vec<_>>>()?;
                factors.sort_unstable();
                ensure!(
                    row.insert(factors, coefficient).is_none(),
                    "duplicate polynomial monomial"
                );
            }
            if strict {
                let constant = row.entry(vec![]).or_default();
                *constant -= 1;
                if *constant == 0 {
                    row.remove(&vec![]);
                }
            }
            count += row.len();
            ensure!(
                count <= SparsePolynomials::MAX_TERMS,
                "too many polynomial terms"
            );
            rows.push(row);
        }
        Ok(SparsePolynomials {
            variables: variables.len() as u32,
            rows,
        })
    }
}
