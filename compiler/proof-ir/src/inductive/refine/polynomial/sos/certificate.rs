//! Both wire formats reduce to bounded, signed linear forms. Check their
//! outer products against every coefficient of the original polynomial.
use super::*;

pub(super) struct Square {
    pub weight: i64,
    pub factors: Vec<i64>,
}

pub(super) struct Verified {
    pub d: i64,
    pub slack: Vec<i64>,
    pub squares: Vec<Square>,
}

impl Quadratic {
    pub(super) fn verify(&self, cert: &[i64], premises: &mut [Premise]) -> Result<Verified> {
        let dense = cert.starts_with(&[-2]);
        let Some((&d, mut blocks)) = cert[usize::from(dense)..].split_first() else {
            bail!(mismatch("square search found no certificate"));
        };
        if self.quartic && !dense {
            bail!(mismatch("expected a dense quartic certificate"));
        }
        if !(1..=4096).contains(&d) {
            bail!(mismatch(
                "expected a positive square denominator at most 4096"
            ));
        }
        // Up to 64 premise products with coefficients <= 4*10^9, 45
        // bounded squares, d and weights <= 4096. All fit in i64.
        let mut residual = self.coefficients.clone();
        for c in residual.iter_mut().flatten() {
            *c *= d;
        }
        for premise in premises {
            let Some((&weight, rest)) = blocks.split_first() else {
                bail!(mismatch("missing square premise weight"));
            };
            if !(0..=4096).contains(&weight) {
                bail!(mismatch(
                    "expected a nonnegative square premise weight at most 4096"
                ));
            }
            premise.weight = weight;
            for &(i, j, c) in &premise.entries {
                residual[i][j] -= weight * c;
            }
            blocks = rest;
        }
        let n = self.basis.len();
        let squares = if dense {
            dense_squares(n, blocks)?
        } else {
            Self::pair_squares(&residual, blocks)?
        };
        for Square { weight, factors } in &squares {
            for (i, &u) in factors.iter().enumerate() {
                residual[i][i] -= weight * u * u;
                for (j, &v) in factors.iter().enumerate().skip(i + 1) {
                    residual[i][j] -= 2 * weight * u * v;
                }
            }
        }
        if self.quartic {
            // In (x²,xy,y²), both the middle diagonal and the outer
            // cross term contribute to x²y². Check the original sum.
            residual[0][2] += residual[1][1];
            residual[1][1] = 0;
        }
        let mut slack = Vec::with_capacity(n);
        for (i, row) in residual.iter().enumerate() {
            if row[i + 1..].iter().any(|&v| v != 0) {
                bail!(mismatch("square cross coefficient mismatch"));
            }
            // Pair certificates leave unused diagonal terms implicit. A
            // dense decomposition must account for the entire matrix.
            if row[i] < 0 || (dense && row[i] != 0) {
                bail!(mismatch("square decomposition does not match the diagonal"));
            }
            slack.push(row[i]);
        }
        Ok(Verified { d, slack, squares })
    }

    // The compact format includes one triple per nonzero cross term.
    // Its sign follows from the original goal minus the premise products.
    fn pair_squares(residual: &[Vec<i64>], mut blocks: &[i64]) -> Result<Vec<Square>> {
        let mut result = vec![];
        for (i, row) in residual.iter().enumerate() {
            for (j, &c) in row.iter().enumerate().skip(i + 1) {
                if c == 0 {
                    continue;
                }
                let &[w @ 1..=4096, u @ 1..=64, v @ 1..=64, ref rest @ ..] = blocks else {
                    bail!(mismatch(
                        "expected bounded positive square weights and factors"
                    ));
                };
                let mut factors = vec![0; row.len()];
                factors[i] = u;
                factors[j] = v * c.signum();
                result.push(Square { weight: w, factors });
                blocks = rest;
            }
        }
        if !blocks.is_empty() {
            bail!(mismatch("square decomposition does not match the diagonal"));
        }
        Ok(result)
    }
}

fn dense_squares(n: usize, blocks: &[i64]) -> Result<Vec<Square>> {
    if blocks.len() > n * (n + 1) || !blocks.len().is_multiple_of(n + 1) {
        bail!(mismatch("invalid dense square dimensions"));
    }
    blocks
        .chunks_exact(n + 1)
        .map(|row| {
            let weight = row[0];
            let factors = &row[1..];
            if !(1..=4096).contains(&weight)
                || factors.iter().any(|c| !(-64..=64).contains(c))
                || factors.iter().all(|&c| c == 0)
            {
                bail!(mismatch(
                    "expected a positive weight and bounded nonzero square form"
                ));
            }
            Ok(Square {
                weight,
                factors: factors.to_vec(),
            })
        })
        .collect()
}
