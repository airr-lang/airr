//! Recover only the free parameters. Coefficient matching then determines
//! the entire Gram matrix without independently rounding entries of the cone.
use super::{Backend, Quadratic, gcd};
use crate::backends::Proposal;
use std::io;

const LIMIT: i64 = 4096;

impl Quadratic {
    /// One weight and R-1 coordinates per row. The polynomial encoding
    /// counts the two copies of each off-diagonal matrix entry.
    pub(crate) fn factor_matrix<const R: usize>(entries: &[i64]) -> Option<(i64, Vec<[i64; R]>)> {
        let (scale, data) = Self::factor_packed(R - 1, entries)?;
        let (rows, []) = data.as_chunks::<R>() else {
            return None;
        };
        Some((scale, rows.to_vec()))
    }

    pub(crate) fn factor_packed(n: usize, entries: &[i64]) -> Option<(i64, Vec<i64>)> {
        if !(1..=9).contains(&n) || entries.len() != n * (n + 1) / 2 {
            return None;
        }
        let mut data = vec![n as i64, 0];
        data.extend_from_slice(&entries[..n]);
        for v in &entries[n..] {
            data.push(v.checked_mul(2)?);
        }
        let polynomial = Self::parse(&data).ok()?;
        let terms = polynomial.ldl(1, &[])?;
        let [-2, scale, data @ ..] = terms.as_slice() else {
            return None;
        };
        Some((*scale, data.to_vec()))
    }

    pub(super) fn sdp(&self, backend: &Backend) -> io::Result<Vec<i64>> {
        Ok(self
            .sdp_candidate(backend)?
            .and_then(|v| self.recover_gram(&v.values))
            .unwrap_or_default())
    }

    pub(crate) fn sdp_candidate(&self, backend: &Backend) -> io::Result<Option<Proposal>> {
        let solve = backend.sdp.ok_or_else(|| {
            io::Error::other(format!("{} has no SDP backend in this build", backend.name))
        })?;
        solve(self).map_err(io::Error::other)
    }

    pub(crate) fn recover_gram(&self, candidate: &[f64]) -> Option<Vec<i64>> {
        let n = self.diagonal.len();
        if candidate.len() != n + self.premises.len() || candidate.iter().any(|v| !v.is_finite()) {
            return None;
        }
        let parameters = if self.quartic {
            &candidate[1..2]
        } else {
            &candidate[n..]
        };
        let mut weights = vec![0; parameters.len()];
        let max_denominator = if weights.is_empty() { 1 } else { LIMIT };
        for d in 1..=max_denominator {
            for (w, &v) in weights.iter_mut().zip(parameters) {
                let rounded = (v * d as f64).round();
                if !(0.0..=LIMIT as f64).contains(&rounded) {
                    return None;
                }
                *w = rounded as i64;
            }
            if weights.iter().copied().fold(d, gcd) == 1
                && let Some(result) = self.ldl(d, &weights)
            {
                return Some(result);
            }
        }
        None
    }

    // At every pivot a is twice the upper triangle of the scaled residual.
    // If the row is g*u, taking g/(2*u[k]) times the square (u.v)^2
    // eliminates that row. Clear this denominator across the whole proof.
    fn ldl(&self, d: i64, weights: &[i64]) -> Option<Vec<i64>> {
        let n = self.diagonal.len();
        let mut a = [[0_i64; 10]; 10];
        for (i, &v) in self.diagonal.iter().enumerate() {
            let used: i64 = self
                .premises
                .iter()
                .zip(weights)
                .map(|(p, w)| p[i] * w)
                .sum();
            a[i][i] = 2 * (d * v - used);
        }
        for pair in &self.pairs {
            a[pair.i][pair.j] = pair.residual(d, weights);
        }
        if self.quartic {
            // In the basis (x²,xy,y²), both (xy)² and x²*y² contribute
            // to c_2. The parameter t = Q_11 is not a premise multiplier.
            let t = weights[0];
            a[1][1] = 2 * t;
            a[0][2] -= t;
        }

        // A negative tag distinguishes these signed forms from the compact
        // pair format, which always starts with a positive denominator.
        let mut cert = vec![-2, d];
        cert.extend(&weights[..self.premises.len()]);
        let start = cert.len();
        for k in 0..n {
            let row = &a[k][k..n];
            if row.iter().all(|&x| x == 0) {
                continue;
            }
            if row[0] <= 0 {
                return None;
            }
            let g = row.iter().fold(0, |acc, x| gcd(acc, x.abs()));
            let mut u = [0; 10];
            for j in k..n {
                u[j] = a[k][j] / g;
                if u[j].abs() > 64 {
                    return None;
                }
            }
            let common = gcd(g, 2 * u[k]);
            let (scale, w) = (2 * u[k] / common, g / common);
            if w > LIMIT {
                return None;
            }
            let (header, squares) = cert.split_at_mut(start);
            for v in header[1..]
                .iter_mut()
                .chain(squares.iter_mut().step_by(n + 1))
            {
                *v *= scale;
                if *v > LIMIT {
                    return None;
                }
            }
            cert.push(w);
            cert.extend(&u[..n]);

            // After rescaling, d and every weight remain <= 4096. With
            // 64 columns of size <= 4*10^9 and 10 squares this fits in i64.
            for i in k + 1..n {
                for j in i..n {
                    a[i][j] = scale * a[i][j] - 2 * w * u[i] * u[j];
                }
            }
        }
        Some(cert)
    }
}
