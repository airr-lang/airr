//! Maximize <C,X> with X PSD and three fixed diagonal entries.
//! Both C and the free part of X are ordered (12,13,23). C has zero
//! diagonal, so the three dual variables form the diagonal of S.
use crate::{Backend, backends::Proposal, lp::gcd, matrix};
use std::io;
mod proof;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Correlation {
    pub diagonal: [i64; 3],
    pub edges: [i64; 3],
}

type Matrix = matrix::Factored<6, 4>;

#[derive(Debug, PartialEq)]
pub(crate) struct Certificate {
    slack: Matrix,
    primal: Option<Matrix>,
}

impl Certificate {
    pub fn attained(&self) -> bool {
        self.primal.is_some()
    }

    fn goals(&self) -> &'static [&'static str] {
        const GOALS: &[&str] = &[
            "corr_dual",
            "corr_upper",
            "corr_slack",
            "corr_primal",
            "corr_lower",
            "corr_trace",
            "corr_value",
        ];
        if self.attained() { GOALS } else { &GOALS[..3] }
    }
}

fn dot(x: [i64; 3], y: &[i64]) -> i64 {
    x[0] * y[0] + x[1] * y[1] + x[2] * y[2]
}

impl Correlation {
    pub fn parse(data: &[i64]) -> io::Result<Self> {
        let &[
            x @ 1..=16,
            y @ 1..=16,
            z @ 1..=16,
            a @ -8..=8,
            b @ -8..=8,
            c @ -8..=8,
        ] = data
        else {
            return Err(io::Error::other(
                "expected three diagonal entries in 1..=16 and three costs in -8..=8",
            ));
        };
        Ok(Self {
            diagonal: [x, y, z],
            edges: [a, b, c],
        })
    }

    pub fn candidate(self, backend: &Backend) -> io::Result<Option<Proposal>> {
        let [a, b, c] = self.edges;
        let cost = [0, 0, 0, a, b, c];
        let rows = std::array::from_fn::<_, 3, _>(|i| matrix::Row {
            a: std::array::from_fn(|j| i64::from(i == j)),
            rhs: self.diagonal[i],
            sense: matrix::Sense::Eq,
        });
        Ok(matrix::candidate(backend, 3, &cost, &rows)?.and_then(matrix::Estimate::into_point))
    }

    pub fn recover(self, values: &[f64]) -> Option<Certificate> {
        // X, equality multipliers, S. Bound all conversions before rounding.
        if values.len() != 15 || values.iter().any(|v| !(-256.0..=256.0).contains(v)) {
            return None;
        }
        let mut best: Option<Matrix> = None;
        for k in 1..=128 {
            let at = |i: usize| (values[i] * k as f64).round() as i64;
            let diagonal = [at(6), at(7), at(8)];
            let cross = self.edges.map(|e| -e * k);
            if diagonal != [at(9), at(10), at(11)] || cross != [at(12), at(13), at(14)] {
                continue;
            }
            // Round individual diagonals upwards if the nearest matrix
            // has no exact PSD factorization. Never alter a cross entry.
            let [a, b, c] = cross;
            for bump in 0..8 {
                let [p, q, s] = std::array::from_fn(|i| diagonal[i] + ((bump >> i) & 1));
                let objective = dot(self.diagonal, &[p, q, s]);
                if best.as_ref().is_some_and(|old| {
                    objective * old.denominator >= dot(self.diagonal, &old.entries) * k
                }) {
                    continue;
                }
                // Reject impossible pivots before allocating the LDL proof.
                // |entries| <= 256*128+1, so even the cubic terms fit i64.
                if p < 0
                    || q < 0
                    || s < 0
                    || p * q < a * a
                    || p * s < b * b
                    || q * s < c * c
                    || p * q * s + 2 * a * b * c < p * c * c + q * b * b + s * a * a
                    || gcd(gcd(k, p), gcd(q, s)) != 1
                {
                    continue;
                }
                let Some(slack) = Matrix::factor(k, [p, q, s, a, b, c]) else {
                    continue;
                };
                if slack.rows.len() < 3
                    && let Some(primal) = self.attained(values, k, objective)
                {
                    return Some(Certificate {
                        slack,
                        primal: Some(primal),
                    });
                }
                best = Some(slack);
            }
        }
        Some(Certificate {
            slack: best?,
            primal: None,
        })
    }

    fn attained(self, values: &[f64], k: i64, objective: i64) -> Option<Matrix> {
        // A zero gap implies 2*k divides objective*r.
        let step = 2 * k / gcd(2 * k, objective);
        for r in (step..=4096).step_by(step as usize) {
            let at = |i: usize| (values[i] * r as f64).round() as i64;
            let [x, y, z] = self.diagonal.map(|d| d * r);
            let edges = [at(3), at(4), at(5)];
            if [at(0), at(1), at(2)] != [x, y, z]
                || 2 * k * dot(self.edges, &edges) != objective * r
            {
                continue;
            }
            let [a, b, c] = edges;
            if let Some(matrix) = Matrix::factor(r, [x, y, z, a, b, c]) {
                return Some(matrix);
            }
        }
        None
    }

    pub fn checked(
        self,
        backend: &Backend,
        airr: &std::path::Path,
    ) -> io::Result<(Certificate, String)> {
        let cert = self
            .candidate(backend)?
            .and_then(|v| self.recover(&v.values))
            .ok_or_else(|| io::Error::other("no exact 3x3 SDP dual certificate recovered"))?;
        let source = cert.source(self);
        crate::check_goals(airr, cert.goals(), &source)?;
        Ok((cert, source))
    }

    pub fn prove(self, backend: &Backend, airr: &std::path::Path, emit: bool) -> io::Result<()> {
        let (cert, source) = self.checked(backend, airr)?;
        if emit {
            print!("{source}");
            return Ok(());
        }
        let [n, d] = cert.value(self);
        if let Some(matrix) = cert.primal {
            println!("verified maximum {n}/{d}, X = {matrix}");
        } else {
            println!("verified upper bound {n}/{d}");
        }
        println!("dual slack S = {}", cert.slack);
        Ok(())
    }
}
