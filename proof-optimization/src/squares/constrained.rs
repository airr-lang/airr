//! A premise can add or cancel a mixed term. Only the exact residual
//! determines which pairs need a square and which sign they have.
use super::{Backend, Pair, Problem, Quadratic, gcd};
use std::io;

impl Pair {
    pub(super) fn residual(&self, d: i64, weights: &[i64]) -> i64 {
        d * self.cross
            - self
                .shifts
                .iter()
                .map(|&(k, c)| c * weights[k])
                .sum::<i64>()
    }
}

impl Quadratic {
    pub fn constrained(data: &[i64]) -> io::Result<Self> {
        let invalid = || io::Error::other("invalid constrained square coefficients");
        let &[n @ 1..=10, m @ 1..=64, ref data @ ..] = data else {
            return Err(invalid());
        };
        let n = n as usize;
        let mut input = data.iter().copied();
        let mut matrices = vec![];
        for _ in 0..=m {
            let len = input
                .next()
                .filter(|v| (0..=55).contains(v))
                .ok_or_else(invalid)?;
            let mut a = [[0_i64; 10]; 10];
            for _ in 0..len {
                let entry = input.next().ok_or_else(invalid)?;
                let c = entry.div_euclid(128);
                let pos = entry.rem_euclid(128) as usize;
                let (i, j) = (pos / 10, pos % 10);
                if i > j || j >= n || c == 0 || c.abs() > 4_000_000_000 || a[i][j] != 0 {
                    return Err(invalid());
                }
                a[i][j] = c;
            }
            matrices.push(a);
        }
        if input.next().is_some() {
            return Err(invalid());
        }
        let (goal, matrices) = matrices.split_first().unwrap();
        let diagonal = |a: &[[i64; 10]; 10]| (0..n).map(|i| a[i][i]).collect();
        let mut pairs = vec![];
        for (i, row) in goal.iter().enumerate().take(n) {
            for (j, &cross) in row.iter().enumerate().take(n).skip(i + 1) {
                let shifts: Vec<_> = matrices
                    .iter()
                    .enumerate()
                    .filter_map(|(k, a)| (a[i][j] != 0).then_some((k, a[i][j])))
                    .collect();
                if cross != 0 || !shifts.is_empty() {
                    pairs.push(Pair {
                        i,
                        j,
                        cross,
                        shifts,
                    });
                }
            }
        }
        Ok(Self {
            diagonal: diagonal(goal),
            premises: matrices.iter().map(diagonal).collect(),
            pairs,
            quartic: false,
        })
    }

    // Include both signs of (v_i +/- v_j)^2. The LP fixes the difference
    // of their weights. Cancelling their common part returns diagonal slack.
    pub(super) fn constrained_dsos(&self, backend: &Backend) -> io::Result<Option<Vec<i64>>> {
        let n = self.diagonal.len();
        let width = n + 2 * self.pairs.len();
        let mut goal = self.diagonal.clone();
        let mut cols = self.premises.clone();
        for col in &mut cols {
            col.resize(width, 0);
        }
        for pair in &self.pairs {
            let k = goal.len();
            goal.extend([pair.cross, -pair.cross]);
            for &(i, c) in &pair.shifts {
                cols[i][k] = c;
                cols[i][k + 1] = -c;
            }
            for c in [2, -2] {
                let mut col = vec![0; width];
                col[pair.i] = 1;
                col[pair.j] = 1;
                col[k] = c;
                col[k + 1] = -c;
                cols.push(col);
            }
        }
        let p = Problem {
            goal: &goal,
            columns: cols.iter().map(Vec::as_slice).collect(),
        };
        let weights = p.search(backend)?;
        if weights.is_empty() {
            return Ok(None);
        }
        let (premises, signs) = weights.split_at(1 + self.premises.len());
        let mut cert = premises.to_vec();
        for pair in signs.as_chunks::<2>().0 {
            let w = (pair[0] - pair[1]).abs();
            if w > 0 {
                cert.extend([w, 1, 1]);
            }
        }
        Ok(Some(cert))
    }

    // Recover the premise weights first. Remove exactly cancelled pairs
    // before recovering the ratios of the remaining cone allocations.
    pub(super) fn recover_constrained(&self, blocks: &[f64], proposal: &[f64]) -> Option<Vec<i64>> {
        let mut weights = vec![0; proposal.len()];
        for d in 1..=4096 {
            for (w, &v) in weights.iter_mut().zip(proposal) {
                let rounded = (v * d as f64).round();
                if !(0.0..=4096.).contains(&rounded) {
                    return None;
                }
                *w = rounded as i64;
            }
            if weights.iter().copied().fold(d, gcd) != 1 {
                continue;
            }
            let mut diagonal = self.diagonal.clone();
            for (i, c) in diagonal.iter_mut().enumerate() {
                *c = d * *c
                    - self
                        .premises
                        .iter()
                        .zip(&weights)
                        .map(|(p, w)| p[i] * w)
                        .sum::<i64>();
            }
            if diagonal.iter().any(|&v| v < 0) {
                continue;
            }
            let mut pairs = vec![];
            let mut allocations = vec![];
            for (p, block) in self.pairs.iter().zip(blocks.as_chunks::<2>().0) {
                let cross = p.residual(d, &weights);
                if cross != 0 {
                    pairs.push(Pair {
                        i: p.i,
                        j: p.j,
                        cross,
                        shifts: vec![],
                    });
                    allocations.extend(block);
                }
            }
            let residual = Self {
                diagonal,
                pairs,
                premises: vec![],
                quartic: false,
            };
            let squares = if residual.pairs.is_empty() {
                vec![1]
            } else if let Some(result) = residual.recover(&allocations) {
                result
            } else {
                continue;
            };
            let scale = squares[0];
            if scale * d > 4096 || weights.iter().any(|w| scale * w > 4096) {
                continue;
            }
            let mut cert = vec![scale * d];
            cert.extend(weights.iter().map(|w| scale * w));
            cert.extend(&squares[1..]);
            return Some(cert);
        }
        None
    }
}
