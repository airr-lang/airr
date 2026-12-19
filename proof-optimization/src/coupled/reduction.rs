//! LP facial reduction. First try zero diagonals, then kernel directions.
//! Each accepted combination removes a dimension or refutes feasibility.
use super::{
    Coupled, Entries, Row, gcd, inner,
    kernel::{BASIC, COUNT, Kernel, Vector, directions, outer},
    matrix::indices,
};
use crate::{backends::LpCandidate, lp::Problem};
use std::io;

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum KernelSearch {
    Staged,
    Full,
    PairedFirst,
}

#[derive(Debug, PartialEq)]
pub(crate) struct Reduction {
    pub(super) proof: Elimination,
    pub(super) approach: Option<Approach>,
}

#[derive(Debug, PartialEq)]
pub(super) enum Elimination {
    Diagonal {
        zeros: Vec<(usize, Vec<i64>)>,
        conflict: Vec<i64>,
    },
    Kernel(Kernel),
}

// X = (v a + t b)(v a + t b)^T / (k t), t = scale (n+1).
// The residual in each original row is at most 1/(n+1).
#[derive(Debug, PartialEq)]
pub(super) struct Approach {
    pub a: Vector,
    pub b: Vector,
    pub v: i64,
    pub k: i64,
    pub scale: i64,
}

impl Reduction {
    pub(super) fn goals(&self) -> &'static [&'static str] {
        if self.approach.is_some() {
            &["trace4_reduced", "trace4_approach"]
        } else {
            &["trace4_reduced"]
        }
    }

    pub(crate) fn weak(&self) -> bool {
        self.approach.is_some()
    }
}

impl Row<Entries> {
    // One column per permitted sign of the multiplier. Requiring both
    // signs of every free entry to be <= 0 forces its coefficient to vanish.
    fn column(&self, removed: &[bool; 4], sign: i64) -> [i64; 18] {
        let mut col = [0; 18];
        col[0] = sign * self.rhs;
        for (h, (i, j)) in indices(4).enumerate() {
            if !removed[i] && !removed[j] {
                col[1 + h] = -sign * self.a[h];
                if i != j {
                    col[1 + h] *= 2;
                    col[7 + h] = -col[1 + h];
                }
            }
        }
        // Exclude the all-zero combination even when some rows vanish.
        col[17] = col[0] + col[1..=4].iter().sum::<i64>();
        col
    }
}

impl Coupled {
    pub(crate) fn reduce_with(
        &self,
        solve: impl FnMut(&Problem<'_>) -> LpCandidate,
    ) -> io::Result<Option<Reduction>> {
        self.reduce(KernelSearch::Staged, solve)
    }

    pub(crate) fn reduce(
        &self,
        search: KernelSearch,
        mut solve: impl FnMut(&Problem<'_>) -> LpCandidate,
    ) -> io::Result<Option<Reduction>> {
        if self.rows.is_empty() || self.rows.len() > (i32::MAX as usize - 32 - COUNT) / 2 {
            return Ok(None);
        }
        let mut proof = self.diagonal(&mut solve)?;
        let single = self.extracted();
        let mut vectors = Vec::from(directions());
        vectors.extend_from_slice(&single);
        let mut approach = None;
        // Preserve the smaller LP and the original witness order. A
        // missing approximation alone can also justify trying new pairs.
        for paired in [false, true] {
            if paired {
                let extra = self.paired(&single);
                if extra.is_empty() && search != KernelSearch::PairedFirst {
                    break;
                }
                vectors.extend(extra);
            } else if search == KernelSearch::PairedFirst {
                continue;
            }
            // Two signs per input or kernel equation and one column per square.
            if 2 * self.rows.len() + 32 + vectors.len() > i32::MAX as usize {
                break;
            }
            if proof.is_none() && search != KernelSearch::Full {
                let mut compact = Vec::from(&vectors[..BASIC]);
                compact.extend_from_slice(&vectors[COUNT..]);
                proof = self.kernel(&compact, &mut solve)?.map(Elimination::Kernel);
            }
            if proof.is_none() {
                proof = self.kernel(&vectors, &mut solve)?.map(Elimination::Kernel);
            }
            if proof.is_some() {
                approach = self.approach(&vectors);
                if approach.is_some() {
                    break;
                }
            }
        }
        Ok(proof.map(|proof| Reduction { proof, approach }))
    }

    fn diagonal(
        &self,
        solve: &mut impl FnMut(&Problem<'_>) -> LpCandidate,
    ) -> io::Result<Option<Elimination>> {
        let mut goal = [0; 18];
        goal[17] = -1;
        let mut removed = [false; 4];
        let mut zeros = vec![];
        loop {
            let mut columns = vec![];
            let mut signs = vec![];
            for (i, row) in self.rows.iter().enumerate() {
                for sign in [1, -1].into_iter().filter(|&s| row.permits(s)) {
                    columns.push(row.column(&removed, sign));
                    signs.push((i, sign));
                }
            }
            let lp = Problem {
                goal: &goal,
                columns: columns.iter().map(|col| col.as_slice()).collect(),
            };
            let Some(proposal) = solve(&lp).map_err(io::Error::other)? else {
                return Ok(None);
            };
            let Some(weights) = lp.certificate(proposal) else {
                return Ok(None);
            };
            let mut y = vec![0; self.rows.len()];
            for ((i, sign), w) in signs.into_iter().zip(&weights[1..]) {
                y[i] += sign * w;
            }
            // Recompute the combination from the input. No solver residual
            // or tolerance determines whether a row can be removed.
            let g = y.iter().fold(0, |g, v| gcd(g, v.abs()));
            if g > 1 {
                y.iter_mut().for_each(|v| *v /= g);
            }
            let sum = self.slack(0, &y);
            let rhs = self.objective(&y);
            if rhs > 0
                || indices(4)
                    .zip(sum)
                    .any(|((i, j), a)| !removed[i] && !removed[j] && (a < 0 || (i != j && a != 0)))
            {
                return Ok(None);
            }
            if rhs < 0 {
                return Ok(Some(Elimination::Diagonal { zeros, conflict: y }));
            }
            let Some(i) = (0..4).find(|&i| !removed[i] && sum[i] > 0) else {
                return Ok(None);
            };
            removed[i] = true;
            zeros.push((i, y));
        }
    }

    // Prefer the simpler witnesses even if the contradiction needed
    // extra directions. Try each ordered pair at most once.
    fn approach(&self, vectors: &[Vector]) -> Option<Approach> {
        let axes = indices(4).skip(4).flat_map(|(i, j)| [(i, j), (j, i)]);
        let pairs = |from, end| {
            (0..end).flat_map(move |i| {
                (0..end).filter_map(move |j| (i != j && (i >= from || j >= from)).then_some((i, j)))
            })
        };
        // The homogeneous test depends only on b, not on the fixed term.
        let mut homogeneous = vec![None; vectors.len()];
        for (i, j) in axes
            .chain(pairs(4, BASIC))
            .chain(pairs(BASIC, COUNT))
            .chain(pairs(COUNT, vectors.len()))
        {
            let (a, b) = (vectors[i], vectors[j]);
            if !*homogeneous[j].get_or_insert_with(|| self.satisfies(&outer(b), 0)) {
                continue;
            }
            // The terms of order t impose linear constraints on v/k.
            // Of the bounds excluding zero, try the furthest endpoint.
            let cross = cross(a, b);
            let (mut v, mut k) = (0_i64, 1_i64);
            for row in &self.rows {
                if !row.accepts(row.residual(&[0; 10], 1)) {
                    let c = inner(&row.a, &cross);
                    if c != 0 && row.rhs.abs() * k > v.abs() * c.abs() {
                        let g = gcd(row.rhs.abs(), c.abs());
                        v = row.rhs * c.signum() / g;
                        k = c.abs() / g;
                    }
                }
            }
            if v == 0 || !self.satisfies(&cross.map(|c| v * c), k) {
                continue;
            }
            let start = outer(a);
            let error = self
                .rows
                .iter()
                .map(|row| inner(&row.a, &start).abs() * v * v)
                .max()?;
            // If two components overlap, fix the sign of v*a_i+t*b_i
            // for every n >= 0. No truncated natural subtraction is needed.
            let mut scale = ((error + k - 1) / k).max(1);
            for (&fixed, &growing) in a.iter().zip(&b) {
                if v * fixed * growing < 0 {
                    scale = scale.max(((v * fixed).abs() + growing.abs() - 1) / growing.abs());
                }
            }
            return Some(Approach { a, b, v, k, scale });
        }
        None
    }
}

pub(super) fn cross(a: Vector, b: Vector) -> Entries {
    let mut result = [0; 10];
    for (x, (i, j)) in result.iter_mut().zip(indices(4)) {
        *x = a[i] * b[j] + a[j] * b[i];
    }
    result
}
