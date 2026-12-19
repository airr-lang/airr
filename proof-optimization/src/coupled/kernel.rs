//! LP facial reduction in the original coordinates. Combine input rows
//! and already proved equations (Xv)_q = 0 into a sum of PSD tests.
use super::{Coupled, Entries, gcd, matrix::indices};
use crate::{backends::LpCandidate, lp::Problem};
use std::io;

pub(super) type Vector = [i64; 4];

#[derive(Debug, PartialEq)]
pub(super) struct Kernel {
    pub steps: Vec<(Vector, Combination)>,
    pub conflict: Combination,
}

#[derive(Debug, PartialEq)]
pub(super) struct Combination {
    pub rows: Vec<i64>,
    pub relations: Vec<Vector>,
    pub squares: Vec<(Vector, i64)>,
}

// v and -v give the same PSD test. Normalize the first nonzero
// component to be positive and keep the original small LP as a prefix.
pub(super) const BASIC: usize = 4 + 6 * 2;
pub(super) const COUNT: usize = BASIC + 6 * 4 + 4 * 4;

pub(super) fn directions() -> [Vector; COUNT] {
    let mut vectors = [[0; 4]; COUNT];
    for (i, v) in vectors[..4].iter_mut().enumerate() {
        v[i] = 1;
    }
    let mut next = 4;
    for (a, b) in [(1, 1), (1, 2), (2, 1)] {
        for (i, j) in indices(4).skip(4) {
            for sign in [1, -1] {
                vectors[next][i] = a;
                vectors[next][j] = sign * b;
                next += 1;
            }
        }
    }
    for [i, j, k] in [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]] {
        for (s, t) in [(1, 1), (1, -1), (-1, 1), (-1, -1)] {
            vectors[next][i] = 1;
            vectors[next][j] = s;
            vectors[next][k] = t;
            next += 1;
        }
    }
    debug_assert_eq!(next, COUNT);
    vectors
}

pub(super) fn outer(v: Vector) -> Entries {
    let mut a = [0; 10];
    for (x, (i, j)) in a.iter_mut().zip(indices(4)) {
        *x = v[i] * v[j];
    }
    a
}

// A rank-one symmetric integer matrix is s vvᵀ for a primitive v
// and a nonzero integer s. In particular |v_i|² <= |A_ii|.
// Use the original entries here, before doubling the off-diagonal terms.
pub(super) fn rank_one(a: Entries) -> Option<Vector> {
    let p = a[..4].iter().position(|&x| x != 0)?;
    let mut column = [0; 4];
    for (x, (i, j)) in a.into_iter().zip(indices(4)) {
        if i == p {
            column[j] = x;
        } else if j == p {
            column[i] = x;
        }
    }
    if a.into_iter()
        .zip(indices(4))
        .any(|(x, (i, j))| a[p] * x != column[i] * column[j])
    {
        return None;
    }
    // Earlier diagonal zeros imply earlier column zeros. This sign
    // convention also handles negative multiples of the same matrix.
    let divisor = a[p].signum() * column.iter().fold(0, |g, x| gcd(g, x.abs()));
    Some(column.map(|x| x / divisor))
}

// Coefficients of the ten distinct entries, including the factor of two
// for a trace product but only one copy for a component of Xv.
pub(super) fn trace(mut a: Entries) -> Entries {
    for h in &mut a[4..] {
        *h *= 2;
    }
    a
}

pub(super) fn component(v: Vector, q: usize) -> Entries {
    let mut a = [0; 10];
    for (x, (i, j)) in a.iter_mut().zip(indices(4)) {
        if i == q {
            *x = v[j];
        } else if j == q {
            *x = v[i];
        }
    }
    a
}

// Keep a separate integer echelon basis for the progress check. Never
// change the original vectors used by the proof or the LP equations.
fn residual(mut v: Vector, basis: &[(usize, Vector)]) -> Vector {
    // Paired rows have |A_ii| <= 5*64, so each entry starts at most
    // 17 in magnitude. Three iterations of 2*b² stay below 10^12.
    if basis.len() == 4 {
        return [0; 4];
    }
    for &(i, row) in basis {
        v = std::array::from_fn(|j| row[i] * v[j] - v[i] * row[j]);
    }
    v
}

// Bound b.y by zero, enforce ten exact coefficient equalities, and
// require sum(weights) - b.y >= 1 to rule out the trivial solution.
fn column(a: Entries, rhs: i64, sign: i64, square: bool) -> [i64; 22] {
    let mut col = [0; 22];
    col[0] = sign * rhs;
    for (j, v) in a.into_iter().enumerate() {
        col[j + 1] = sign * v;
        col[j + 11] = -sign * v;
    }
    col[21] = col[0] - i64::from(square);
    col
}

impl Coupled {
    // Even a lower bound or a nonzero RHS can suggest a direction for
    // the approximation. Only the LP can justify a new kernel equation.
    pub(super) fn extracted(&self) -> Vec<Vector> {
        let mut extra: Vec<_> = self
            .rows
            .iter()
            .filter_map(|row| rank_one(row.a))
            // The fixed directions already cover every primitive v
            // of l1 norm at most three.
            .filter(|v| v.iter().map(|x| x.abs()).sum::<i64>() > 3)
            .collect();
        extra.sort_unstable();
        extra.dedup();
        extra
    }

    // Enumerate primitive coefficient pairs up to a common sign.
    // Signs here only suggest tests. The LP still uses the original
    // row senses, and the proof reconstructs every multiplier.
    pub(super) fn paired(&self, single: &[Vector]) -> Vec<Vector> {
        let mut extra = std::collections::BTreeSet::new();
        for (i, a) in self.rows.iter().enumerate() {
            for b in &self.rows[..i] {
                for (u, w) in [(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)] {
                    for t in [w, -w] {
                        let sum = std::array::from_fn(|j| u * a.a[j] + t * b.a[j]);
                        if let Some(v) = rank_one(sum)
                            && v.iter().map(|x| x.abs()).sum::<i64>() > 3
                            && single.binary_search(&v).is_err()
                        {
                            extra.insert(v);
                        }
                    }
                }
            }
        }
        extra.into_iter().collect()
    }

    pub(super) fn kernel(
        &self,
        vectors: &[Vector],
        solve: &mut impl FnMut(&Problem<'_>) -> LpCandidate,
    ) -> io::Result<Option<Kernel>> {
        let mut basis = vec![];
        let mut steps = Vec::new();
        let mut goal = [0; 22];
        goal[21] = -1;
        loop {
            let mut columns = vec![];
            let mut signs = vec![];
            for (i, row) in self.rows.iter().enumerate() {
                for s in [1, -1].into_iter().filter(|&s| row.permits(s)) {
                    columns.push(column(trace(row.a), row.rhs, s, false));
                    signs.push((i, s));
                }
            }
            for &(v, _) in &steps {
                for q in 0..4 {
                    for s in [1, -1] {
                        columns.push(column(component(v, q), 0, s, false));
                    }
                }
            }
            let active: Vec<_> = vectors
                .iter()
                .copied()
                .filter(|&v| residual(v, &basis) != [0; 4])
                .collect();
            for &v in &active {
                columns.push(column(trace(outer(v)), 0, -1, true));
            }
            let lp = Problem {
                goal: &goal,
                columns: columns.iter().map(|col| col.as_slice()).collect(),
            };
            let Some(proposal) = solve(&lp).map_err(io::Error::other)? else {
                return Ok(None);
            };
            let Some(mut weights) = lp.certificate(proposal) else {
                return Ok(None);
            };
            let w = &mut weights[1..];
            let g = w.iter().copied().fold(0, gcd);
            if g > 1 {
                w.iter_mut().for_each(|v| *v /= g);
            }
            let mut rows = vec![0; self.rows.len()];
            let (y, rest) = w.split_at(signs.len());
            for ((i, sign), m) in signs.into_iter().zip(y) {
                rows[i] += sign * m;
            }
            let (z, weights) = rest.split_at(steps.len() * 8);
            let relations = z
                .as_chunks::<8>()
                .0
                .iter()
                .map(|pair| std::array::from_fn(|j| pair[2 * j] - pair[2 * j + 1]))
                .collect();
            let squares = active
                .into_iter()
                .zip(weights.iter().copied())
                .filter(|&(_, m)| m > 0)
                .collect();
            let rhs = self.objective(&rows);
            let cert = Combination {
                rows,
                relations,
                squares,
            };
            if rhs < 0 {
                return Ok(Some(Kernel {
                    steps,
                    conflict: cert,
                }));
            }
            let Some(&(v, _)) = cert.squares.first() else {
                return Ok(None);
            };
            // Zero RHS forces each positively weighted form to vanish.
            // Every new independent vector removes one dimension.
            let r = residual(v, &basis);
            let Some(i) = r.iter().position(|&x| x != 0) else {
                return Ok(None);
            };
            basis.push((i, r));
            steps.push((v, cert));
        }
    }
}
