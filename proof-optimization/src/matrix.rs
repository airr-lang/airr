//! Symmetric matrices are packed as the diagonal, then (i,j) with i<j
//! in row order. Only the conic adapters use solver-specific svec order.
use crate::{Backend, backends::Proposal, squares::Quadratic};
use std::io;
pub(crate) mod proof;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sense {
    Eq,
    Le,
    Ge,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Row<A> {
    pub a: A,
    pub rhs: i64,
    pub sense: Sense,
}

#[cfg_attr(
    not(any(feature = "clarabel-sdp", feature = "mosek")),
    allow(dead_code)
)]
pub(crate) struct Program<'a> {
    pub order: usize,
    pub cost: &'a [i64],
    pub rows: &'a [Row<&'a [i64]>],
}

// Points contain X, row multipliers and the cone slack. A separating
// ray supplies only row multipliers. A growth direction needs an
// independently recovered feasible point before it can prove unboundedness.
#[cfg_attr(
    not(any(feature = "clarabel-sdp", feature = "mosek")),
    allow(dead_code)
)]
pub(crate) enum Estimate {
    Point(Proposal),
    Ray(Proposal),
    Direction {
        step: Proposal,
        start: Option<Vec<f64>>,
    },
}

impl Estimate {
    #[cfg(any(feature = "clarabel-sdp", feature = "mosek"))]
    pub fn direction(values: Vec<f64>, status: &'static str) -> Self {
        Self::Direction {
            step: Proposal { values, status },
            start: None,
        }
    }

    pub fn into_point(self) -> Option<Proposal> {
        match self {
            Self::Point(point) => Some(point),
            Self::Ray(_) | Self::Direction { .. } => None,
        }
    }

    pub fn status(&self) -> &'static str {
        match self {
            Self::Point(p) | Self::Ray(p) | Self::Direction { step: p, .. } => p.status,
        }
    }
}

pub(crate) type Candidate = Result<Option<Estimate>, String>;

pub(crate) fn candidate<const T: usize>(
    backend: &Backend,
    order: usize,
    cost: &[i64; T],
    rows: &[Row<[i64; T]>],
) -> io::Result<Option<Estimate>> {
    debug_assert_eq!(T, order * (order + 1) / 2);
    let solve = backend.matrix.ok_or_else(|| {
        io::Error::other(format!(
            "{} has no SDP backend, enable clarabel-sdp or mosek",
            backend.name
        ))
    })?;
    let rows: Vec<_> = rows
        .iter()
        .map(|r| Row {
            a: r.a.as_slice(),
            rhs: r.rhs,
            sense: r.sense,
        })
        .collect();
    solve(Program {
        order,
        cost,
        rows: &rows,
    })
    .map_err(io::Error::other)
}

pub(crate) fn indices(n: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..n)
        .map(|i| (i, i))
        .chain((0..n).flat_map(move |i| (i + 1..n).map(move |j| (i, j))))
}

// A row [weight, v...] contributes weight * v * vᵀ to scale * entries.
#[derive(Debug, PartialEq)]
pub(crate) struct Factored<const T: usize, const R: usize> {
    pub denominator: i64,
    pub entries: [i64; T],
    pub scale: i64,
    pub rows: Vec<[i64; R]>,
}

impl<const T: usize, const R: usize> Factored<T, R> {
    fn expand(entries: [i64; T]) -> [[i64; R]; R] {
        let mut full = [[0; R]; R];
        for ((i, j), v) in indices(R - 1).zip(entries) {
            full[i][j] = v;
            full[j][i] = v;
        }
        full
    }

    pub fn factor(denominator: i64, entries: [i64; T]) -> Option<Self> {
        let n = R - 1;
        debug_assert_eq!(T, n * (n + 1) / 2);
        if denominator <= 0 || entries[..n].iter().any(|&v| v < 0) {
            return None;
        }
        // A negative 2x2 principal minor rules out every pivot order.
        // This is common after rounding a nearly singular solver slack.
        for ((i, j), &a) in indices(n).zip(&entries).skip(n) {
            if i128::from(a) * i128::from(a) > i128::from(entries[i]) * i128::from(entries[j]) {
                return None;
            }
        }
        let full = Self::expand(entries);
        // Start with the cyclic orders used for 3x3. For 4x4, rotate
        // each remaining suffix in turn to try all 4*3*2 pivot orders.
        let orders = if n == 4 { 24 } else { n };
        let mut best = None;
        for mut code in 0..orders {
            let mut order: [usize; R] = std::array::from_fn(|i| i);
            for start in 0..n - 1 {
                let len = n - start;
                order[start..n].rotate_left(code % len);
                code /= len;
            }
            let mut packed = [0; T];
            for (dest, (i, j)) in packed.iter_mut().zip(indices(n)) {
                *dest = full[order[i]][order[j]];
            }
            if let Some((scale, mut rows)) = Quadratic::factor_matrix::<R>(&packed) {
                // Quadratic-form tests use the original coordinates.
                for row in &mut rows {
                    let permuted = *row;
                    for (i, &j) in order[..n].iter().enumerate() {
                        row[j + 1] = permuted[i + 1];
                    }
                }
                let matrix = Self {
                    denominator,
                    entries,
                    scale,
                    rows,
                };
                // In four dimensions a large row creates large squared
                // coefficients in the arbitrary-dual proof. Prefer the
                // smallest scale and preserve the original order on ties.
                if n == 3 || scale == 1 {
                    return Some(matrix);
                }
                if best.as_ref().is_none_or(|old: &Self| scale < old.scale) {
                    best = Some(matrix);
                }
            }
        }
        best
    }
}

impl<const T: usize, const R: usize> std::fmt::Display for Factored<T, R> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let n = R - 1;
        let full = Self::expand(self.entries);
        write!(f, "[")?;
        for (i, row) in full[..n].iter().enumerate() {
            if i > 0 {
                write!(f, ",")?;
            }
            write!(f, "[{}", row[0])?;
            for v in &row[1..n] {
                write!(f, ",{v}")?;
            }
            write!(f, "]")?;
        }
        write!(f, "]/{}", self.denominator)
    }
}
