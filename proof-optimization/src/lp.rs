//! Rows contain the constant first, followed by coefficients of Nat locals.
//! Each premise g_i >= 0 contributes one column. Minimize the sum of the
//! multipliers subject to lambda >= 0 and sum(lambda_i * g_i) <= goal
//! coefficient by coefficient. Nonnegative slack is valid for Nat locals.
use crate::backends::LpProposal;
use airr_host_std::proof_search::{ExactMatrix, SearchReply, SparsePolynomials};
use std::io;

pub(crate) const LIMIT: i64 = 4096;

/// Each VC or branch-and-bound row is [constant, coefficients...] <= 0.
/// Free variables have no sign restriction. Every coefficient must cancel.
pub(crate) fn farkas(backend: &crate::Backend, width: usize, data: &[i64]) -> io::Result<Vec<i64>> {
    if width == 0 || data.is_empty() || !data.len().is_multiple_of(width) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "invalid Farkas rows",
        ));
    }
    let rows: Vec<_> = data.chunks_exact(width).collect();
    let Some(proposal) = backend.farkas(&rows).map_err(io::Error::other)? else {
        return Ok(vec![]);
    };
    // VC coefficients can span all of i64. Products and sums fit i128
    // because requests and branch sizes are bounded and weights <= 4096.
    let accepts = |_: i64, w: &[i64]| {
        let sum = |j: usize| {
            rows.iter()
                .zip(w)
                .map(|(r, &k)| i128::from(r[j]) * i128::from(k))
                .sum::<i128>()
        };
        sum(0) > 0 && (1..width).all(|j| sum(j) == 0)
    };
    let cert = proposal.checked(rows.len(), accepts);
    // Clearing the common positive denominator preserves the contradiction.
    Ok(cert.map(|v| v[1..].to_vec()).unwrap_or_default())
}

/// v2 formats 1 (dense) and 2 (sparse) put the goal before its premises.
/// The reply is a column of rational weights in the original premise order.
pub(crate) fn search_matrix(
    backend: &crate::Backend,
    format: u32,
    data: &[u8],
) -> io::Result<SearchReply> {
    let input = match format {
        1 => {
            let matrix = ExactMatrix::from_bytes(data)?;
            let (rows, width) = matrix.shape();
            if !(1..=13).contains(&rows) || width > 17 || matrix.denominator() != [1] {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "invalid linear Nat matrix",
                ));
            }
            let mut input = matrix.scaled_values()?;
            input[0] = (rows - 1) as i64;
            input.insert(0, width as i64);
            input
        }
        2 => {
            let polynomials = SparsePolynomials::from_bytes(data)?;
            let rows = polynomials.rows.len();
            if rows > 13 || polynomials.variables > 16 {
                return Ok(SearchReply::Unsupported);
            }
            let width = polynomials.variables as usize + 1;
            let mut input = vec![0; 2 + rows * width];
            input[0] = width as i64;
            input[1] = rows as i64 - 1;
            for (row, terms) in input[2..].chunks_exact_mut(width).zip(polynomials.rows) {
                for (powers, c) in terms {
                    let column = match powers.as_slice() {
                        [] => 0,
                        [x] => *x as usize + 1,
                        _ => return Ok(SearchReply::Unsupported),
                    };
                    row[column] = c;
                }
            }
            input
        }
        _ => return Ok(SearchReply::Unsupported),
    };
    let weights = Problem::parse(&input)?.search(backend)?;
    let Some((&denominator, numerators)) = weights.split_first() else {
        return Ok(SearchReply::Miss);
    };
    Ok(SearchReply::Candidate(
        ExactMatrix::from_i64(1, denominator, numerators)?.into_bytes(),
    ))
}

pub(crate) fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

pub struct Problem<'a> {
    pub goal: &'a [i64],
    pub columns: Vec<&'a [i64]>,
}

impl<'a> Problem<'a> {
    pub fn parse(input: &'a [i64]) -> io::Result<Self> {
        let invalid = || io::Error::new(io::ErrorKind::InvalidData, "invalid linear Nat rows");
        let &[width @ 1..=17, count @ 0..=12, ref data @ ..] = input else {
            return Err(invalid());
        };
        let width = width as usize;
        if data.len() != width * (count as usize + 1)
            || data.iter().any(|v| v.unsigned_abs() > 1_000_000_001)
        {
            return Err(invalid());
        }
        let (goal, premises) = data.split_at(width);
        Ok(Self {
            goal,
            columns: premises.chunks_exact(width).collect(),
        })
    }

    fn accepts(&self, d: i64, weights: &[i64]) -> bool {
        // The largest square LP has 64 premise columns (<= 4*10^9) and
        // 90 unit pairs. All integer weights are bounded by 4096.
        self.goal.iter().enumerate().all(|(j, &g)| {
            self.columns
                .iter()
                .zip(weights)
                .map(|(col, w)| col[j] * w)
                .sum::<i64>()
                <= d * g
        })
    }

    pub fn recover_bounded(&self, candidate: &[f64], max_denominator: i64) -> Option<Vec<i64>> {
        if candidate.len() != self.columns.len() {
            return None;
        }
        recover_nonnegative(candidate, 1..=max_denominator, |d, w| self.accepts(d, w))
    }

    pub(crate) fn certificate(&self, proposal: LpProposal) -> Option<Vec<i64>> {
        proposal.checked(self.columns.len(), |d, w| self.accepts(d, w))
    }

    pub fn search(&self, backend: &crate::Backend) -> io::Result<Vec<i64>> {
        if self.goal.iter().all(|&g| g >= 0) {
            let mut cert = vec![0; self.columns.len() + 1];
            cert[0] = 1;
            return Ok(cert);
        }
        if self.columns.is_empty() {
            return Ok(vec![]);
        }
        let candidate = backend
            .solve(self)
            .map_err(|e| io::Error::other(format!("{}: {e}", backend.name)))?;
        Ok(candidate
            .and_then(|v| self.certificate(v))
            .unwrap_or_default())
    }
}

impl LpProposal {
    pub(crate) fn checked(
        self,
        len: usize,
        accepts: impl Fn(i64, &[i64]) -> bool,
    ) -> Option<Vec<i64>> {
        match self {
            Self::Numerical(p) => {
                if p.values.len() != len {
                    return None;
                }
                recover_nonnegative(&p.values, 1..=LIMIT, accepts)
            }
            #[cfg(feature = "symplex")]
            Self::Exact {
                denominator,
                mut numerators,
            } => {
                if numerators.len() != len
                    || !(1..=LIMIT).contains(&denominator)
                    || numerators.iter().any(|v| !(0..=LIMIT).contains(v))
                    || !accepts(denominator, &numerators)
                {
                    return None;
                }
                numerators.insert(0, denominator);
                Some(numerators)
            }
        }
    }
}

// Try a common denominator for the whole certificate. The exact predicate
// must check every numerator against the same denominator.
pub(crate) fn recover_nonnegative(
    candidate: &[f64],
    denominators: std::ops::RangeInclusive<i64>,
    accepts: impl Fn(i64, &[i64]) -> bool,
) -> Option<Vec<i64>> {
    if candidate.iter().any(|v| !v.is_finite()) {
        return None;
    }
    let mut certificate = vec![0; candidate.len() + 1];
    for d in denominators {
        for (&value, weight) in candidate.iter().zip(&mut certificate[1..]) {
            let rounded = (value * d as f64).round();
            if !(0.0..=LIMIT as f64).contains(&rounded) {
                return None;
            }
            *weight = rounded as i64;
        }
        if accepts(d, &certificate[1..]) {
            certificate[0] = d;
            return Some(certificate);
        }
    }
    None
}
