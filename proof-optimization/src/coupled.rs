//! Mixed trace constraints on a 4x4 PSD matrix. For a maximization,
//! S = sum y_i A_i - C, with y_i >= 0 for <= and y_i <= 0 for >=.
use crate::{
    Backend,
    lp::gcd,
    matrix::{self, Estimate, Row, Sense},
};
use std::io;

mod kernel;
mod proof;
mod reduction;
mod unbounded;
use reduction::Reduction;
use unbounded::Path;

type Entries = [i64; 10];
type Matrix = matrix::Factored<10, 5>;

#[derive(Debug)]
pub(crate) struct Coupled {
    cost: Entries,
    rows: Vec<Row<Entries>>,
}

#[derive(Debug, PartialEq)]
pub(crate) struct Certificate {
    y: Vec<i64>,
    slack: Matrix,
    primal: Option<Matrix>,
}

#[derive(Debug, PartialEq)]
pub(crate) struct Separator {
    y: Vec<i64>,
    matrix: Matrix,
}

pub(crate) enum Outcome {
    Bound(Certificate),
    Infeasible(Separator),
    Reduced(Reduction),
    Unbounded(Path),
}

fn inner(a: &Entries, x: &Entries) -> i64 {
    a.iter()
        .zip(x)
        .enumerate()
        .map(|(j, (a, x))| a * x * if j < 4 { 1 } else { 2 })
        .sum()
}

impl Row<Entries> {
    // In the primal numerator's units, without rounding or division.
    fn residual(&self, x: &Entries, r: i64) -> i64 {
        let diff = self.rhs * r - inner(&self.a, x);
        if self.sense == Sense::Ge { -diff } else { diff }
    }

    fn accepts(&self, gap: i64) -> bool {
        gap == 0 || (self.sense != Sense::Eq && gap > 0)
    }

    fn permits(&self, y: i64) -> bool {
        match self.sense {
            Sense::Eq => true,
            Sense::Le => y >= 0,
            Sense::Ge => y <= 0,
        }
    }
}

impl Coupled {
    fn satisfies(&self, x: &Entries, r: i64) -> bool {
        self.rows.iter().all(|row| row.accepts(row.residual(x, r)))
    }

    pub fn parse(data: &[i64]) -> io::Result<Self> {
        if data.len() != 54 {
            return Err(io::Error::other(
                "expected 10 costs then four rows of (rhs, 10 entries), integers in -64..=64",
            ));
        }
        let mut tagged = data[..10].to_vec();
        for row in data[10..].as_chunks::<11>().0 {
            tagged.push(0);
            tagged.extend_from_slice(row);
        }
        Self::parse_mixed(&tagged)
    }

    pub fn parse_mixed(data: &[i64]) -> io::Result<Self> {
        let invalid = || {
            io::Error::other(
                "expected 10 costs then rows of (eq|le|ge, rhs, 10 entries), integers in -64..=64",
            )
        };
        let (cost, rest) = data.split_first_chunk::<10>().ok_or_else(invalid)?;
        let (groups, extra) = rest.as_chunks::<12>();
        if !extra.is_empty()
            || groups.len() > i32::MAX as usize
            || data.iter().any(|v| v.unsigned_abs() > 64)
        {
            return Err(invalid());
        }
        let mut rows = Vec::with_capacity(groups.len());
        for &[tag, rhs, ref a @ ..] in groups {
            let sense = match tag {
                0 => Sense::Eq,
                1 => Sense::Le,
                -1 => Sense::Ge,
                _ => return Err(invalid()),
            };
            rows.push(Row { a: *a, rhs, sense });
        }
        Ok(Self { cost: *cost, rows })
    }

    pub fn candidate(&self, backend: &Backend) -> io::Result<Option<Estimate>> {
        let estimate = matrix::candidate(backend, 4, &self.cost, &self.rows)?;
        if let Some(Estimate::Direction { step, .. }) = estimate {
            return self.find_start(backend, step);
        }
        if estimate.is_some() || self.cost == [0; 10] || self.rows.is_empty() {
            return Ok(estimate);
        }
        // A direction of objective growth can hide inconsistent rows.
        // Retry feasibility once. A point for the zero objective cannot
        // establish any bound for the original cost.
        Ok(matrix::candidate(backend, 4, &[0; 10], &self.rows)?
            .filter(|v| matches!(v, Estimate::Ray(_))))
    }

    pub fn reconstruct(&self, estimate: &Estimate) -> Option<Outcome> {
        match estimate {
            Estimate::Point(p) => self.recover(&p.values).map(Outcome::Bound),
            Estimate::Ray(p) => self.separate(&p.values).map(Outcome::Infeasible),
            Estimate::Direction { step, start } => self
                .path(start.as_deref()?, &step.values)
                .map(Outcome::Unbounded),
        }
    }

    pub fn checked(
        &self,
        backend: &Backend,
        airr: &std::path::Path,
    ) -> io::Result<(Outcome, String)> {
        let estimate = if backend.matrix.is_some() {
            self.candidate(backend)?
        } else {
            None
        };
        let cert = estimate.as_ref().and_then(|v| self.reconstruct(v));
        // An upper bound without attainment does not establish feasibility.
        // Reduction only needs an LP, including on the default Rust backend.
        if (cert.is_none() || matches!(&cert, Some(Outcome::Bound(c)) if !c.attained()))
            && let Some(proof) = self.reduce_with(|lp| backend.solve(lp))?
        {
            return self.check_outcome(Outcome::Reduced(proof), airr);
        }
        let cert = cert.ok_or_else(|| {
            if let Some(v) = &estimate {
                io::Error::other(format!(
                    "no exact 4x4 SDP certificate recovered ({} reported {})",
                    backend.name, v.status()
                ))
            } else if backend.matrix.is_some() {
                io::Error::other("no exact 4x4 SDP certificate recovered")
            } else {
                io::Error::other(format!(
                    "LP reduction inconclusive, {} has no SDP backend, enable clarabel-sdp or mosek",
                    backend.name
                ))
            }
        })?;
        self.check_outcome(cert, airr)
    }

    pub(crate) fn check_outcome(
        &self,
        cert: Outcome,
        airr: &std::path::Path,
    ) -> io::Result<(Outcome, String)> {
        let (goals, source) = match &cert {
            Outcome::Bound(c) => (c.goals(), c.source(self)),
            Outcome::Infeasible(c) => (Separator::GOALS, c.source(self)),
            Outcome::Reduced(c) => (c.goals(), c.source(self)),
            Outcome::Unbounded(c) => (Path::GOALS, c.source(self)),
        };
        crate::check_goals(airr, goals, &source)?;
        Ok((cert, source))
    }

    pub fn prove(&self, backend: &Backend, airr: &std::path::Path, emit: bool) -> io::Result<()> {
        let (cert, source) = self.checked(backend, airr)?;
        if emit {
            print!("{source}");
            return Ok(());
        }
        match cert {
            Outcome::Reduced(c) => {
                match c.proof {
                    reduction::Elimination::Diagonal { ref zeros, .. } => {
                        let diagonals: Vec<_> = zeros.iter().map(|(i, _)| i + 1).collect();
                        println!("verified infeasible, zero diagonals = {diagonals:?}");
                    }
                    reduction::Elimination::Kernel(ref proof) => {
                        let vectors: Vec<_> = proof.steps.iter().map(|(v, _)| v).collect();
                        println!("verified infeasible, kernel vectors = {vectors:?}");
                    }
                }
                if c.weak() {
                    println!(
                        "verified weak infeasibility, row violations <= 1/(n+1) for every natural n"
                    );
                }
            }
            Outcome::Unbounded(c) => {
                println!("verified unbounded, X(t) = X(0) + t D for all natural t");
                println!("X(0) = {}, D = {}", c.start, c.step);
            }
            Outcome::Infeasible(c) => {
                println!("verified infeasible, b.y = {}", self.objective(&c.y));
                println!("separator y = {:?}, S = {}", c.y, c.matrix);
            }
            Outcome::Bound(c) => {
                let [n, d] = c.value(self);
                if let Some(matrix) = c.primal {
                    println!("verified maximum {n}/{d}, X = {matrix}");
                } else {
                    println!("verified upper bound {n}/{d}");
                }
                println!(
                    "dual y = {:?}/{}, slack S = {}",
                    c.y, c.slack.denominator, c.slack
                );
            }
        }
        Ok(())
    }

    fn objective(&self, y: &[i64]) -> i64 {
        self.rows.iter().zip(y).map(|(row, y)| row.rhs * y).sum()
    }

    fn slack(&self, k: i64, y: &[i64]) -> Entries {
        std::array::from_fn(|j| {
            self.rows
                .iter()
                .zip(y)
                .map(|(row, m)| row.a[j] * m)
                .sum::<i64>()
                - k * self.cost[j]
        })
    }

    // Rays have arbitrary positive scale. Normalize before rounding, then
    // reconstruct S from the original rows alone. With at most 2^31 rows,
    // |y_i| <= 2^12 and |A_ij|,|b_i| <= 2^6 every sum fits in i64.
    fn separate(&self, ray: &[f64]) -> Option<Separator> {
        if ray.len() != self.rows.len() || ray.iter().any(|v| !v.is_finite()) {
            return None;
        }
        let norm = ray.iter().fold(0.0_f64, |m, v| m.max(v.abs()));
        if norm == 0. {
            return None;
        }
        let mut y = vec![0; ray.len()];
        for scale in 1..=4096 {
            for (v, &a) in y.iter_mut().zip(ray) {
                *v = (a / norm * scale as f64).round() as i64;
            }
            if self.rows.iter().zip(&y).any(|(row, &v)| !row.permits(v))
                || self.objective(&y) >= 0
                || y.iter().fold(0, |g, v| gcd(g, v.abs())) != 1
            {
                continue;
            }
            if let Some(matrix) = Matrix::factor(1, self.slack(0, &y)) {
                return Some(Separator { y, matrix });
            }
        }
        None
    }

    pub fn recover(&self, values: &[f64]) -> Option<Certificate> {
        // X, one signed multiplier per input row, S. At most 2^31 rows,
        // |X_num| <= 2^20, |y_num| <= 2^15, |b|,|A|,|C| <= 2^6.
        let m = self.rows.len();
        if values.len() != 20 + m || values.iter().any(|v| !(-256.0..=256.0).contains(v)) {
            return None;
        }
        let mut best: Option<Certificate> = None;
        let mut y = vec![0; m];
        for k in 1..=128 {
            let at = |i: usize| (values[i] * k as f64).round() as i64;
            for (i, v) in y.iter_mut().enumerate() {
                *v = at(10 + i);
            }
            if self.rows.iter().zip(&y).any(|(row, &v)| !row.permits(v))
                || y.iter().fold(k, |g, v| gcd(g, v.abs())) != 1
            {
                continue;
            }
            let objective = self.objective(&y);
            if best
                .as_ref()
                .is_some_and(|old| objective * old.slack.denominator >= k * self.objective(&old.y))
            {
                continue;
            }
            // All ten entries, including the diagonal, must agree with the
            // rounded solver slack. Never independently repair slack entries.
            let entries = self.slack(k, &y);
            if entries != std::array::from_fn(|i| at(10 + m + i)) {
                continue;
            }
            let Some(slack) = Matrix::factor(k, entries) else {
                continue;
            };
            let primal = self.attained(values, k, objective, &y);
            best = Some(Certificate {
                y: y.clone(),
                slack,
                primal,
            });
            if best.as_ref().is_some_and(Certificate::attained) {
                break;
            }
        }
        best
    }

    fn attained(&self, values: &[f64], k: i64, objective: i64, y: &[i64]) -> Option<Matrix> {
        let step = k / gcd(k, objective.abs());
        for r in (step..=4096).step_by(step as usize) {
            let entries = std::array::from_fn(|i| (values[i] * r as f64).round() as i64);
            if i128::from(k * inner(&self.cost, &entries)) != i128::from(r) * i128::from(objective)
                || self.rows.iter().zip(y).any(|(row, &v)| {
                    let gap = row.residual(&entries, r);
                    gap < 0 || (gap != 0 && (row.sense == Sense::Eq || v != 0))
                })
            {
                continue;
            }
            if let Some(matrix) = Matrix::factor(r, entries) {
                return Some(matrix);
            }
        }
        None
    }
}

impl Separator {
    const GOALS: &'static [&'static str] = &["trace4_separator", "trace4_ray", "trace4_infeasible"];
}

impl Certificate {
    pub fn attained(&self) -> bool {
        self.primal.is_some()
    }

    fn goals(&self) -> &'static [&'static str] {
        const GOALS: &[&str] = &[
            "trace4_dual",
            "trace4_upper",
            "trace4_slack",
            "trace4_primal",
            "trace4_lower",
            "trace4_rows",
            "trace4_value",
        ];
        if self.attained() { GOALS } else { &GOALS[..3] }
    }

    fn value(&self, problem: &Coupled) -> [i64; 2] {
        let num = problem.objective(&self.y);
        let den = self.slack.denominator;
        let g = gcd(num.abs(), den);
        [num / g, den / g]
    }
}
