//! A dual infeasibility ray can coexist with inconsistent constraints.
//! Certify both B/r and the recession step D/r before using B + t D.
use super::{Backend, Coupled, Estimate, Matrix, inner, matrix};
use crate::backends::Proposal;
use std::io;

#[derive(Debug, PartialEq)]
pub(crate) struct Path {
    pub(super) start: Matrix,
    pub(super) step: Matrix,
}

impl Path {
    pub(super) const GOALS: &'static [&'static str] = &["trace4_unbounded"];
}

impl Coupled {
    pub(super) fn find_start(
        &self,
        backend: &Backend,
        step: Proposal,
    ) -> io::Result<Option<Estimate>> {
        let start = if self.satisfies(&[0; 10], 1) {
            vec![0.; 10]
        } else {
            // Minimizing trace over PSD matrices is bounded below by zero,
            // and often produces a simple rational starting point.
            let cost = [-1, -1, -1, -1, 0, 0, 0, 0, 0, 0];
            match matrix::candidate(backend, 4, &cost, &self.rows)? {
                Some(Estimate::Point(p)) if p.values.len() == 20 + self.rows.len() => {
                    p.values[..10].to_vec()
                }
                Some(ray @ Estimate::Ray(_)) => return Ok(Some(ray)),
                _ => return Ok(None),
            }
        };
        Ok(Some(Estimate::Direction {
            step,
            start: Some(start),
        }))
    }

    pub(super) fn path(&self, start: &[f64], step: &[f64]) -> Option<Path> {
        if start.len() != 10
            || step.len() != 10
            || start.iter().any(|v| !(-256.0..=256.0).contains(v))
            || step.iter().any(|v| !v.is_finite())
        {
            return None;
        }
        let norm = step.iter().fold(0.0_f64, |m, v| m.max(v.abs()));
        if norm == 0. {
            return None;
        }
        let start = (1..=4096).find_map(|r| {
            let x = std::array::from_fn(|i| (start[i] * r as f64).round() as i64);
            if !self.satisfies(&x, r) {
                return None;
            }
            Matrix::factor(r, x)
        })?;
        // The direction can be rescaled by any positive factor. Use the
        // point's denominator so the path needs no product of denominators.
        let step = (1..=4096).find_map(|s| {
            let v = std::array::from_fn(|i| (step[i] / norm * s as f64).round() as i64);
            if inner(&self.cost, &v) <= 0 || !self.satisfies(&v, 0) {
                return None;
            }
            Matrix::factor(start.denominator, v)
        })?;
        Some(Path { start, step })
    }
}
