//! Search for an integer upper bound and, separately, a point attaining it
//! on the nonnegative unit disk. These numbers only instantiate existentials.
mod cone;
use crate::{
    Backend,
    backends::{DiskOutput, Proposal},
};
use std::{io, path::Path};

#[derive(Clone, Copy)]
pub(crate) struct Disk {
    a: i64,
    b: i64,
}

impl Disk {
    pub fn parse(data: &[i64]) -> io::Result<Self> {
        let &[a @ 0..=64, b @ 0..=64] = data else {
            return Err(io::Error::other("expected two disk coefficients in 0..=64"));
        };
        Ok(Self { a, b })
    }

    pub fn candidate(self, backend: &Backend, output: DiskOutput) -> io::Result<Option<Proposal>> {
        let solve = backend.disk.ok_or_else(|| {
            io::Error::other(format!("{} has no disk SOCP backend", backend.name))
        })?;
        solve(self.a, self.b, output).map_err(io::Error::other)
    }

    pub fn search(self, backend: &Backend) -> io::Result<Vec<i64>> {
        Ok(self
            .candidate(backend, DiskOutput::Primal)?
            .and_then(|v| self.recover(&v.values))
            .unwrap_or_default())
    }

    // The existential example deliberately hides the chosen numerals.
    // For the CLI, make every printed numeral part of a checked proposition.
    pub fn prove(self, backend: &Backend, airr: &Path) -> io::Result<()> {
        let Self { a, b } = self;
        let answer = self.search(backend)?;
        let Some((&m, point)) = answer.split_first() else {
            return Err(io::Error::other("no disk bound recovered"));
        };
        crate::check_source(
            airr,
            "upper",
            format!(
                r#"use airr_math::tactic::linarith
use airr_math::Mathlib::Tactic::Sos::dot_le_of_norm
pub proof fn upper(x: Nat, y: Nat, r: Nat)
    requires pos: 0 < r
    requires inside: x*x + y*y <= r*r
    ensures {a}*x + {b}*y <= {m}*r
by {{
    apply(dot_le_of_norm, {a}, {b}, {m}, x, y, r, inside)
    linarith()
}}
"#
            ),
        )?;
        println!("verified upper bound {m}");
        if let &[i, j, s] = point {
            crate::check_source(
                airr,
                "attained",
                format!(
                    r#"use airr_math::tactic::linarith
use std::proof::rfl
pub proof fn attained()
    ensures 0 < {s} && ({i}*{i} + {j}*{j} <= {s}*{s} && {a}*{i} + {b}*{j} == {m}*{s})
by {{
    apply(And::intro)
    linarith()
    apply(And::intro)
    linarith()
    rfl()
}}
"#
                ),
            )?;
            println!("verified maximum {m} at ({i}/{s}, {j}/{s})");
        }
        Ok(())
    }

    pub fn recover(self, point: &[f64]) -> Option<Vec<i64>> {
        let &[x, y] = point else { return None };
        if !point.iter().all(|v| (-1.0..=2.0).contains(v)) {
            return None;
        }
        let Self { a, b } = self;
        if a == 0 && b == 0 {
            return Some(vec![0, 0, 0, 1]);
        }
        // The numerical objective may be just above or below an integer.
        // Check the adjacent interval exactly before attempting any witnesses.
        let norm2 = a * a + b * b;
        let mut m = (a as f64 * x + b as f64 * y).round() as i64;
        if m * m < norm2 {
            m += 1;
        }
        if m <= 0 || m * m < norm2 || (m - 1) * (m - 1) >= norm2 {
            return None;
        }
        // Try common denominators in increasing order. Equality at a positive
        // integral norm has a representative with denominator at most m.
        if m * m == norm2 {
            for r in 1..=m {
                let i = (x * r as f64).round() as i64;
                let j = (y * r as f64).round() as i64;
                if i >= 0 && j >= 0 && i * i + j * j <= r * r && a * i + b * j == m * r {
                    return Some(vec![m, i, j, r]);
                }
            }
        }
        Some(vec![m])
    }
}
