//! Homogeneous quadratic invariants for the exact transition z ↦ A z / d.
//! Search only strictly diagonally dominant forms, a sufficient condition
//! for positive definiteness. Failure to recover one is inconclusive.
use crate::{Backend, Problem, lp::gcd};
use std::{io, path::Path};

pub(crate) struct Invariant {
    matrix: [i64; 5],
    columns: [[i64; 8]; 4],
}

impl Invariant {
    pub fn parse(data: &[i64]) -> io::Result<Self> {
        let &[
            a @ -64..=64,
            b @ -64..=64,
            c @ -64..=64,
            e @ -64..=64,
            d @ 1..=64,
        ] = data
        else {
            return Err(io::Error::other(
                "expected four matrix entries in -64..=64 and a denominator in 1..=64",
            ));
        };
        // Q = [[p, h-k], [h-k, r]]. Each column contributes to the
        // (11, 12, 22) entries of Aᵀ Q A - d² Q. Enforce both signs.
        // The last two rows require p,r >= 1+h+k, ruling out Q = 0.
        let column = |x: i64, y: i64, z: i64, left, right| [x, -x, y, -y, z, -z, left, right];
        let cross = a * e + b * c - d * d;
        Ok(Self {
            matrix: [a, b, c, e, d],
            columns: [
                column(a * a - d * d, a * b, b * b, -1, 0),
                column(2 * a * c, cross, 2 * b * e, 1, 1),
                column(-2 * a * c, -cross, -2 * b * e, 1, 1),
                column(c * c, c * e, e * e - d * d, 0, -1),
            ],
        })
    }

    pub fn problem(&self) -> Problem<'_> {
        Problem {
            goal: &[0, 0, 0, 0, 0, 0, -1, -1],
            columns: self.columns.iter().map(|col| col.as_slice()).collect(),
        }
    }

    // Only called on exact LP certificates. Cancel common off-diagonal
    // mass and scale. The positive integer margins remain at least one.
    pub fn primitive(cert: &[i64]) -> Option<Vec<i64>> {
        let &[_, p, h, k, r] = cert else {
            return None;
        };
        if p <= 0 || r <= 0 || h < 0 || k < 0 {
            return None;
        }
        let q = h - k;
        let g = gcd(gcd(p, r), q.abs());
        Some(vec![p / g, q.max(0) / g, (-q).max(0) / g, r / g])
    }

    pub fn search(&self, backend: &Backend) -> io::Result<Vec<i64>> {
        let cert = self.problem().search(backend)?;
        Ok(Self::primitive(&cert).unwrap_or_default())
    }

    pub fn prove(&self, backend: &Backend, airr: &Path) -> io::Result<()> {
        let result = self.search(backend)?;
        let &[p, h, k, r] = result.as_slice() else {
            return Err(io::Error::other(
                "no strictly diagonally dominant invariant recovered",
            ));
        };
        let q = h - k;
        crate::check_source(airr, "preserved", self.statement(p, q, r))?;
        println!("verified invariant Q = [[{p}, {q}], [{q}, {r}]]");
        Ok(())
    }

    // Independently form each column product uᵀ Q v, without using the LP
    // rows. Keep the original factors for AirR to multiply. Nat equality
    // represents a signed sum by moving negative terms to the other side.
    fn statement(&self, p: i64, q: i64, r: i64) -> String {
        let [a, b, c, e, d] = self.matrix;
        let entry = |[x, y]: [i64; 2], [s, t]: [i64; 2], target: i64| {
            let mut sides = [String::from("0"), String::from("0")];
            for (i, j, k) in [(x, p, s), (x, q, t), (y, q, s), (y, r, t), (d, -target, d)] {
                let product = i * j * k;
                if product != 0 {
                    sides[usize::from(product < 0)].push_str(&format!(
                        " + {}*{}*{}",
                        i.abs(),
                        j.abs(),
                        k.abs()
                    ));
                }
            }
            format!("{} == {}", sides[0], sides[1])
        };
        let magnitude = q.abs();
        let xx = entry([a, c], [a, c], p);
        let xy = entry([a, c], [b, e], q);
        let yy = entry([b, e], [b, e], r);
        format!(
            r#"use airr_math::tactic::linarith
use std::proof::rfl
pub proof fn preserved()
    ensures ({magnitude} < {p} && {magnitude} < {r}) &&
        ({xx} && ({xy} && {yy}))
by {{
    apply(And::intro)
    apply(And::intro)
    linarith()
    linarith()
    apply(And::intro)
    rfl()
    apply(And::intro)
    rfl()
    rfl()
}}
"#
        )
    }
}
