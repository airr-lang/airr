//! DSOS and SDSOS use weighted binomial squares. The optional SDP
//! backend permits an arbitrary affine form in each square.
use crate::{Backend, Problem, lp::gcd};
use std::{env, io};

mod constrained;
mod gram;

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Auto,
    Dsos,
    Sdsos,
    Sdp,
}

impl Mode {
    pub fn configured() -> io::Result<Self> {
        match env::var("AIRR_SOS_MODE").as_deref() {
            Err(env::VarError::NotPresent) | Ok("auto") => Ok(Self::Auto),
            Ok("dsos") => Ok(Self::Dsos),
            Ok("sdsos") => Ok(Self::Sdsos),
            Ok("sdp") => Ok(Self::Sdp),
            _ => Err(io::Error::other(
                "expected AIRR_SOS_MODE=auto, dsos, sdsos or sdp",
            )),
        }
    }
}

pub struct Pair {
    pub i: usize,
    pub j: usize,
    pub cross: i64,
    // Nonzero contributions of the premise columns to this monomial.
    pub shifts: Vec<(usize, i64)>,
}

pub struct Quadratic {
    pub diagonal: Vec<i64>,
    pub pairs: Vec<Pair>,
    pub premises: Vec<Vec<i64>>,
    // For (x²,xy,y²), Q[1,1] and 2*Q[0,2] share a coefficient.
    pub quartic: bool,
}

impl Quadratic {
    pub fn quartic(data: &[i64]) -> io::Result<Self> {
        let &[a, b, c, d, e] = data else {
            return Err(io::Error::other("expected five quartic coefficients"));
        };
        let mut q = Self::parse(&[3, 0, a, 0, e, b, c, d])?;
        q.quartic = true;
        Ok(q)
    }

    pub fn parse(data: &[i64]) -> io::Result<Self> {
        let invalid =
            || io::Error::new(io::ErrorKind::InvalidData, "invalid quadratic coefficients");
        let &[n @ 1..=9, m @ 0..=12, ref data @ ..] = data else {
            return Err(invalid());
        };
        let n = n as usize;
        let size = n * (n + 1) / 2;
        if data.len() != size + n * m as usize
            || data.iter().any(|c| c.unsigned_abs() > 1_000_000_000)
        {
            return Err(invalid());
        }
        let (data, premises) = data.split_at(size);
        let (diagonal, cross) = data.split_at(n);
        let mut pairs = vec![];
        let mut entries = cross.iter();
        for i in 0..n {
            for j in i + 1..n {
                let c = *entries.next().unwrap();
                if c != 0 {
                    pairs.push(Pair {
                        i,
                        j,
                        cross: c,
                        shifts: vec![],
                    });
                }
            }
        }
        Ok(Self {
            diagonal: diagonal.to_vec(),
            pairs,
            premises: premises.chunks_exact(n).map(<[i64]>::to_vec).collect(),
            quartic: false,
        })
    }

    pub fn search(&self, backend: &Backend, mode: Mode) -> io::Result<Vec<i64>> {
        if mode == Mode::Sdp || (self.quartic && mode == Mode::Auto && backend.sdp.is_some()) {
            return self.sdp(backend);
        }
        if self.quartic {
            return Ok(vec![]);
        }
        if self.premises.is_empty() && self.diagonal.iter().any(|&v| v < 0) {
            return Ok(vec![]);
        }
        if self.pairs.is_empty() {
            return Ok(self.dsos(backend)?.unwrap_or_default());
        }
        if mode != Mode::Sdsos {
            if let Some(cert) = self.dsos(backend)? {
                return Ok(cert);
            }
            if mode == Mode::Dsos {
                return Ok(vec![]);
            }
        }
        let Some(solve) = backend.socp else {
            if mode == Mode::Sdsos {
                return Err(io::Error::other(format!(
                    "{} has no SOCP backend",
                    backend.name
                )));
            }
            return Ok(vec![]);
        };
        let candidate = solve(self).map_err(io::Error::other)?;
        if let Some(cert) = candidate.and_then(|v| self.recover(&v.values)) {
            return Ok(cert);
        }
        if mode == Mode::Auto && backend.sdp.is_some() {
            return self.sdp(backend);
        }
        Ok(vec![])
    }

    // One nonnegative weight per pair. Its two unit squares share the
    // diagonal budgets, and both signs of 2*w = |cross| are enforced.
    fn dsos(&self, backend: &Backend) -> io::Result<Option<Vec<i64>>> {
        if self.pairs.iter().any(|pair| !pair.shifts.is_empty()) {
            return self.constrained_dsos(backend);
        }
        let n = self.diagonal.len();
        let mut goal = self.diagonal.clone();
        let mut cols = self.premises.clone();
        for col in &mut cols {
            col.resize(n + 2 * self.pairs.len(), 0);
        }
        for (k, pair) in self.pairs.iter().enumerate() {
            goal.extend([pair.cross.abs(), -pair.cross.abs()]);
            let mut col = vec![0; n + 2 * self.pairs.len()];
            col[pair.i] = 1;
            col[pair.j] = 1;
            col[n + 2 * k] = 2;
            col[n + 2 * k + 1] = -2;
            cols.push(col);
        }
        let problem = Problem {
            goal: &goal,
            columns: cols.iter().map(Vec::as_slice).collect(),
        };
        let result = problem.search(backend)?;
        let Some((&d, weights)) = result.split_first() else {
            return Ok(None);
        };
        let mut cert = vec![d];
        let (premises, weights) = weights.split_at(self.premises.len());
        cert.extend(premises);
        for &w in weights {
            cert.extend([w, 1, 1]);
        }
        Ok(Some(cert))
    }

    // a+b >= ||(a-b,c)|| iff the 2-by-2 block is positive semidefinite.
    // Replace it by one rank-one block with the same cross coefficient
    // and ratio u/v near sqrt(a/b). Exact remaining diagonal is slack.
    fn recover(&self, candidate: &[f64]) -> Option<Vec<i64>> {
        if candidate.len() != 2 * self.pairs.len() + self.premises.len()
            || candidate.iter().any(|x| !x.is_finite())
        {
            return None;
        }
        let (candidate, multipliers) = candidate.split_at(2 * self.pairs.len());
        if self.pairs.iter().any(|pair| !pair.shifts.is_empty()) {
            return self.recover_constrained(candidate, multipliers);
        }
        if candidate.iter().any(|&x| x <= 0.) {
            return None;
        }
        let ratios: Vec<_> = candidate
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| (p[0] / p[1]).sqrt())
            .collect();
        let mut factors = vec![(0, 1); ratios.len()];
        for den in 1..=64 {
            let mut changed = false;
            for (&ratio, best) in ratios.iter().zip(&mut factors) {
                let num = (ratio * den as f64).round() as i64;
                if !(1..=64).contains(&num) {
                    continue;
                }
                let dist = |u: i64, v: i64| (ratio - u as f64 / v as f64).abs();
                if best.0 == 0 || dist(num, den) < dist(best.0, best.1) {
                    let g = gcd(num, den);
                    *best = (num / g, den / g);
                    changed = true;
                }
            }
            if changed && let Some(cert) = self.certificate(&factors, multipliers) {
                return Some(cert);
            }
        }
        None
    }

    fn certificate(&self, factors: &[(i64, i64)], multipliers: &[f64]) -> Option<Vec<i64>> {
        let mut d = 1;
        for (pair, &(u, v)) in self.pairs.iter().zip(factors) {
            if u == 0 {
                return None;
            }
            let divisor = 2 * u * v;
            let den = divisor / gcd(divisor, pair.cross.abs());
            d = d / gcd(d, den) * den;
            if d > 4096 {
                return None;
            }
        }
        let mut slack: Vec<_> = self.diagonal.iter().map(|&x| d * x).collect();
        let mut blocks = vec![];
        for (pair, &(u, v)) in self.pairs.iter().zip(factors) {
            let w = d * pair.cross.abs() / (2 * u * v);
            if !(1..=4096).contains(&w) || 2 * u * v * w != d * pair.cross.abs() {
                return None;
            }
            slack[pair.i] -= w * u * u;
            slack[pair.j] -= w * v * v;
            blocks.push((w, u, v));
        }
        // Recover the premise coefficients against the exact residual.
        // A further common denominator scales all binomial weights too.
        let mut cert = vec![d];
        let mut scale = 1;
        if slack.iter().all(|&x| x >= 0) {
            cert.resize(1 + multipliers.len(), 0);
        } else {
            if multipliers.is_empty() {
                return None;
            }
            let p = Problem {
                goal: &slack,
                columns: self.premises.iter().map(Vec::as_slice).collect(),
            };
            let proposal: Vec<_> = multipliers.iter().map(|&x| x * d as f64).collect();
            let recovered = p.recover_bounded(&proposal, 4096 / d)?;
            scale = recovered[0];
            cert[0] *= scale;
            cert.extend(&recovered[1..]);
        }
        for (w, u, v) in blocks {
            if scale * w > 4096 {
                return None;
            }
            cert.extend([scale * w, u, v]);
        }
        Some(cert)
    }
}
