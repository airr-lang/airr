//! Maximize u*x + v*y subject to a*x+b*y <= s, c*x+d*y <= t and x,y >= 0.
//! Request primal and dual candidates from one solve. Only exact feasibility
//! on both sides and zero gap can produce witnesses.
use crate::{
    Backend, Problem,
    backends::LpProposal,
    lp::{LIMIT, gcd, recover_nonnegative},
};
use std::{io, path::Path};

pub(crate) struct LinearProgram {
    columns: [[i64; 2]; 2],
    bounds: [i64; 2],
    objective: [i64; 2],
}

impl LinearProgram {
    pub fn parse(data: &[i64]) -> io::Result<Self> {
        let &[a, b, s, c, d, t, u, v] = data else {
            return Err(io::Error::other("expected two LP rows and an objective"));
        };
        if data.iter().any(|x| !(0..=64).contains(x)) {
            return Err(io::Error::other("LP coefficients must be in 0..=64"));
        }
        Ok(Self {
            columns: [[a, c], [b, d]],
            bounds: [s, t],
            objective: [u, v],
        })
    }

    pub fn candidate(&self, backend: &Backend) -> io::Result<Option<LpProposal>> {
        let problem = Problem {
            goal: &self.bounds,
            columns: self.columns.iter().map(|col| col.as_slice()).collect(),
        };
        backend
            .maximize(&problem, &self.objective)
            .map_err(|e| io::Error::other(format!("{}: {e}", backend.name)))
    }

    fn accepts(&self, k: i64, w: &[i64]) -> bool {
        let [[a, c], [b, d]] = self.columns;
        let [s, t] = self.bounds;
        let [u, v] = self.objective;
        // Every product is at most 64*4096. Use the same k for the
        // primal point (x,y)/k and the dual point (m,n)/k.
        let [x, y, m, n] = [w[0], w[1], w[2], w[3]];
        a * x + b * y <= s * k
            && c * x + d * y <= t * k
            && u * k <= a * m + c * n
            && v * k <= b * m + d * n
            && u * x + v * y == s * m + t * n
    }

    pub(crate) fn certificate(&self, proposal: LpProposal) -> Option<Vec<i64>> {
        match proposal {
            LpProposal::Numerical(p) => self.recover(&p.values),
            #[cfg(feature = "symplex")]
            exact => exact.checked(4, |k, w| self.accepts(k, w)),
        }
    }

    fn recover(&self, candidate: &[f64]) -> Option<Vec<i64>> {
        if candidate.len() != 4 {
            return None;
        }
        let [[a, c], [b, d]] = self.columns;
        let accepts = |k, w: &[i64]| self.accepts(k, w);
        // When both rows and columns are tight, Cramer's rule gives a
        // common denominator for A and its transpose. This is just a hint:
        // other optima (including points on the axes) may need the scan.
        let det = (a * d - b * c).abs();
        if (2..=LIMIT).contains(&det)
            && let Some(mut cert) = recover_nonnegative(candidate, det..=det, accepts)
        {
            let common = cert.iter().copied().fold(0, gcd);
            for entry in &mut cert {
                *entry /= common;
            }
            return Some(cert);
        }
        recover_nonnegative(candidate, 1..=LIMIT, accepts)
    }

    pub fn search(&self, backend: &Backend) -> io::Result<Vec<i64>> {
        Ok(self
            .candidate(backend)?
            .and_then(|v| self.certificate(v))
            .unwrap_or_default())
    }

    pub fn prove(&self, backend: &Backend, airr: &Path) -> io::Result<()> {
        let witnesses = self.search(backend)?;
        let &[k, x, y, m, n] = witnesses.as_slice() else {
            return Err(io::Error::other(
                "no exact LP optimality certificate recovered",
            ));
        };
        let [[a, c], [b, d]] = self.columns;
        let [s, t] = self.bounds;
        let [u, v] = self.objective;
        let value = u * x + v * y;
        let divisor = gcd(value, k);
        let (num, den) = (value / divisor, k / divisor);
        // Check the displayed fraction, both points, and the two universal
        // bounds with no worker. The slacks instantiate existential goals.
        let source = format!(
            r#"{duality}
use airr_math::tactic::linarith
use std::proof::rfl

pub proof fn optimal()
    ensures ({u}*{x}+{v}*{y})*{den} == {num}*{k} &&
        (0 < {k} &&
         (({a}*{x}+{b}*{y} <= {s}*{k} && {c}*{x}+{d}*{y} <= {t}*{k}) &&
          (({u}*{k} <= {a}*{m}+{c}*{n} && {v}*{k} <= {b}*{m}+{d}*{n}) &&
           ({u}*{x}+{v}*{y} == {s}*{m}+{t}*{n} &&
            ((forall |i: Nat, j: Nat, r: Nat| 0 < r ->
                {a}*i+{b}*j <= {s}*r -> {c}*i+{d}*j <= {t}*r -> ({u}*i+{v}*j)*{k} <= ({u}*{x}+{v}*{y})*r) &&
             (forall |i: Nat, j: Nat, r: Nat| 0 < r ->
                {u}*r <= {a}*i+{c}*j -> {v}*r <= {b}*i+{d}*j -> ({s}*{m}+{t}*{n})*r <= ({s}*i+{t}*j)*{k}))))))
by {{
    apply(And::intro)
    rfl()
    apply(lp_certificate, {a}, {b}, {s}, {c}, {d}, {t}, {u}, {v}, {k}, {x}, {y}, {m}, {n})
    apply(Exists::intro, {row1})
    apply(Exists::intro, {row2})
    apply(And::intro)
    rfl()
    rfl()
    apply(Exists::intro, {col1})
    apply(Exists::intro, {col2})
    apply(And::intro)
    rfl()
    rfl()
    rfl()
    linarith()
}}
"#,
            duality = include_str!("proofs/duality.airr"),
            row1 = s * k - a * x - b * y,
            row2 = t * k - c * x - d * y,
            col1 = a * m + c * n - u * k,
            col2 = b * m + d * n - v * k,
        );
        crate::check_source(airr, "optimal", source)?;
        println!(
            "verified maximum {num}/{den}, primal ({x}/{k}, {y}/{k}), dual ({m}/{k}, {n}/{k})"
        );
        Ok(())
    }
}
