//! Maximize <C,X> for X PSD with <diag(u,v),X> = 1.
//! C is the symmetric matrix with entries (a,b,c). A dual certificate
//! is t = m/k with k*(t*diag(u,v)-C) = [[p,-b*k],[-b*k,q]] PSD.
use crate::{
    Backend,
    backends::Proposal,
    lp::{LIMIT, recover_nonnegative},
};
use std::{io, path::Path};

const DUAL_DEN: i64 = 128;
const DUAL_NUM: i64 = 128 * DUAL_DEN;

#[derive(Clone, Copy)]
pub(crate) struct Spectral {
    pub u: i64,
    pub v: i64,
    pub a: i64,
    pub b: i64,
    pub c: i64,
}

impl Spectral {
    pub fn parse(data: &[i64]) -> io::Result<Self> {
        let &[u @ 1..=8, v @ 1..=8, a @ 0..=64, b @ 0..=64, c @ 0..=64] = data else {
            return Err(io::Error::other(
                "expected two trace weights in 1..=8 and three objective entries in 0..=64",
            ));
        };
        Ok(Self { u, v, a, b, c })
    }

    pub fn candidate(self, backend: &Backend) -> io::Result<Option<Proposal>> {
        let solve = backend.spectral.ok_or_else(|| {
            io::Error::other(format!(
                "{} has no SDP backend, enable clarabel-sdp or mosek",
                backend.name
            ))
        })?;
        solve(self).map_err(io::Error::other)
    }

    pub fn search(self, backend: &Backend) -> io::Result<Vec<i64>> {
        Ok(self
            .candidate(backend)?
            .and_then(|v| self.recover(&v.values))
            .unwrap_or_default())
    }

    pub fn recover(self, values: &[f64]) -> Option<Vec<i64>> {
        let &[_, _, _, t, left, cross, right] = values else {
            return None;
        };
        if values.iter().any(|v| !(-1024.0..=1024.0).contains(v)) {
            return None;
        }
        let Self { u, v, a, b, c } = self;
        let mut best: Option<[i64; 4]> = None;
        for k in 1..=DUAL_DEN {
            let round = |value: f64| (value * k as f64).round() as i64;
            let w = b * k;
            let mut m = round(t);
            // Recover t from the equality row and independently from each
            // diagonal of the PSD multiplier. Its off-diagonal must be -b.
            if m < 0
                || round(cross) != -w
                || round((left + a as f64) / u as f64) != m
                || round((right + c as f64) / v as f64) != m
            {
                continue;
            }
            // Round outward by one step if needed. Recompute the slack
            // from the original objective so stationarity is exact.
            let (mut p, mut q) = (u * m - a * k, v * m - c * k);
            if p < 0 || q < 0 || p * q < w * w {
                m += 1;
                p += u;
                q += v;
            }
            if m > DUAL_NUM || p < 0 || q < 0 || p * q < w * w {
                continue;
            }
            if best.is_none_or(|[den, num, _, _]| m * den < num * k) {
                best = Some([k, m, p, q]);
            }
            // Positive trace weights make a singular feasible slack tight.
            if p * q == w * w {
                break;
            }
        }
        let dual @ [k, m, p, q] = best?;
        let mut cert = dual.to_vec();
        // A positive definite slack precludes equality. A singular one
        // still needs a feasible matrix with exactly the same value.
        if p * q == (b * k).pow(2) {
            let accepts = |r: i64, xyz: &[i64]| {
                let [x, y, z] = [xyz[0], xyz[1], xyz[2]];
                u * x + v * z == r && y * y <= x * z && (a * x + 2 * b * y + c * z) * k == m * r
            };
            // Zero slack means every feasible X is optimal. In this case
            // use I/(u+v) so the certificate is independent of tie breaking.
            if p == 0 && q == 0 && accepts(u + v, &[1, 0, 1]) {
                cert.extend([u + v, 1, 0, 1]);
            } else if let Some(point) = recover_nonnegative(&values[..3], 1..=LIMIT, accepts) {
                cert.extend(point);
            }
        }
        Some(cert)
    }

    pub fn prove(self, backend: &Backend, airr: &Path) -> io::Result<()> {
        let result = self.search(backend)?;
        let &[k, m, p, q, ref point @ ..] = result.as_slice() else {
            return Err(io::Error::other("no exact SDP dual bound recovered"));
        };
        let Self { u, v, a, b, c } = self;
        let upper = format!(
            r#"0 < {k} &&
        (({a}*{k}+{p} == {u}*{m} && {c}*{k}+{q} == {v}*{m}) &&
         (({b}*{k})*({b}*{k}) <= {p}*{q} &&
           (forall |d: Nat, f: Nat, g: Nat, h: Nat, s: Nat| 0 < s ->
               {u}*d + {v}*g == s -> f*f + h*h <= 2*(f*h) + d*g ->
               ({a}*d + 2*{b}*f + {c}*g)*{k} <= {m}*s + 2*({b}*{k})*h)))"#
        );
        let args = format!("{u}, {v}, {a}, {b}, {c}, {k}, {m}, {p}, {q}");
        let mut goals = vec![Some(k - 1), None, None, Some(p * q - (b * k).pow(2))];
        let (goal, rule, value) = match *point {
            [] => (
                upper,
                format!("check_sdp_bound, {args}"),
                format!("upper bound {m}/{k}"),
            ),
            [r, x, y, z] => {
                goals.extend([Some(r - 1), None, Some(x * z - y * y), None]);
                let goal = format!(
                    r#"({upper}) &&
        ((0 < {r} && ({u}*{x} + {v}*{z} == {r} && ({y}*{y} <= {x}*{z} &&
           ({a}*{x} + 2*{b}*{y} + {c}*{z})*{k} == {m}*{r}))) &&
         (forall |l: Nat, t: Nat, i: Nat, j: Nat| 0 < l ->
             {a}*l+i == {u}*t -> {c}*l+j == {v}*t -> ({b}*l)*({b}*l) <= i*j -> {m}*l <= t*{k}))"#
                );
                (
                    goal,
                    format!("check_sdp_optimum, {args}, {r}, {x}, {y}, {z}"),
                    format!("maximum {m}/{k}, X = [[{x},{y}],[{y},{z}]]/{r}"),
                )
            }
            _ => return Err(io::Error::other("invalid SDP witness size")),
        };
        let mut source = format!(
            r#"{psd}
pub proof fn certified()
    ensures {goal}
by {{
    apply({rule})
"#,
            psd = include_str!("proofs/psd.airr"),
        );
        for goal in goals {
            if let Some(slack) = goal {
                source.push_str(&format!("    apply(Exists::intro, {slack})\n"));
            }
            source.push_str("    simp_only()\n");
        }
        source.push_str("}\n");
        crate::check_source(airr, "certified", source)?;
        let off = -b * k;
        println!("verified {value}, dual slack [[{p},{off}],[{off},{q}]]/{k}");
        Ok(())
    }
}
