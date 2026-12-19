//! Exact certificates for max a*x+b*y on the nonnegative unit disk.
//! The Lorentz multiplier is (m,-p,-q)/k. Stationarity fixes the two
//! nonnegative bound multipliers at p/k-a and q/k-b.
use super::{Disk, DiskOutput};
use crate::Backend;
use std::{io, path::Path};

const MAX_DEN: i64 = 128;
const MAX_NUM: i64 = 128 * MAX_DEN;

impl Disk {
    pub fn search_cone(self, backend: &Backend) -> io::Result<Vec<i64>> {
        Ok(self
            .candidate(backend, DiskOutput::PrimalDual)?
            .and_then(|v| self.recover_cone(&v.values))
            .unwrap_or_default())
    }

    pub fn recover_cone(self, values: &[f64]) -> Option<Vec<i64>> {
        let &[_, _, lower_x, lower_y, time, zx, zy] = values else {
            return None;
        };
        if values.iter().any(|v| !(-128.0..=128.0).contains(v)) {
            return None;
        }
        let Self { a, b } = self;
        let mut best: Option<[i64; 4]> = None;
        for k in 1..=MAX_DEN {
            let round = |v: f64| (v * k as f64).round() as i64;
            let (p, q) = (round(-zx), round(-zy));
            let (sx, sy) = (round(lower_x), round(lower_y));
            if sx < 0 || sy < 0 || p != a * k + sx || q != b * k + sy {
                continue;
            }
            // Round the time component outwards, checking membership by
            // integer arithmetic. Keep the smallest proved ratio m/k.
            let norm = p * p + q * q;
            let mut m = round(time);
            if m < 0 {
                continue;
            }
            if m * m < norm {
                m += 1;
            }
            if m > MAX_NUM || m * m < norm {
                continue;
            }
            if best.is_none_or(|[den, num, _, _]| m * den < num * k) {
                best = Some([k, m, p, q]);
            }
            if m * m == (a * a + b * b) * k * k {
                break;
            }
        }
        let dual @ [k, m, _, _] = best?;
        let mut cert = dual.to_vec();
        // Reuse the disk point recovery, independently of the dual rounding.
        // No attained value is exported unless the *same* dual has zero gap.
        if let Some(point) = self.recover(&values[..2])
            && let &[_, x, y, r] = point.as_slice()
            && (a * x + b * y) * k == m * r
        {
            cert.extend([x, y, r]);
        }
        Some(cert)
    }

    // Bind every printed numeral in a proposition and check it in the strict
    // project with no worker attached. Only an attained bound is a maximum.
    pub fn prove_cone(self, backend: &Backend, airr: &Path) -> io::Result<()> {
        let result = self.search_cone(backend)?;
        let &[k, m, p, q, ref point @ ..] = result.as_slice() else {
            return Err(io::Error::other("no exact SOCP dual bound recovered"));
        };
        let Self { a, b } = self;
        let upper = format!(
            r#"0 < {k} &&
        (({a}*{k} <= {p} && {b}*{k} <= {q}) &&
         ({p}*{p}+{q}*{q} <= {m}*{m} &&
          (forall |i: Nat, j: Nat, s: Nat| 0 < s ->
              i*i+j*j <= s*s -> ({a}*i+{b}*j)*{k} <= {m}*s)))"#
        );
        let mut slacks = vec![k - 1, p - a * k, q - b * k, m * m - p * p - q * q];
        let args = format!("{a}, {b}, {k}, {m}, {p}, {q}");
        let (goal, rule, value) = match *point {
            [] => (
                upper,
                format!("check_upper, {args}"),
                format!("upper bound {m}/{k}"),
            ),
            [x, y, r] => {
                slacks.extend([r - 1, r * r - x * x - y * y]);
                let goal = format!(
                    r#"({upper}) &&
        ((0 < {r} && ({x}*{x}+{y}*{y} <= {r}*{r} && ({a}*{x}+{b}*{y})*{k} == {m}*{r})) &&
         (forall |l: Nat, t: Nat, u: Nat, v: Nat| 0 < l ->
             {a}*l <= u -> {b}*l <= v -> u*u+v*v <= t*t -> {m}*l <= t*{k}))"#
                );
                (
                    goal,
                    format!("check_optimal, {args}, {x}, {y}, {r}"),
                    format!("maximum {m}/{k} at ({x}/{r}, {y}/{r})"),
                )
            }
            _ => return Err(io::Error::other("invalid SOCP certificate size")),
        };
        let mut source = format!(
            r#"{lorentz}
pub proof fn certified()
    ensures {goal}
by {{
    apply({rule})
"#,
            lorentz = include_str!("../proofs/lorentz.airr"),
        );
        for slack in slacks {
            source.push_str(&format!(
                "    apply(Exists::intro, {slack})\n    simp_only()\n"
            ));
        }
        if !point.is_empty() {
            source.push_str("    simp_only()\n");
        }
        source.push_str("}\n");
        crate::check_source(airr, "certified", source)?;
        println!("verified {value}, dual ({m}, {}, {})/{k}", -p, -q);
        Ok(())
    }
}
