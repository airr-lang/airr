//! Independently prove arbitrarily small violations. No floating-point
//! quantities or search parameters occur in the exported proposition.
use super::*;
use crate::coupled::{
    inner,
    kernel::outer,
    reduction::{Approach, cross},
};

fn tolerance(row: &Row<Entries>, x: &[Signed; 10], r: &str) -> String {
    let [l, h] = row.sides(x, r);
    let forward = format!("(n+1)*({l}) <= (n+1)*({h})+{r}");
    if row.sense == Sense::Eq {
        format!("({forward}) && ((n+1)*({h}) <= (n+1)*({l})+{r})")
    } else {
        forward
    }
}

impl Approach {
    fn coordinates(&self, t: &str) -> [(i64, String); 4] {
        let Self { a, b, v, scale, .. } = *self;
        // Use the sign of the leading term. Scale was chosen so that the
        // intercept has the same sign or is zero, even on an overlap.
        std::array::from_fn(|i| {
            let start = v * a[i];
            let slope = scale * b[i];
            if slope == 0 {
                (start.signum(), start.abs().to_string())
            } else if start == 0 {
                let magnitude = if b[i].abs() == 1 {
                    t.to_owned()
                } else {
                    format!("({}*{t})", b[i].abs())
                };
                (slope.signum(), magnitude)
            } else if start + slope == 0 {
                (slope.signum(), format!("(n*{})", slope.abs()))
            } else {
                (
                    slope.signum(),
                    format!("({}+n*{})", (start + slope).abs(), slope.abs()),
                )
            }
        })
    }

    fn numerator(&self, coord: &[(i64, String); 4]) -> [Signed; 10] {
        let Self { a, b, v, .. } = *self;
        let mut x = std::array::from_fn(|h| ["(0)".into(), if h < 4 { "0" } else { "(0)" }.into()]);
        for (entry, (i, j)) in x.iter_mut().zip(indices(4)) {
            let sign = coord[i].0 * coord[j].0;
            if sign != 0 {
                entry[usize::from(sign < 0)] = if i == j && b[i] == 0 {
                    format!("({})", (v * a[i]).pow(2))
                } else if coord[i].1 == "1" {
                    format!("({})", coord[j].1)
                } else if coord[j].1 == "1" {
                    format!("({})", coord[i].1)
                } else {
                    format!("({}*{})", coord[i].1, coord[j].1)
                };
            }
        }
        x
    }

    pub(super) fn prove(&self, out: &mut String, p: &Coupled) {
        witness::rules(out);
        let Self { a, b, v, k, scale } = *self;
        let t = if scale == 1 {
            "(n+1)".to_owned()
        } else {
            format!("((n+1)*{scale})")
        };
        let r = format!("({k}*{t})");
        let mut coord = self.coordinates(&t);
        let x = self.numerator(&coord);
        // Keep the rank-one identity independent of n. In particular,
        // never expand the same affine expression in every cross term.
        let mut args = Vec::new();
        for (i, (_, magnitude)) in coord.iter_mut().enumerate() {
            if b[i] == 0 {
                continue;
            }
            // Repeated coordinates share one parameter even for opposite signs.
            let index = args.iter().position(|m| m == magnitude).unwrap_or_else(|| {
                args.push(magnitude.clone());
                args.len() - 1
            });
            *magnitude = format!("c{index}");
        }
        let params = (0..args.len())
            .map(|i| format!("c{i}: Nat"))
            .collect::<Vec<_>>()
            .join(", ");
        let args = args.join(",");
        let symbolic = self.numerator(&coord);
        let [left, right] = [0, 1].map(|s| {
            coord
                .iter()
                .enumerate()
                .filter(|(_, (sign, _))| *sign != 0)
                .map(|(i, (sign, m))| format!("{m}*{}", COORDS[i][s ^ usize::from(*sign < 0)]))
                .collect::<Vec<_>>()
                .join("+")
        });
        writeln!(out, "proof fn trace4_rank({params}, {VECTOR})").unwrap();
        bound(
            out,
            witness::quadratic(&symbolic),
            1,
            format!("square_gap({left},{right})"),
        );

        let start = outer(a);
        let mixed = cross(a, b);
        let growth = outer(b);
        let mut checks = vec![];
        let mut proofs = vec![];
        let vars = primal_variables();
        for (h, row) in p.rows.iter().enumerate() {
            checks.push(tolerance(row, &vars, "r"));
            proofs.push(format!("trace4_close{h}(n)"));
            writeln!(
                out,
                "proof fn trace4_close{h}(n: Nat)\n    ensures {}\nby {{",
                tolerance(row, &x, &r)
            )
            .unwrap();
            if row.sense == Sense::Eq {
                out.push_str("    apply(And::intro)\n");
            }
            // r + (n+1)(rhs*r - <A,X_num>) is a polynomial in t with
            // nonnegative coefficients after factoring out n+1.
            for sign in [1, -1].into_iter().filter(|&s| row.permits(s)) {
                let base = k * scale - sign * inner(&row.a, &start) * v * v;
                let linear = sign * (row.rhs * k - inner(&row.a, &mixed) * v);
                let square = -sign * inner(&row.a, &growth);
                writeln!(
                    out,
                    "    apply(trace4_le, (n+1)*({base}+{t}*{linear}+{t}*{t}*{square}))\n    ring()"
                )
                .unwrap();
            }
            out.push_str("}\n\n");
        }
        let rows: Vec<_> = p.rows.iter().map(|row| tolerance(row, &x, &r)).collect();
        writeln!(
            out,
            "proof fn trace4_den(n: Nat)
    ensures 0 < {r}
by {{
    apply(trace4_lt, n*{}+{})
    ring()
}}

proof fn trace4_family(n: Nat)
    ensures {}
by {{
    apply(And::intro, trace4_den(n))
    apply(And::intro)
    intro(i,j,k,l,u,v,w,z)
    exact(trace4_rank({args},i,j,k,l,u,v,w,z))
    exact({})
}}
",
            k * scale,
            k * scale - 1,
            witness::statement(&x, &r, &rows),
            witness::tree(&proofs, true)
        )
        .unwrap();
        // Each existential introduction instantiates the entire row tree.
        // For wide inputs split after the ten positive parts so each
        // theorem stays within the refinement budget.
        let wide = p.rows.len() > 16;
        if wide {
            let mut half = vars.clone();
            for (var, value) in half.iter_mut().zip(&x) {
                var[0].clone_from(&value[0]);
            }
            let rows: Vec<_> = p
                .rows
                .iter()
                .map(|row| tolerance(row, &half, "r"))
                .collect();
            writeln!(
                out,
                "proof fn trace4_tail(n: Nat)
    ensures exists |h4: Nat, h5: Nat, h6: Nat, h7: Nat, h8: Nat, h9: Nat, r: Nat|
        {}
by {{",
                witness::statement(&half, "r", &rows)
            )
            .unwrap();
            for term in &x[4..] {
                writeln!(out, "    apply(Exists::intro, {})", term[1]).unwrap();
            }
            writeln!(
                out,
                "    apply(Exists::intro, {r})\n    exact(trace4_family(n))\n}}\n"
            )
            .unwrap();
        }
        writeln!(
            out,
            "pub proof fn trace4_approach(n: Nat)
    ensures exists |{XS}, r: Nat|
        {}
by {{",
            witness::statement(&vars, "r", &checks)
        )
        .unwrap();
        if wide {
            for term in &x {
                writeln!(out, "    apply(Exists::intro, {})", term[0]).unwrap();
            }
            out.push_str("    exact(trace4_tail(n))\n}\n");
        } else {
            witness::introduce(out, &x, &r);
            out.push_str("    exact(trace4_family(n))\n}\n");
        }
    }
}
