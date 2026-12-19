//! A nonpositive PSD test along v forces Xv = 0. Only instantiate
//! the components used by a later elimination or the contradiction.
use super::*;
use crate::coupled::kernel::{Kernel, Vector, component, outer};

fn vector(v: Vector, offset: Option<(usize, bool)>) -> String {
    [0, 1]
        .into_iter()
        .flat_map(|side| {
            v.into_iter().enumerate().map(move |(j, value)| {
                let Some((q, negate)) = offset else {
                    return split(value)[side].to_string();
                };
                let weight = split(if negate { -value } else { value })[side];
                let base = i64::from(side == 0 && j == q);
                if weight == 0 {
                    base.to_string()
                } else if weight == 1 && base == 0 {
                    "t".to_owned()
                } else {
                    format!("({base}+{weight}*t)")
                }
            })
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn products(v: Vector) -> [Signed; 4] {
    let x = primal_variables();
    std::array::from_fn(|q| linear(component(v, q), &x))
}

fn kernel(out: &mut String, main: &mut String, step: usize, v: Vector, q: usize, psd: &str) {
    let [p, m] = pair(outer(v), &primal_variables());
    let [a, b] = linear(component(v, q), &primal_variables());
    // Cancel t² vᵀXv at e_q ± tv for arbitrary t. Substitute x_q+1
    // only after ring normalization to keep dense tests small.
    let mut tests = vec![];
    for (negative, l, h) in [(true, &a, &b), (false, &b, &a)] {
        let name = format!("trace4_polar{}", 8 * step + 2 * q + tests.len());
        writeln!(
            out,
            "proof fn {name}({XS}, t: Nat)
    requires psd: {psd}
    requires null: {p} <= {m}"
        )
        .unwrap();
        test_bound(
            out,
            [format!("2*t*({l})"), format!("x{q}+2*t*({h})")],
            1,
            format!(
                "add_le_add(psd({}), weighted(t*t, null))",
                vector(v, Some((q, negative)))
            ),
        );
        tests.push(format!("{name}({ARGS},x{q}+1,psd,test{step})"));
    }
    writeln!(
        main,
        "    rel{step}_{q}: {a} == {b} := trace4_zero_pair({a},{b},x{q},{})",
        tests.join(",")
    )
    .unwrap();
}

impl Kernel {
    pub(super) fn emit(&self, out: &mut String, main: &mut String, p: &Coupled, psd: &str) {
        let x = primal_variables();
        let steps = self
            .steps
            .iter()
            .map(|(v, s)| (Some(*v), s))
            .chain(std::iter::once((None, &self.conflict)));
        for (step, (pivot, c)) in steps.enumerate() {
            writeln!(
                out,
                "proof fn trace4_elim{step}({XS}, r: Nat)\n    requires psd: {psd}"
            )
            .unwrap();
            let mut args = format!("{ARGS},r,psd");
            let mut terms = vec![];
            for (i, (row, &y)) in p.rows.iter().zip(&c.rows).enumerate() {
                if y != 0 {
                    premise(out, i, row, &x);
                    write!(args, ",row{i}").unwrap();
                    terms.push(weighted_row(i, row.sense, y, y.abs()));
                }
            }
            for (i, (relations, (v, _))) in c.relations.iter().zip(&self.steps).enumerate() {
                for (q, (&w, [a, b])) in relations.iter().zip(products(*v)).enumerate() {
                    if w == 0 {
                        continue;
                    }
                    let name = format!("rel{i}_{q}");
                    writeln!(out, "    requires {name}: {a} == {b}").unwrap();
                    write!(args, ",{name}").unwrap();
                    let h = if w > 0 {
                        name
                    } else {
                        format!("Eq::symm({name})")
                    };
                    terms.push(format!("trace_weight({}, {h})", w.abs()));
                }
            }
            // All squares except the chosen pivot are nonnegative by PSD.
            for &(v, w) in c.squares.iter().skip(usize::from(pivot.is_some())) {
                terms.push(format!("weighted({w}, psd({}))", vector(v, None)));
            }
            if let Some(v) = pivot {
                let [a, b] = pair(outer(v), &x);
                test_bound(out, [a.clone(), b.clone()], c.squares[0].1, sum(&terms));
                writeln!(
                    main,
                    "    test{step}: {a} <= {b} := trace4_elim{step}({args})"
                )
                .unwrap();
                for q in 0..4 {
                    if self.steps[step + 1..]
                        .iter()
                        .map(|(_, c)| c)
                        .chain(std::iter::once(&self.conflict))
                        .any(|next| next.relations[step][q] != 0)
                    {
                        kernel(out, main, step, v, q, psd);
                    }
                }
            } else {
                test_bound(
                    out,
                    ["r".into(), "0".into()],
                    -p.objective(&c.rows),
                    sum(&terms),
                );
                writeln!(
                    main,
                    "    apply(lt_irrefl, 0)
    exact(Nat::lt_of_lt_of_le(pos, trace4_elim{step}({args})))
}}\n"
                )
                .unwrap();
            }
        }
    }
}
