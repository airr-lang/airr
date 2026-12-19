//! Shared steps for the exact three- and four-dimensional trace proofs.
use super::Factored;
use std::fmt::Write;

// Signs are represented by two Nat sums. Never truncate a subtraction.
pub(crate) fn split(v: i64) -> [i64; 2] {
    [v.max(0), (-v).max(0)]
}

// The exact inequality and its positive scaling are inferred by AirR.
// ring() checks every coefficient of the weighted sum against that goal.
pub(crate) fn bound(out: &mut String, [left, right]: [String; 2], scale: i64, proof: String) {
    writeln!(
        out,
        "    ensures {left} <= {right}
by {{
    apply(combine, {left}, {right}, {scale}, {proof})
    apply(Exists::intro, {})
    simp_only()
    ring()
}}
",
        scale - 1
    )
    .unwrap();
}

impl<const T: usize, const R: usize> Factored<T, R> {
    fn sum(&self, scale: i64, divisor: i64, test: impl Fn(&[i64]) -> String) -> String {
        self.rows
            .iter()
            .map(|row| {
                format!(
                    "weighted({}, {})",
                    row[0] * scale / divisor,
                    test(&row[1..])
                )
            })
            .reduce(|l, r| format!("add_le_add({l}, {r})"))
            .unwrap_or_else(|| "Nat::le_refl(0)".to_owned())
    }

    pub(crate) fn squares(&self, variables: &[[&str; 2]]) -> String {
        self.sum(1, 1, |row| {
            let [a, b] = linear_parts(row, variables);
            format!("square_gap({a}, {b})")
        })
    }

    pub(crate) fn tests(&self, scale: i64) -> String {
        self.scaled_tests(scale, 1)
    }

    pub(crate) fn scaled_tests(&self, scale: i64, divisor: i64) -> String {
        self.sum(scale, divisor, |row| {
            let arguments = [0, 1]
                .into_iter()
                .flat_map(|side| row.iter().map(move |&x| split(x)[side].to_string()))
                .collect::<Vec<_>>()
                .join(", ");
            format!("psd({arguments})")
        })
    }
}

pub(crate) fn equalities(out: &mut String, name: &str, checks: impl IntoIterator<Item = String>) {
    // Keep the original conjunction for small certificates. A long
    // chain of And.intro would exceed the proof refinement depth.
    fn emit(parts: &[String], proof: &mut String, last: bool) -> String {
        if let [term] = parts {
            proof.push_str(if last {
                "    ring()\n"
            } else {
                "    simp_only()\n"
            });
            return term.clone();
        }
        proof.push_str("    apply(And::intro)\n");
        let k = if parts.len() > 24 { parts.len() / 2 } else { 1 };
        let left = emit(&parts[..k], proof, false);
        let right = emit(&parts[k..], proof, last);
        if k == 1 {
            format!("{left} && ({right})")
        } else {
            format!("({left}) && ({right})")
        }
    }
    let checks: Vec<_> = checks.into_iter().collect();
    assert!(!checks.is_empty());
    let mut proof = String::new();
    let statement = emit(&checks, &mut proof, true);
    writeln!(
        out,
        "pub proof fn {name}()\n    ensures {statement}\nby {{\n{proof}}}\n"
    )
    .unwrap();
}

pub(crate) fn linear_parts(row: &[i64], variables: &[[&str; 2]]) -> [String; 2] {
    [0, 1].map(|side| {
        row.iter()
            .copied()
            .zip(variables)
            .filter(|(v, _)| *v != 0)
            .map(|(v, names)| {
                let name = names[side ^ usize::from(v < 0)];
                if v.abs() == 1 {
                    name.to_owned()
                } else {
                    format!("{}*{name}", v.abs())
                }
            })
            .collect::<Vec<_>>()
            .join("+")
    })
}
