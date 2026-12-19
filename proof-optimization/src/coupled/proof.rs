//! Translate signed trace products into equalities between Nat sums.
//! Only the proof bodies depend on the chosen LDL rows.
use super::{Certificate, Coupled, Entries, Matrix, Row, Sense, Separator};
use crate::matrix::{
    indices,
    proof::{bound, equalities, linear_parts, split},
};
use std::fmt::Write;
mod approach;
mod blocks;
mod reduction;
mod unbounded;
mod witness;

const VECTOR: &str = "i: Nat, j: Nat, k: Nat, l: Nat, u: Nat, v: Nat, w: Nat, z: Nat";
const COORDS: [[&str; 2]; 4] = [["i", "u"], ["j", "v"], ["k", "w"], ["l", "z"]];

type Signed = [String; 2];

fn literal(x: i64) -> Signed {
    split(x).map(|v| v.to_string())
}

fn add(a: &Signed, b: &Signed) -> Signed {
    std::array::from_fn(|i| format!("({})+({})", a[i], b[i]))
}

// Right multiplication by zero and addition of zero reduce definitionally.
// Keep the leading zero so that dropping any zero coefficient preserves
// the same term as a full dot product in the independent Lean checker.
fn linear(coefficients: impl IntoIterator<Item = i64>, vars: &[Signed]) -> Signed {
    // The ten matrix entries always stay together. Longer sums only occur
    // in the closed certificate, where parentheses don't affect reduction.
    let mut coefficients = coefficients.into_iter();
    vars.chunks(10)
        .map(|group| {
            let mut result = literal(0);
            for (x, a) in group.iter().zip(&mut coefficients) {
                for side in 0..2 {
                    let term = &x[side ^ usize::from(a < 0)];
                    if a != 0 && term != "0" {
                        write!(result[side], "+{term}*{}", a.abs()).unwrap();
                    }
                }
            }
            result
        })
        .reduce(|a, b| add(&a, &b))
        .unwrap_or_else(|| literal(0))
}

impl Row<Entries> {
    // Orient every inequality as left <= right. This swaps both the
    // matrix product and the signed RHS for a lower bound.
    fn sides(&self, x: &[Signed; 10], r: &str) -> Signed {
        let [p, m] = pair(self.a, x);
        let [bp, bm] = split(self.rhs);
        let mut sides = [format!("{p}+{r}*{bm}"), format!("{m}+{r}*{bp}")];
        if self.sense == Sense::Ge {
            sides.swap(0, 1);
        }
        sides
    }
}

fn pair(mut a: Entries, x: &[Signed; 10]) -> Signed {
    for v in &mut a[4..] {
        *v *= 2;
    }
    linear(a, x)
}

// Evaluate at the signed vector (i-u,j-v,k-w,l-z). The two sides
// contain respectively the negative and positive monomials.
fn form(entries: &[Signed; 10], constant: bool) -> [String; 2] {
    form_at(entries, 0, constant)
}

fn form_at(entries: &[Signed], offset: usize, constant: bool) -> Signed {
    let mut result = ["0".to_owned(), "0".to_owned()];
    for ((i, j), coeff) in indices(4).skip(offset).zip(entries) {
        let [a, b] = COORDS[i];
        let [c, d] = COORDS[j];
        let products = if i == j {
            [format!("({a}*{a}+{b}*{b})"), format!("(2*({a}*{b}))")]
        } else {
            [
                format!("(2*({a}*{c}+{b}*{d}))"),
                format!("(2*({a}*{d}+{b}*{c}))"),
            ]
        };
        for (side, sum) in result.iter_mut().enumerate() {
            for (sign, value) in coeff.iter().enumerate() {
                if value != "0" {
                    let q = &products[side ^ sign];
                    if constant {
                        write!(sum, "+{q}*{value}").unwrap();
                    } else {
                        write!(sum, "+({value})*{q}").unwrap();
                    }
                }
            }
        }
    }
    let [p, m] = result;
    [m, p]
}

fn psd(out: &mut String, name: &str, matrix: &Matrix) {
    let [lo, hi] = form(&matrix.entries.map(literal), true);
    if matrix.rows.len() < 2 {
        writeln!(out, "pub proof fn {name}({VECTOR})").unwrap();
        bound(out, [lo, hi], matrix.scale, matrix.squares(&COORDS));
        return;
    }
    // Expanding the weighted squares produces the same extra terms
    // on both sides whenever opposite cross coefficients cancel. Prove
    // the two expansions separately, then cancel their common part.
    let mut extra = "0".to_owned();
    for (i, j) in indices(4).skip(4) {
        let mut totals = [0, 0];
        for row in &matrix.rows {
            let v = row[0] * row[i + 1] * row[j + 1];
            totals[usize::from(v < 0)] += v.abs();
        }
        let common = 2 * totals[0].min(totals[1]);
        if common > 0 {
            let [a, b] = COORDS[i];
            let [c, d] = COORDS[j];
            write!(extra, "+{common}*(({a}+{b})*({c}+{d}))").unwrap();
        }
    }
    let scale = matrix.scale;
    for (side, goal) in [("left", &lo), ("right", &hi)] {
        let terms = matrix
            .rows
            .iter()
            .map(|row| {
                let [x, y] = linear_parts(&row[1..], &COORDS);
                let expression = if side == "left" {
                    format!("2*(({x})*({y}))")
                } else {
                    format!("({x})*({x})+({y})*({y})")
                };
                format!("{}*({expression})", row[0])
            })
            .collect::<Vec<_>>()
            .join("+");
        writeln!(
            out,
            "proof fn {name}_{side}({VECTOR})
    ensures {terms} == {scale}*({goal})+({extra})
by {{ ring() }}
"
        )
        .unwrap();
    }
    writeln!(
        out,
        "pub proof fn {name}({VECTOR})
    ensures {lo} <= {hi}
by {{
    apply(trace_cancel, {lo}, {hi}, {scale}, {extra}, {})
    apply(Exists::intro, {})
    simp_only()
    exact({name}_left(i,j,k,l,u,v,w,z))
    exact({name}_right(i,j,k,l,u,v,w,z))
}}
",
        matrix.squares(&COORDS),
        scale - 1
    )
    .unwrap();
}

const XS: &str = "x0: Nat, x1: Nat, x2: Nat, x3: Nat, x4: Nat, x5: Nat, x6: Nat, x7: Nat, x8: Nat, x9: Nat, h4: Nat, h5: Nat, h6: Nat, h7: Nat, h8: Nat, h9: Nat";

fn test_bound(out: &mut String, [left, right]: Signed, scale: i64, proof: String) {
    if left == right {
        writeln!(
            out,
            "    ensures {left} <= {right}\nby {{ exact(Nat::le_refl({left})) }}\n"
        )
        .unwrap();
        return;
    }
    writeln!(
        out,
        "    ensures {left} <= {right}
by {{
    apply(combine, {left}, {right}, {scale}, {proof})
    apply(Exists::intro, {})
    simp_only()
    simp_only()
    ring()
}}
",
        scale - 1
    )
    .unwrap();
}

fn sum(terms: &[String]) -> String {
    if let [term] = terms {
        return term.clone();
    }
    let mid = if terms.len() > 5 {
        terms.len() / 2
    } else {
        terms.len() - 1
    };
    format!("add_le_add({}, {})", sum(&terms[..mid]), sum(&terms[mid..]))
}

fn premise(out: &mut String, i: usize, row: &Row<Entries>, x: &[Signed; 10]) {
    let [l, r] = row.sides(x, "r");
    let op = if row.sense == Sense::Eq { "==" } else { "<=" };
    writeln!(out, "    requires row{i}: {l} {op} {r}").unwrap();
}

fn weighted_row(i: usize, sense: Sense, y: i64, w: i64) -> String {
    if sense != Sense::Eq {
        format!("weighted({w}, row{i})")
    } else if y < 0 {
        format!("trace_weight({w}, Eq::symm(row{i}))")
    } else {
        format!("trace_weight({w}, row{i})")
    }
}

impl Coupled {
    // Entry j of sum y_i A_i - s C, with signed multipliers.
    fn column(&self, j: usize, y: &[Signed], s: &str) -> Signed {
        let [plus, minus] = linear(self.rows.iter().map(|row| row.a[j]), y);
        let [cp, cm] = split(self.cost[j]);
        [format!("{plus}+{s}*{cm}"), format!("{minus}+{s}*{cp}")]
    }

    fn gaps(&self, primal: &Matrix, d: i64, offset: usize) -> String {
        // Add |y_i| times each primal slack. Prove nonnegativity once
        // for the Nat sum, keeping the PSD tests at constant depth.
        let mut gaps = vec![];
        for (i, row) in self.rows.iter().enumerate() {
            let gap = row.residual(&primal.entries, primal.denominator);
            if row.sense != Sense::Eq && gap > 0 {
                let weight = d * primal.scale * gap;
                gaps.push(format!("{weight}*a{}", offset + i));
            }
        }
        gaps.join("+")
    }

    // The same PSD tests and weighted constraints prove both an upper
    // bound and the contradiction. Only the conclusion differs.
    fn combined_rows(
        &self,
        out: &mut String,
        name: &str,
        y: &[i64],
        slack: &Matrix,
        x: &[Signed; 10],
    ) -> (String, i64) {
        assert_eq!(y.len(), self.rows.len());
        let [lo, hi] = form(x, false);
        let (test, scale, common) = if slack.rows.len() >= 2 {
            writeln!(
                out,
                "proof fn trace4_inner({XS})
    requires psd: forall |{VECTOR}| {lo} <= {hi}"
            )
            .unwrap();
            // Pull a common multiplier out of the entire sum of
            // quadratic-form tests and signed trace equalities.
            let g = slack
                .entries
                .into_iter()
                .chain(y.iter().copied())
                .chain(slack.rows.iter().map(|row| row[0]))
                .fold(0, |g, v| super::gcd(g, v.abs()));
            let [a, b] = pair(slack.entries.map(|v| v / g), x);
            test_bound(out, [b, a], slack.scale, slack.scaled_tests(1, g));
            let test = "trace4_inner(x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,h4,h5,h6,h7,h8,h9,psd)";
            (test.to_owned(), 1, g)
        } else {
            (slack.tests(1), slack.scale, 1)
        };
        writeln!(
            out,
            "pub proof fn {name}({XS}, r: Nat)
    requires pos: 0 < r
    requires psd: forall |{VECTOR}| {lo} <= {hi}"
        )
        .unwrap();
        // <S,X> plus sum y_i (b_i r - <A_i,X>) is nonnegative.
        let mut terms = vec![test];
        for (i, (row, &y)) in self.rows.iter().zip(y).enumerate() {
            premise(out, i, row, x);
            if y != 0 {
                terms.push(weighted_row(i, row.sense, y, y.abs() * scale / common));
            }
        }
        let mut proof = sum(&terms);
        if common > 1 {
            proof = format!("weighted({common}, {proof})");
        }
        (proof, scale)
    }

    fn check_dual(&self, checks: &mut Vec<String>, y: &[Signed], slack: &Matrix, k: i64) {
        for (j, &entry) in slack.entries.iter().enumerate() {
            let [sp, sm] = split(entry);
            let [a, b] = if k == 0 {
                linear(self.rows.iter().map(|r| r.a[j]), y)
            } else {
                self.column(j, y, &k.to_string())
            };
            checks.push(format!("{sp}+({b}) == {sm}+({a})"));
        }
        for (row, [plus, minus]) in self.rows.iter().zip(y) {
            match row.sense {
                Sense::Eq => (),
                Sense::Le => checks.push(format!("{minus} == 0")),
                Sense::Ge => checks.push(format!("{plus} == 0")),
            }
        }
    }
}

fn primal_variables() -> [Signed; 10] {
    std::array::from_fn(|j| {
        [
            format!("x{j}"),
            if j < 4 {
                "0".to_owned()
            } else {
                format!("h{j}")
            },
        ]
    })
}

fn prelude() -> String {
    let mut out = String::from(include_str!("../proofs/ldl.airr"));
    out.push_str(
        "
pub proof fn trace_cancel(implicit l: Nat, implicit r: Nat, a: Nat, b: Nat, s: Nat, t: Nat)
    requires h: l <= r
    requires positive: exists |z: Nat| z+1 == s
    requires left: l == s*a+t
    requires right: r == s*b+t
    ensures a <= b
by {
    apply(cancel_pos, a, b, s)
    apply(Exists::elim, positive)
    intro(z, value)
    rw(value.symm())
    linarith()
    apply(le_of_add_le_add_right(b = t))
    rw(left.symm(), right.symm())
    exact(h)
}

pub proof fn trace_weight(implicit a: Nat, implicit b: Nat, w: Nat)
    requires h: a == b
    ensures w*a <= w*b
by { rw(h) exact(Nat::le_refl(w*b)) }

",
    );
    out
}

impl Separator {
    pub(super) fn source(&self, p: &Coupled) -> String {
        let mut out = String::from("use airr_math::Init::Prelude::lt_irrefl\n");
        out.push_str(&prelude());
        psd(&mut out, "trace4_separator", &self.matrix);
        let y: Vec<_> = self.y.iter().copied().map(literal).collect();
        let mut checks = vec![];
        p.check_dual(&mut checks, &y, &self.matrix, 0);
        let [a, b] = linear(p.rows.iter().map(|r| r.rhs), &y);
        let margin = -p.objective(&self.y);
        checks.push(format!("({a})+1+{} == {b}", margin - 1));
        equalities(&mut out, "trace4_ray", checks);

        // A feasible X/r would imply 0 <= <S,X> <= -margin*r.
        // Cancel the positive scale to obtain r <= 0, contradicting pos.
        let (proof, scale) = p.combined_rows(
            &mut out,
            "trace4_infeasible",
            &self.y,
            &self.matrix,
            &primal_variables(),
        );
        let factor = scale * margin;
        writeln!(
            out,
            "    ensures False
by {{
    apply(lt_irrefl, 0)
    apply(Nat::lt_of_lt_of_le, pos)
    apply(combine, r, 0, {factor}, {proof})
    apply(Exists::intro, {})
    simp_only()
    simp_only()
    ring()
}}
",
            factor - 1
        )
        .unwrap();
        out
    }
}

impl Certificate {
    fn upper(&self, out: &mut String, p: &Coupled) {
        let x = primal_variables();
        let (proof, scale) = p.combined_rows(out, "trace4_upper", &self.y, &self.slack, &x);
        let [n, d] = self.value(p);
        let [np, nm] = split(n);
        let [a, b] = pair(p.cost, &x);
        test_bound(
            out,
            [format!("{d}*({a})+r*{nm}"), format!("{d}*({b})+r*{np}")],
            scale * (self.slack.denominator / d),
            proof,
        );
    }

    fn lower(&self, out: &mut String, p: &Coupled, primal: &Matrix) {
        // Quantify over all feasible dual multipliers. Only equalities
        // have a free sign, so only those need a second Nat variable.
        let mut names: Vec<_> = (0..p.rows.len()).map(|i| format!("a{i}")).collect();
        let y: Vec<_> = p
            .rows
            .iter()
            .enumerate()
            .map(|(i, row)| {
                let a = format!("a{i}");
                match row.sense {
                    Sense::Eq => {
                        names.push(format!("b{i}"));
                        [a, format!("b{i}")]
                    }
                    Sense::Le => [a, "0".into()],
                    Sense::Ge => ["0".into(), a],
                }
            })
            .collect();
        names.push("s".to_owned());
        if p.rows.len() > blocks::ROWS {
            blocks::lower(out, p, primal, self.value(p), &names, &y);
            return;
        }
        let params = format!("{}: Nat", names.join(": Nat, "));
        let args = names.join(",");
        let entries = std::array::from_fn(|j| p.column(j, &y, "s"));
        let [lo, hi] = form(&entries, false);
        let [n, d] = self.value(p);
        let mut tests = if primal.rows.len() < 2 {
            primal.tests(d)
        } else {
            let mut tests = vec![];
            for (i, row) in primal.rows.iter().enumerate() {
                let mut v = [0; 10];
                for (e, (j, k)) in v.iter_mut().zip(indices(4)) {
                    *e = row[j + 1] * row[k + 1];
                }
                let [a, b] = linear(p.rows.iter().map(|r| super::inner(&r.a, &v)), &y);
                let [cp, cm] = split(super::inner(&p.cost, &v));
                writeln!(
                    out,
                    "proof fn trace4_test{i}({params})
    requires psd: forall |{VECTOR}| {lo} <= {hi}"
                )
                .unwrap();
                let point = [0, 1]
                    .into_iter()
                    .flat_map(|side| row[1..].iter().map(move |&x| split(x)[side].to_string()))
                    .collect::<Vec<_>>()
                    .join(",");
                test_bound(
                    out,
                    [format!("{b}+s*{cp}"), format!("{a}+s*{cm}")],
                    1,
                    format!("psd({point})"),
                );
                tests.push(format!(
                    "weighted({}, trace4_test{i}({args},psd))",
                    d * row[0]
                ));
            }
            tests
                .into_iter()
                .reduce(|l, r| format!("add_le_add({l}, {r})"))
                .unwrap()
        };
        let gaps = p.gaps(primal, d, 0);
        if !gaps.is_empty() {
            tests = format!("add_le_add({tests}, Nat::le_add_right(0, {gaps}))");
        }
        writeln!(
            out,
            "pub proof fn trace4_lower({params})
    requires pos: 0 < s
    requires psd: forall |{VECTOR}| {lo} <= {hi}"
        )
        .unwrap();
        let [np, nm] = split(n);
        let [a, b] = linear(p.rows.iter().map(|r| r.rhs), &y);
        test_bound(
            out,
            [format!("{d}*({b})+s*{np}"), format!("{d}*({a})+s*{nm}")],
            primal.scale * primal.denominator,
            tests,
        );
    }

    pub(super) fn source(&self, p: &Coupled) -> String {
        let mut out = prelude();
        let [n, d] = self.value(p);
        let [np, nm] = split(n);
        let k = self.slack.denominator;
        let y: Vec<_> = self.y.iter().copied().map(literal).collect();
        psd(&mut out, "trace4_dual", &self.slack);
        self.upper(&mut out, p);
        let mut checks = vec![format!("{d} == {}+1", d - 1), format!("{k} == {}+1", k - 1)];
        p.check_dual(&mut checks, &y, &self.slack, k);
        let [a, b] = linear(p.rows.iter().map(|r| r.rhs), &y);
        checks.push(format!("{d}*({a})+{k}*{nm} == {d}*({b})+{k}*{np}"));
        equalities(&mut out, "trace4_slack", checks);
        if let Some(primal) = &self.primal {
            psd(&mut out, "trace4_primal", primal);
            self.lower(&mut out, p, primal);
            let r = primal.denominator;
            let x = primal.entries.map(literal);
            let mut checks = vec![format!("{r} == {}+1", r - 1)];
            for (row, &v) in p.rows.iter().zip(&self.y) {
                let [l, h] = row.sides(&x, &r.to_string());
                if row.sense == Sense::Eq {
                    checks.push(format!("{l} == {h}"));
                } else {
                    // A Nat witness proves the inequality even if the
                    // multiplier is zero. Also check complementarity.
                    let gap = row.residual(&primal.entries, r).unsigned_abs();
                    checks.push(format!("{l}+{gap} == {h}"));
                    checks.push(format!("{gap}*{} == 0", v.abs()));
                }
            }
            equalities(&mut out, "trace4_rows", checks);
            let [a, b] = pair(p.cost, &x);
            equalities(
                &mut out,
                "trace4_value",
                [format!("{d}*({a})+{r}*{nm} == {d}*({b})+{r}*{np}")],
            );
        }
        out
    }
}
