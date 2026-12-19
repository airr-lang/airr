//! Emit arithmetic proof steps only. The targets are fixed by the input
//! problem and matrix entries. LDL rows affect only the proof bodies.
use super::{Certificate, Correlation, Matrix, dot, gcd};
use crate::matrix::proof::{bound, equalities, split};
use std::fmt::Write;

const VECTOR: &str = "i: Nat, j: Nat, k: Nat, u: Nat, v: Nat, w: Nat";

fn form(diag: [String; 3], plus: [String; 3], minus: [String; 3]) -> [String; 2] {
    // At (i-u,j-v,k-w), separate products of like and unlike signs.
    // Put coefficients on the right so t*0 reduces definitionally to 0.
    // Omitting those products keeps dense three-row proofs within budget.
    let terms = |coefficients: &[String; 3], products: [&str; 3]| {
        coefficients
            .iter()
            .zip(products)
            .map(|(coefficient, product)| {
                if coefficient == "0" {
                    "0".to_owned()
                } else {
                    format!("({product})*{coefficient}")
                }
            })
            .collect::<Vec<_>>()
            .join("+")
    };
    let like = ["i*j+u*v", "i*k+u*w", "j*k+v*w"];
    let unlike = ["i*v+u*j", "i*w+u*k", "j*w+v*k"];
    [
        format!(
            "2*({}+{}+{})",
            terms(&diag, ["i*u", "j*v", "k*w"]),
            terms(&plus, unlike),
            terms(&minus, like)
        ),
        format!(
            "{}+2*({}+{})",
            terms(&diag, ["i*i+u*u", "j*j+v*v", "k*k+w*w"]),
            terms(&plus, like),
            terms(&minus, unlike)
        ),
    ]
}

impl Matrix {
    fn psd(&self, out: &mut String, name: &str) {
        let [a, b, c, x, y, z] = self.entries;
        let target = form(
            [a, b, c].map(|v| v.to_string()),
            [x, y, z].map(|v| split(v)[0].to_string()),
            [x, y, z].map(|v| split(v)[1].to_string()),
        );
        let proof = self.squares(&[["i", "u"], ["j", "v"], ["k", "w"]]);
        writeln!(out, "pub proof fn {name}({VECTOR})").unwrap();
        bound(out, target, self.scale, proof);
    }
}

impl Certificate {
    pub(super) fn value(&self, problem: Correlation) -> [i64; 2] {
        let num = dot(problem.diagonal, &self.slack.entries);
        let den = self.slack.denominator;
        let common = gcd(num, den);
        [num / common, den / common]
    }

    pub(super) fn source(&self, problem: Correlation) -> String {
        let mut out = String::from(include_str!("../proofs/ldl.airr"));
        out.push('\n');
        let [n, d] = self.value(problem);
        let [a, b, c] = problem.diagonal;
        let [[ap, an], [bp, bn], [cp, cn]] = problem.edges.map(split);
        let slack = &self.slack;
        let k = slack.denominator;
        let [p, q, t, l, m, o] = slack.entries;
        let [[lp, ln], [mp, mn], [op, on]] = [l, m, o].map(split);
        slack.psd(&mut out, "corr_dual");

        // Test an arbitrary feasible X against each LDL row of S.
        let [lo, hi] = form(
            problem.diagonal.map(|v| format!("({v}*r)")),
            ["x", "y", "z"].map(String::from),
            ["h", "l", "m"].map(String::from),
        );
        writeln!(
            out,
            "pub proof fn corr_upper(x: Nat, y: Nat, z: Nat, h: Nat, l: Nat, m: Nat, r: Nat)
    requires pos: 0 < r
    requires psd: forall |{VECTOR}| {lo} <= {hi}"
        )
        .unwrap();
        bound(
            &mut out,
            [
                format!("{d}*(2*({ap}*x+{bp}*y+{cp}*z+{an}*h+{bn}*l+{cn}*m))"),
                format!("{n}*r+{d}*(2*({ap}*h+{bp}*l+{cp}*m+{an}*x+{bn}*y+{cn}*z))"),
            ],
            slack.scale * (k / d),
            slack.tests(1),
        );

        equalities(
            &mut out,
            "corr_slack",
            [
                format!("{d} == {}+1", d - 1),
                format!("{k} == {}+1", k - 1),
                format!("{lp}+{ap}*{k} == {ln}+{an}*{k}"),
                format!("{mp}+{bp}*{k} == {mn}+{bn}*{k}"),
                format!("{op}+{cp}*{k} == {on}+{cn}*{k}"),
                format!("({a}*{p}+{b}*{q}+{c}*{t})*{d} == {n}*{k}"),
            ],
        );
        if let Some(primal) = &self.primal {
            primal.psd(&mut out, "corr_primal");
            // Test any feasible dual slack against the rows of X.
            let r = primal.denominator;
            let [lo, hi] = form(
                ["p", "q", "t"].map(String::from),
                [an, bn, cn].map(|v| format!("({v}*s)")),
                [ap, bp, cp].map(|v| format!("({v}*s)")),
            );
            writeln!(
                out,
                "pub proof fn corr_lower(p: Nat, q: Nat, t: Nat, s: Nat)
    requires pos: 0 < s
    requires psd: forall |{VECTOR}| {lo} <= {hi}"
            )
            .unwrap();
            bound(
                &mut out,
                [format!("{n}*s"), format!("{d}*({a}*p+{b}*q+{c}*t)")],
                primal.scale * r,
                primal.tests(d),
            );

            let [x, y, z, i, j, f] = primal.entries;
            let [[ip, im], [jp, jm], [fp, fm]] = [i, j, f].map(split);
            equalities(
                &mut out,
                "corr_trace",
                [
                    format!("{r} == {}+1", r - 1),
                    format!("{x} == {a}*{r}"),
                    format!("{y} == {b}*{r}"),
                    format!("{z} == {c}*{r}"),
                ],
            );
            equalities(
                &mut out,
                "corr_value",
                [format!(
                    "{d}*(2*({ap}*{ip}+{bp}*{jp}+{cp}*{fp}+{an}*{im}+{bn}*{jm}+{cn}*{fm})) == {n}*{r}+{d}*(2*({ap}*{im}+{bp}*{jm}+{cp}*{fm}+{an}*{ip}+{bn}*{jp}+{cn}*{fp}))"
                )],
            );
        }
        out
    }
}
