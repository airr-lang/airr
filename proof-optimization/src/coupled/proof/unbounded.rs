//! The exported proposition quantifies over the matrix entries themselves.
//! Neither the solver's ray nor the starting point occurs in its statement.
use super::*;
use crate::coupled::{Path, inner};

use super::witness::{quadratic, tree};

fn condition(row: &Row<Entries>, x: &[Signed; 10], r: &str) -> String {
    let [a, b] = row.sides(x, r);
    let op = if row.sense == Sense::Eq { "==" } else { "<=" };
    format!("{a} {op} {b}")
}

fn feasible(p: &Coupled, x: &[Signed; 10], r: &str) -> String {
    let rows = p
        .rows
        .iter()
        .map(|row| condition(row, x, r))
        .collect::<Vec<_>>();
    witness::statement(x, r, &rows)
}

impl Path {
    fn at(&self, t: &str) -> [Signed; 10] {
        std::array::from_fn(|j| {
            std::array::from_fn(|side| {
                if j < 4 && side == 1 {
                    return "0".into();
                }
                let a = split(self.start.entries[j])[side];
                let b = split(self.step.entries[j])[side];
                // Keep zero coefficients in the quadratic form, matching
                // substitution into the existentially quantified matrix.
                if b == 0 {
                    format!("({a})")
                } else {
                    format!("({a}+({t})*{b})")
                }
            })
        })
    }

    fn path_proof(&self, out: &mut String, p: &Coupled) {
        let r = self.start.denominator;
        let x = self.at("t");
        let path = quadratic(&x);
        let start = form(&self.start.entries.map(literal), true);
        let step = form(&self.step.entries.map(literal), true);
        for (i, side) in ["negative", "positive"].iter().enumerate() {
            writeln!(
                out,
                "proof fn trace4_{side}(t: Nat, {VECTOR})
    ensures {} == ({})+t*({})
by {{ ring() }}
",
                path[i], start[i], step[i]
            )
            .unwrap();
        }
        writeln!(
            out,
            "proof fn trace4_sum(t: Nat, {VECTOR})
    ensures {} <= {}
by {{
    rw(trace4_negative(t,i,j,k,l,u,v,w,z), trace4_positive(t,i,j,k,l,u,v,w,z))
    exact(add_le_add(trace4_start(i,j,k,l,u,v,w,z), weighted(t, trace4_step(i,j,k,l,u,v,w,z))))
}}
",
            path[0], path[1]
        )
        .unwrap();
        let mut lines = Vec::new();
        for (i, row) in p.rows.iter().enumerate() {
            writeln!(
                out,
                "proof fn trace4_line{i}(t: Nat)\n    ensures {}\nby {{",
                condition(row, &x, &r.to_string())
            )
            .unwrap();
            if row.sense != Sense::Eq {
                let start = row.residual(&self.start.entries, r);
                let step = row.residual(&self.step.entries, 0);
                writeln!(out, "    apply(trace4_le, {start}+t*{step})").unwrap();
            }
            writeln!(out, "    ring()\n}}\n").unwrap();
            lines.push(format!("trace4_line{i}(t)"));
        }
        writeln!(
            out,
            "proof fn trace4_path(t: Nat)
    ensures {}
by {{
    apply(And::intro)
    apply(trace4_lt, {})
    ring()",
            feasible(p, &x, &r.to_string()),
            r - 1
        )
        .unwrap();
        if !lines.is_empty() {
            writeln!(out, "    apply(And::intro)").unwrap();
        }
        writeln!(
            out,
            "    intro(i,j,k,l,u,v,w,z)\n    exact(trace4_sum(t,i,j,k,l,u,v,w,z))"
        )
        .unwrap();
        if !lines.is_empty() {
            writeln!(out, "    exact({})", tree(&lines, true)).unwrap();
        }
        writeln!(out, "}}\n").unwrap();
    }

    pub(in crate::coupled) fn source(&self, p: &Coupled) -> String {
        let mut out = prelude();
        witness::rules(&mut out);
        psd(&mut out, "trace4_start", &self.start);
        psd(&mut out, "trace4_step", &self.step);
        self.path_proof(&mut out, p);

        // For the rational threshold (a-b)/(d+1), choose t so the signed
        // objective numerator is at least a*r + 1, even from a loss.
        let r = self.start.denominator;
        let [profit, loss] = split(inner(&p.cost, &self.start.entries));
        let extra = inner(&p.cost, &self.step.entries) - 1;
        let t = format!("a*{r}+{loss}+1");
        let point = self.at(&t);
        let [pos, neg] = pair(p.cost, &point);
        writeln!(
            out,
            "proof fn trace4_above(a: Nat, b: Nat, d: Nat)
    ensures a*{r}+(d+1)*({neg}) < b*{r}+(d+1)*({pos})
by {{
    apply(trace4_lt, b*{r}+d*(a*{r}+1)+(d+1)*({profit}+({t})*{extra}))
    ring()
}}
"
        )
        .unwrap();
        let x = primal_variables();
        let [pos, neg] = pair(p.cost, &x);
        writeln!(
            out,
            "pub proof fn trace4_unbounded(a: Nat, b: Nat, d: Nat)
    ensures exists |{XS}, r: Nat|
        (a*r+(d+1)*({neg}) < b*r+(d+1)*({pos})) && ({})
by {{",
            feasible(p, &x, "r")
        )
        .unwrap();
        witness::introduce(&mut out, &point, &r.to_string());
        writeln!(
            out,
            "    apply(And::intro)
    exact(trace4_above(a,b,d))
    exact(trace4_path({t}))
}}
"
        )
        .unwrap();
        out
    }
}
