//! Translate each elimination into a theorem over the original entries.
//! An eliminated off-diagonal x-h vanishes by x = h, not by x = h = 0.
use super::*;
use crate::coupled::{Reduction, reduction::Elimination};
mod kernel;

const ARGS: &str = "x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,h4,h5,h6,h7,h8,h9";

// For a zero diagonal p, test (x_q+1)e_p ± e_q. The signed coordinates
// let both signs use exactly the same universally quantified PSD premise.
fn zero_pair(out: &mut String, entry: usize, p: usize, q: usize, psd: &str) {
    writeln!(
        out,
        "proof fn trace4_zero{entry}({XS})
    requires psd: {psd}
    requires diag: x{p} == 0
    ensures x{entry} == h{entry}
by {{
    apply(trace4_zero_pair, x{entry}, h{entry}, x{q})"
    )
    .unwrap();
    let t = format!("x{q}+1");
    for (side, a, b) in [(4, "x", "h"), (0, "h", "x")] {
        let mut v = ["0"; 8];
        v[q] = "1";
        v[side + p] = &t;
        writeln!(
            out,
            "    apply(combine, 2*({t})*{a}{entry}, x{q}+2*({t})*{b}{entry}, 1, psd({}))
    apply(Exists::intro, 0)
    simp_only()
    rw(diag)
    simp_only()
    ring()",
            v.join(",")
        )
        .unwrap();
    }
    out.push_str("}\n\n");
}

impl Reduction {
    pub(in crate::coupled) fn source(&self, p: &Coupled) -> String {
        let mut out = String::from("use airr_math::Init::Prelude::zero_le\n");
        out.push_str(&prelude());
        out.push_str(include_str!("../../proofs/zero_row.airr"));
        out.push_str("\n\n");
        let x = primal_variables();
        let [lo, hi] = form(&x, false);
        let psd = format!("forall |{VECTOR}| {lo} <= {hi}");
        let mut main = format!(
            "pub proof fn trace4_reduced({XS}, r: Nat)
    requires pos: 0 < r
    requires psd: {psd}\n"
        );
        for (i, row) in p.rows.iter().enumerate() {
            premise(&mut main, i, row, &x);
        }
        main.push_str("    ensures False\nby {\n");

        match &self.proof {
            Elimination::Diagonal { zeros, conflict } => {
                let steps = zeros
                    .iter()
                    .map(|(i, y)| (Some(*i), y.as_slice()))
                    .chain(std::iter::once((None, conflict.as_slice())));
                diagonal(&mut out, &mut main, p, &psd, steps);
            }
            Elimination::Kernel(proof) => proof.emit(&mut out, &mut main, p, &psd),
        }
        out.push_str(&main);
        if let Some(path) = &self.approach {
            path.prove(&mut out, p);
        }
        out
    }
}

fn diagonal<'a>(
    out: &mut String,
    main: &mut String,
    p: &Coupled,
    psd: &str,
    steps: impl Iterator<Item = (Option<usize>, &'a [i64])>,
) {
    let x = primal_variables();
    let mut known = [false; 10];
    for (step, (pivot, y)) in steps.enumerate() {
        let mut a = p.slack(0, y);
        let mut proof = format!("proof fn trace4_elim{step}({XS}, r: Nat)\n");
        let mut args = format!("{ARGS},r");
        let mut terms = vec![];
        for (i, (row, &w)) in p.rows.iter().zip(y).enumerate() {
            if w != 0 {
                premise(&mut proof, i, row, &x);
                write!(args, ",row{i}").unwrap();
                terms.push(weighted_row(i, row.sense, w, w.abs()));
            }
        }

        // Only project entries already justified by previous steps.
        let mut rewrites = vec![];
        for (h, (i, j)) in indices(4).enumerate() {
            if a[h] == 0 || !(known[i] || known[j]) {
                continue;
            }
            let other = if i == j { "0".into() } else { format!("h{h}") };
            if !known[h] {
                let (p, q) = if known[i] { (i, j) } else { (j, i) };
                zero_pair(out, h, p, q, psd);
                writeln!(
                    main,
                    "    z{h}: x{h} == {other} := trace4_zero{h}({ARGS},psd,z{p})"
                )
                .unwrap();
                known[h] = true;
            }
            writeln!(proof, "    requires z{h}: x{h} == {other}").unwrap();
            write!(args, ",z{h}").unwrap();
            rewrites.push(format!("z{h}"));
            a[h] = 0;
        }
        let (target, scale) = match pivot {
            Some(i) => {
                let scale = a[i];
                a[i] = 0;
                (format!("x{i}"), scale)
            }
            None => ("r".to_owned(), -p.objective(y)),
        };
        // All remaining diagonal entries are naturals, and all other
        // coefficients in this linear combination have cancelled.
        if a[..4].iter().any(|&v| v != 0) {
            let [extra, _] = pair(a, &x);
            terms.push(format!("zero_le({extra})"));
        }
        writeln!(proof, "    ensures {target} <= 0\nby {{").unwrap();
        writeln!(
            proof,
            "    apply(combine, {target}, 0, {scale}, {})",
            sum(&terms)
        )
        .unwrap();
        writeln!(
            proof,
            "    apply(Exists::intro, {})\n    simp_only()",
            scale - 1
        )
        .unwrap();
        if !rewrites.is_empty() {
            writeln!(proof, "    rw({})", rewrites.join(", ")).unwrap();
        }
        proof.push_str("    ring()\n}\n\n");
        out.push_str(&proof);
        let call = format!("trace4_elim{step}({args})");
        if let Some(i) = pivot {
            writeln!(
                main,
                "    z{i}: x{i} == 0 := Nat::eq_zero_of_le_zero({call})"
            )
            .unwrap();
            known[i] = true;
        } else {
            writeln!(
                main,
                "    apply(lt_irrefl, 0)\n    exact(Nat::lt_of_lt_of_le(pos, {call}))\n}}\n"
            )
            .unwrap();
        }
    }
}
