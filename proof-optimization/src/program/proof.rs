//! Generate closed AirR goals for the input problem and its optimum.
//! Only the proof bodies depend on candidate coordinates or the tree.
use super::*;
use crate::matrix::proof::split;
use std::fmt::Write;
mod cones;
mod tree;

type Signed = [String; 2];

fn literal(x: i64) -> Signed {
    split(x).map(|p| p.to_string())
}

fn linear(a: &[i64], x: &[Signed]) -> Signed {
    let mut parts = literal(0);
    for (&k, v) in a.iter().zip(x).filter(|(k, _)| **k != 0) {
        for s in 0..2 {
            write!(parts[s], "+{}*{}", v[s ^ usize::from(k < 0)], k.abs()).unwrap();
        }
    }
    parts
}

fn conjunction(parts: &[String], proof: bool) -> String {
    if let [term] = parts {
        return term.clone();
    }
    let (a, b) = parts.split_at(parts.len() / 2);
    let (l, r) = (conjunction(a, proof), conjunction(b, proof));
    if proof {
        format!("And::intro({l},{r})")
    } else {
        format!("({l}) && ({r})")
    }
}

fn projections(name: String, n: usize, out: &mut Vec<String>) {
    if n == 1 {
        out.push(name);
        return;
    }
    projections(format!("And::left({name})"), n / 2, out);
    projections(format!("And::right({name})"), n - n / 2, out);
}

fn params(args: &[String]) -> String {
    args.iter()
        .map(|x| format!("{x}: Nat"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn sum(terms: &[String]) -> String {
    match terms {
        [] => "Nat::le_refl(0)".to_owned(),
        [term] => term.clone(),
        _ => {
            let (a, b) = terms.split_at(terms.len() / 2);
            format!("add_le_add({},{})", sum(a), sum(b))
        }
    }
}

fn balance(out: &mut String, [l, h]: Signed, scale: i64, terms: &[String]) {
    writeln!(out,"    apply(combine, {l}, {h}, {scale}, {})\n    apply(Exists::intro, {})\n    simp_only()\n    ring()",sum(terms),scale-1).unwrap();
}

struct Terms {
    args: Vec<String>,
    x: Vec<Signed>,
    r: String,
}

impl Constraint {
    fn sides(&self, t: &Terms) -> Signed {
        let [p, m] = linear(&self.a, &t.x);
        let [b, c] = split(self.rhs);
        let mut sides = [format!("{p}+{}*{c}", t.r), format!("{m}+{}*{b}", t.r)];
        if self.sense == Sense::Ge {
            sides.swap(0, 1);
        }
        sides
    }

    fn claim(&self, t: &Terms) -> String {
        let [l, h] = self.sides(t);
        let op = if self.sense == Sense::Eq { "==" } else { "<=" };
        format!("{l} {op} {h}")
    }
}

impl Model {
    // All coordinates have a common positive denominator r. The
    // numerator of an integer variable is (x_j-h_j)*r by construction.
    fn terms(&self, witness: Option<(&Point, usize)>) -> Terms {
        let n = self.cost.len();
        let start = witness.map_or(0, |(_, count)| count);
        let r = match witness {
            Some((p, count)) if count == n => p.den.to_string(),
            _ => "r".to_owned(),
        };
        // Under an existential, one offset per column of the upper
        // triangle suffices. Subtract the same offset from every entry
        // above that column's diagonal. Universal variables stay free.
        let mut owner: Vec<_> = (0..n).collect();
        let mut negative = vec![0; n];
        if let Some((point, _)) = witness {
            if let Cone::Psd(order) = self.cone {
                for (i, (row, col)) in matrix::indices(order).enumerate() {
                    if row < col {
                        owner[i] = order + col - 1;
                    }
                }
            }
            for (i, &j) in owner.iter().enumerate() {
                negative[j] = negative[j].max(-point.x[i]);
            }
        }
        let mut args = vec![];
        let mut x = vec![];
        for (i, &integer) in self.integer.iter().enumerate() {
            let j = owner[i];
            let mut v = [format!("x{i}"), format!("h{j}")];
            if let Some((point, _)) = witness {
                let unit = if integer { point.den } else { 1 };
                if i < start {
                    v[0] = ((point.x[i] + negative[j]) / unit).to_string();
                }
                if j < start {
                    v[1] = (negative[j] / unit).to_string();
                }
            }
            // Partially specialized helpers bind only their remaining
            // arguments. A fully concrete point supplies every value.
            let include = i >= start || start == n;
            if include {
                args.push(v[0].clone());
            }
            if self.cone.nonnegative(i) {
                v[1] = "0".into();
            } else if include && i == j {
                args.push(v[1].clone());
            }
            if integer {
                v = v.map(|a| format!("({a}*{r})"));
            }
            x.push(v);
        }
        args.push(r.clone());
        Terms { args, x, r }
    }

    fn objective(&self, t: &Terms, [n, d]: [i64; 2]) -> Signed {
        let [p, m] = linear(&self.cost, &t.x);
        let [a, b] = split(n);
        [
            format!("{d}*({p})+{}*{b}", t.r),
            format!("{d}*({m})+{}*{a}", t.r),
        ]
    }

    // Give the two directions of the transformation explicitly. The
    // nonnegative parts of a signed free coordinate are already the
    // columns of the solver LP, so the objective stays unchanged.
    fn standard(&self, out: &mut String) {
        let t = self.terms(None);
        let original: Vec<_> = self.rows.iter().map(|r| r.claim(&t)).collect();
        let mut oriented = vec![];
        for row in &self.rows {
            let [l, h] = row.sides(&t);
            oriented.push(format!("{l} <= {h}"));
            if row.sense == Sense::Eq {
                oriented.push(format!("{h} <= {l}"));
            }
        }
        let mut a = vec![];
        let mut b = vec![];
        projections("original".into(), original.len(), &mut a);
        projections("standard".into(), oriented.len(), &mut b);
        let mut forward = vec![];
        let mut reverse = vec![];
        for (r, hyp) in self.rows.iter().zip(a) {
            let j = forward.len();
            if r.sense == Sense::Eq {
                forward.push(format!("opt_eq_le({hyp})"));
                forward.push(format!("opt_eq_le(Eq::symm({hyp}))"));
                reverse.push(format!("opt_eq({},{})", b[j], b[j + 1]));
            } else {
                forward.push(hyp);
                reverse.push(b[j].clone());
            }
        }
        writeln!(out,"pub proof fn opt_standard({})\n    ensures ({}) <-> ({})\nby {{\n    apply(Iff::intro)\n    intro(original)\n    exact({})\n    intro(standard)\n    exact({})\n}}\n",
            params(&t.args),conjunction(&original,false),conjunction(&oriented,false),conjunction(&forward,true),conjunction(&reverse,true)).unwrap();
    }

    fn witness(&self, out: &mut String, name: &str, p: &Point, value: [i64; 2]) {
        let actual = self.terms(Some((p, p.x.len())));
        let mut proofs = vec![String::from("    linarith()\n")];
        if let Some(claim) = self.cone.claim(&actual.x) {
            let proof = self.cone.prove_point(&p.x, &actual.x);
            writeln!(
                out,
                "proof fn {name}_cone()\n    ensures {claim}\nby {{\n{proof}}}\n"
            )
            .unwrap();
        }
        for r in &self.rows {
            if r.sense == Sense::Eq {
                proofs.push("    rfl()\n".into());
            } else {
                let diff = (r.rhs * p.den - dot(&r.a, &p.x)).abs();
                proofs.push(format!("    apply(opt_le, {diff})\n    rfl()\n"));
            }
        }
        proofs.push("    rfl()\n".into());
        fn prove(out: &mut String, proofs: &[String]) {
            if let [body] = proofs {
                out.push_str(body);
                return;
            }
            out.push_str("    apply(And::intro)\n");
            let (l, r) = proofs.split_at(proofs.len() / 2);
            prove(out, l);
            prove(out, r);
        }
        // Introduce long existential witnesses in chunks. Each helper
        // specializes only the prefix already supplied by its caller.
        let mut next = None;
        let mut end = actual.args.len();
        for start in (0..p.x.len()).step_by(6).rev() {
            let t = self.terms(Some((p, start)));
            let first = actual.args.len() - t.args.len();
            let [l, h] = self.objective(&t, value);
            let mut claims = vec![format!("0 < {}", t.r)];
            claims.extend(self.rows.iter().map(|r| r.claim(&t)));
            claims.push(format!("{l} == {h}"));
            let mut claim = conjunction(&claims, false);
            if let Some(cone) = self.cone.claim(&t.x) {
                claim = format!("({cone}) && ({claim})");
            }
            let step = if start == 0 {
                out.push_str("pub ");
                name.to_owned()
            } else {
                format!("{name}_part{start}")
            };
            writeln!(
                out,
                "proof fn {step}()\n    ensures exists |{}| {}\nby {{",
                params(&t.args),
                claim
            )
            .unwrap();
            for arg in &actual.args[first..end] {
                writeln!(out, "    apply(Exists::intro, {arg})").unwrap();
            }
            if let Some(helper) = next {
                writeln!(out, "    exact({helper}())").unwrap();
            } else {
                if self.cone != Cone::Free {
                    writeln!(out, "    apply(And::intro)\n    exact({name}_cone())").unwrap();
                }
                prove(out, &proofs);
            }
            out.push_str("}\n\n");
            next = Some(step);
            end = first;
        }
    }

    pub(super) fn source(&self, cert: &Certificate) -> io::Result<(String, Vec<&'static str>)> {
        let mut out = String::from(include_str!("../proofs/ldl.airr"));
        out.push_str(include_str!("../proofs/program.airr"));
        out.push('\n');
        self.standard(&mut out);
        let mut goals = vec!["opt_standard"];
        let value = cert.point.as_ref().map(|p| self.value(p));
        if let Some(p) = &cert.point {
            if !self.feasible(p, true) {
                return Err(io::Error::other("invalid primal witness"));
            }
            self.witness(&mut out, "opt_primal", p, self.value(p));
            goals.push("opt_primal");
        }
        let root = if value.is_some() {
            "opt_upper"
        } else {
            "opt_empty"
        };
        self.prove_tree(&mut out, root, value, &cert.tree)?;
        goals.push(root);
        if !self.integer.contains(&true)
            && let (Some(p), Tree::Upper(b)) = (&cert.point, &cert.tree)
        {
            let (dual, witness, lower) = self
                .dual(p, b)
                .ok_or_else(|| io::Error::other("invalid dual witness"))?;
            let value = dual.value(&witness);
            dual.witness(&mut out, "opt_dual", &witness, value);
            dual.prove_tree(&mut out, "opt_lower", Some(value), &Tree::Upper(lower))?;
            goals.extend(["opt_dual", "opt_lower"]);
        }
        Ok((out, goals))
    }
}
