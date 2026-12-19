//! Cone membership and support proofs for arbitrary input dimensions.
use super::*;

fn square([p, m]: &Signed) -> Signed {
    [format!("({p}*{p}+{m}*{m})"), format!("(2*({p}*{m}))")]
}

fn test_vector(n: usize) -> (Vec<String>, Vec<Signed>) {
    let u: Vec<_> = (0..n).map(|i| [format!("u{i}"), format!("v{i}")]).collect();
    (u.iter().flatten().cloned().collect(), u)
}

fn psd(n: usize, x: &[Signed], u: &[Signed], compact: bool) -> Signed {
    fn total(terms: &[String]) -> String {
        if let [term] = terms {
            return term.clone();
        }
        let (a, b) = terms.split_at(terms.len() / 2);
        let (left, right) = (total(a), total(b));
        if right == "0" {
            left
        } else {
            format!("({left}+{right})")
        }
    }
    let mut result = [vec![], vec![]];
    for ((i, j), v) in matrix::indices(n).zip(x) {
        let q = if i == j {
            square(&u[i])
        } else {
            let [a, b] = &u[i];
            let [c, d] = &u[j];
            [
                format!("(2*({a}*{c}+{b}*{d}))"),
                format!("(2*({a}*{d}+{b}*{c}))"),
            ]
        };
        for s in 0..2 {
            for k in 0..=usize::from(i != j) {
                // In the concrete quadratic form, simp_only reduces
                // a*0 and a+0 before the polynomial identity is checked.
                result[s].push(if compact && v[k] == "0" {
                    "0".to_owned()
                } else {
                    format!("{}*{}", q[s ^ k], v[k])
                });
            }
        }
    }
    let [p, m] = result;
    [total(&m), total(&p)]
}

impl Cone {
    pub(super) fn claim(self, x: &[Signed]) -> Option<String> {
        match self {
            Self::Free => None,
            Self::Lorentz(n) => {
                let mut form = literal(0);
                for t in &x[1..n] {
                    let sq = square(t);
                    for i in 0..2 {
                        write!(form[i], "+{}", sq[i]).unwrap();
                    }
                }
                Some(format!("{} <= {}+{t}*{t}", form[0], form[1], t = x[0][0]))
            }
            Self::Psd(n) => {
                let (args, u) = test_vector(n);
                let [l, h] = psd(n, x, &u, false);
                Some(format!("forall |{}| {l} <= {h}", params(&args)))
            }
        }
    }

    pub(super) fn prove_point(self, x: &[i64], actual: &[Signed]) -> String {
        let mut out = String::new();
        match self {
            Self::Free => unreachable!(),
            Self::Lorentz(n) => {
                let gap = x[0] * x[0] - dot(&x[1..n], &x[1..n]);
                writeln!(out, "    apply(opt_le, {gap})\n    ring()").unwrap();
            }
            Self::Psd(n) => {
                let (scale, rows) = Quadratic::factor_packed(n, &x[..self.width()]).unwrap();
                let (args, u) = test_vector(n);
                writeln!(out, "    intro({})", args.join(",")).unwrap();
                let squares = rows
                    .chunks_exact(n + 1)
                    .map(|row| {
                        let [p, m] = linear(&row[1..], &u);
                        format!("weighted({},square_gap({p},{m}))", row[0])
                    })
                    .collect::<Vec<_>>();
                let compact = actual[..self.width()]
                    .iter()
                    .enumerate()
                    .any(|(i, [a, b])| a == "0" || (i >= n && b == "0"));
                if compact {
                    out.push_str("    simp_only()\n");
                }
                balance(&mut out, psd(n, actual, &u, compact), scale, &squares);
            }
        }
        out
    }

    // Return a positive scaling and nonnegative terms summing to
    // scale * <slack,x>. The free coordinates have zero slack.
    pub(super) fn support(
        self,
        out: &mut String,
        name: &str,
        t: &Terms,
        slack: &[i64],
    ) -> (i64, Vec<String>) {
        match self {
            Self::Free => (1, vec![]),
            Self::Psd(n) => {
                let (scale, rows) = Quadratic::factor_packed(n, slack).unwrap();
                let args = &t.args[..n * n];
                let mut terms = vec![];
                for (i, row) in rows.chunks_exact(n + 1).enumerate() {
                    let v = &row[1..];
                    if let Some(j) = v.iter().position(|&x| x != 0)
                        && v[j + 1..].iter().all(|&x| x == 0)
                    {
                        let weight = row[0] * v[j] * v[j];
                        terms.push(format!("weighted({weight},zero_le(x{j}))"));
                        continue;
                    }
                    let coeff = matrix::indices(n)
                        .map(|(j, k)| v[j] * v[k] * if j == k { 1 } else { 2 })
                        .collect::<Vec<_>>();
                    let [p, m] = linear(&coeff, &t.x);
                    let test = v
                        .iter()
                        .flat_map(|&v| split(v).map(|x| x.to_string()))
                        .collect::<Vec<_>>();
                    writeln!(out,"proof fn {name}_test{i}({})\n    requires cone: {}\n    ensures {m} <= {p}\nby {{",
                        params(args),self.claim(&t.x).unwrap()).unwrap();
                    balance(out, [m, p], 1, &[format!("cone({})", test.join(","))]);
                    out.push_str("}\n\n");
                    terms.push(format!(
                        "weighted({},{name}_test{i}({},cone))",
                        row[0],
                        args.join(",")
                    ));
                }
                (scale, terms)
            }
            Self::Lorentz(n) => {
                // The same fixed-size lemma accumulates the squared
                // norm and signed scalar product for every coordinate.
                let s = slack[0];
                if s == 0 {
                    return (1, vec![]);
                }
                let t0 = &t.x[0][0];
                let step = format!("{s}*{s},{s}*{t0}+1");
                let mut test = format!("opt_start({step})");
                let [mut pos, mut neg] = literal(0);
                let [mut plus, mut minus] = literal(0);
                let mut q = String::from("0");
                for (i, [p, m]) in t.x[1..n].iter().enumerate() {
                    let [a, b] = split(slack[i + 1]);
                    let [l, h] = square(&t.x[1 + i]);
                    write!(pos, "+{l}").unwrap();
                    write!(neg, "+{h}").unwrap();
                    write!(q, "+({a}*{a}+{b}*{b})").unwrap();
                    write!(plus, "+{p}*{a}+{m}*{b}").unwrap();
                    write!(minus, "+{m}*{a}+{p}*{b}").unwrap();
                    test = format!("opt_step({step},{p},{m},{a},{b},{test})");
                }
                let args = &t.args[..2 * n - 1];
                writeln!(out,"proof fn {name}_support({})\n    requires cone: {}\n    ensures {minus} <= {plus}+{s}*{t0}\nby {{\n    apply(opt_finish, {t0},{s},{pos},{neg},{minus},{plus},{q},cone)\n    apply(opt_le, {})\n    rfl()\n    exact({test})\n    apply(Exists::intro, {})\n    rfl()\n}}\n",
                    params(args),self.claim(&t.x).unwrap(),s*s-dot(&slack[1..],&slack[1..]),s*s-1).unwrap();
                (1, vec![format!("{name}_support({},cone)", args.join(","))])
            }
        }
    }
}
