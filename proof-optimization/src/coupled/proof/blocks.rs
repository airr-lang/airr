//! Group long dual sums so ring() sees at most 16 multiplier variables
//! plus the denominator. The PSD assumption is on the sum, never on a block.
use super::*;

// An equality takes two Nat variables. The merge rule only needs two
// objective parts and two parts per rank-one test for each child.
pub(super) const ROWS: usize = 8;

fn quadratic(entries: &[Signed; 10]) -> Signed {
    add(
        &form_at(&entries[..4], 0, false),
        &form_at(&entries[4..], 4, false),
    )
}

// At an integer point every monomial reduces to a literal. Zero terms
// drop definitionally because the monomial is the right factor.
fn evaluate(entries: &[Signed; 10], row: &[i64; 5]) -> Signed {
    let mut groups = [
        ["0".to_owned(), "0".to_owned()],
        ["0".to_owned(), "0".to_owned()],
    ];
    for ((i, j), coeff) in indices(4).zip(entries) {
        let pair = usize::from(i != j);
        let product = row[i + 1] * row[j + 1] * (1 + pair as i64);
        if product != 0 {
            for side in 0..2 {
                write!(
                    groups[pair][side],
                    "+({})*{}",
                    coeff[side ^ usize::from(product > 0)],
                    product.abs()
                )
                .unwrap();
            }
        }
    }
    add(&groups[0], &groups[1])
}

struct Totals {
    gap: Signed,        // negative, positive parts of d b^T y - n s
    forms: Vec<Signed>, // negative, positive parts of v^T S(y) v
}

impl Totals {
    fn merge(&self, other: &Self) -> Self {
        Self {
            gap: add(&self.gap, &other.gap),
            forms: self
                .forms
                .iter()
                .zip(&other.forms)
                .map(|(a, b)| add(a, b))
                .collect(),
        }
    }

    fn symbolic(prefix: &str, rank: usize) -> Self {
        let pair = |i| [format!("{prefix}l{i}"), format!("{prefix}h{i}")];
        Self {
            gap: pair(0),
            forms: (1..=rank).map(pair).collect(),
        }
    }

    fn implicit(&self) -> String {
        std::iter::once(&self.gap)
            .chain(&self.forms)
            .flatten()
            .map(|x| format!("implicit {x}: Nat"))
            .collect::<Vec<_>>()
            .join(", ")
    }

    // scale * r * gap >= d * sum weight * (v^T S v).
    // For one block the difference is exactly its weighted row slacks.
    fn balance(&self, x: &Matrix, d: i64) -> Signed {
        std::array::from_fn(|i| {
            let mut side = format!("{}*({})", x.scale * x.denominator, self.gap[i]);
            for (row, t) in x.rows.iter().zip(&self.forms) {
                write!(side, "+{}*({})", d * row[0], t[i ^ 1]).unwrap();
            }
            side
        })
    }
}

fn rules(out: &mut String, x: &Matrix, d: i64) {
    out.push_str(
        "proof fn trace4_reduce(implicit a: Nat, implicit b: Nat, implicit l: Nat, implicit r: Nat)
    requires h: a <= b
    requires left: a == l
    requires right: b == r
    ensures l <= r
by { rw(left.symm(), right.symm()) exact(h) }

",
    );
    let a = Totals::symbolic("a", x.rows.len());
    let b = Totals::symbolic("b", x.rows.len());
    let sum = a.merge(&b);
    let [al, ah] = a.balance(x, d);
    let [bl, bh] = b.balance(x, d);
    writeln!(
        out,
        "proof fn trace4_merge({}, {})
    requires h1: {al} <= {ah}
    requires h2: {bl} <= {bh}",
        a.implicit(),
        b.implicit()
    )
    .unwrap();
    bound(out, sum.balance(x, d), 1, "add_le_add(h1, h2)".into());

    writeln!(
        out,
        "proof fn trace4_finish({})
    requires total: {al} <= {ah}",
        a.implicit()
    )
    .unwrap();
    let mut proof = "total".to_owned();
    for (i, ([l, h], row)) in a.forms.iter().zip(&x.rows).enumerate() {
        writeln!(out, "    requires test{i}: {l} <= {h}").unwrap();
        proof = format!("add_le_add({proof}, weighted({}, test{i}))", d * row[0]);
    }
    bound(out, a.gap, x.scale * x.denominator, proof);
}

pub(super) fn lower(
    out: &mut String,
    p: &Coupled,
    x: &Matrix,
    [n, d]: [i64; 2],
    names: &[String],
    y: &[Signed],
) {
    rules(out, x, d);
    let points: Vec<_> = x
        .rows
        .iter()
        .map(|row| std::array::from_fn::<_, 4, _>(|i| literal(row[i + 1])))
        .collect();
    let mut parts = vec![];
    for (i, rows) in p.rows.chunks(ROWS).enumerate() {
        let start = i * ROWS;
        let y = &y[start..start + rows.len()];
        // Subtract the cost and claimed value exactly once across all blocks.
        let block = Coupled {
            cost: if i == 0 { p.cost } else { [0; 10] },
            rows: rows.to_vec(),
        };
        let [np, nm] = split(if i == 0 { n } else { 0 });
        let [a, b] = linear(rows.iter().map(|r| r.rhs), y);
        let gap = [format!("{d}*({b})+s*{np}"), format!("{d}*({a})+s*{nm}")];
        let entries = std::array::from_fn(|j| block.column(j, y, "s"));
        let forms = x.rows.iter().map(|row| evaluate(&entries, row)).collect();
        let totals = Totals { gap, forms };
        let mut names: Vec<_> = y
            .iter()
            .flatten()
            .filter(|v| *v != "0")
            .map(String::as_str)
            .collect();
        names.push("s");
        writeln!(
            out,
            "proof fn trace4_part{i}({}: Nat)",
            names.join(": Nat, ")
        )
        .unwrap();
        let gaps = block.gaps(x, d, start);
        let proof = if gaps.is_empty() {
            "Nat::le_refl(0)".to_owned()
        } else {
            format!("Nat::le_add_right(0, {gaps})")
        };
        test_bound(out, totals.balance(x, d), 1, proof);
        parts.push((
            totals,
            quadratic(&entries),
            format!("trace4_part{i}({})", names.join(",")),
        ));
    }
    let (total, [lo, hi], mut proof) = parts
        .into_iter()
        .reduce(|(left, lhs, a), (right, rhs, b)| {
            (
                left.merge(&right),
                add(&lhs, &rhs),
                format!("trace4_merge({a}, {b})"),
            )
        })
        .unwrap();
    let params = format!("{}: Nat", names.join(": Nat, "));
    let names = names.join(", ");
    for (i, (point, [l, h])) in points.into_iter().zip(total.forms).enumerate() {
        let args = [0, 1]
            .into_iter()
            .flat_map(|i| point.iter().map(move |v| v[i].as_str()))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            out,
            "proof fn trace4_point{i}({params})
    requires psd: forall |{VECTOR}| {lo} <= {hi}
    ensures {l} <= {h}
by {{
    apply(trace4_reduce, psd({args}))
    simp_only()
    simp_only()
}}
"
        )
        .unwrap();
        write!(proof, ", trace4_point{i}({names},psd)").unwrap();
    }
    let [l, h] = total.gap;
    writeln!(
        out,
        "pub proof fn trace4_lower({params})
    requires pos: 0 < s
    requires psd: forall |{VECTOR}| {lo} <= {hi}
    ensures {l} <= {h}
by {{ exact(trace4_finish({proof})) }}
"
    )
    .unwrap();
}
