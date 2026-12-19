//! Signed rational matrices under existential quantifiers.
use super::*;

// Keep the signed quadratic form shallow under the 17 matrix witnesses
// and the eight universally quantified coordinates of its test vector.
pub(super) fn quadratic(x: &[Signed; 10]) -> Signed {
    add(
        &form_at(&x[..4], 0, false),
        &add(&form_at(&x[4..7], 4, false), &form_at(&x[7..], 7, false)),
    )
}

pub(super) fn tree(parts: &[String], proof: bool) -> String {
    if let [term] = parts {
        return term.clone();
    }
    let (a, b) = parts.split_at(parts.len() / 2);
    let (l, r) = (tree(a, proof), tree(b, proof));
    if proof {
        format!("And::intro({l},{r})")
    } else {
        format!("({l}) && ({r})")
    }
}

pub(super) fn statement(x: &[Signed; 10], r: &str, rows: &[String]) -> String {
    let [lo, hi] = quadratic(x);
    let psd = format!("forall |{VECTOR}| {lo} <= {hi}");
    if rows.is_empty() {
        format!("0 < {r} && ({psd})")
    } else {
        format!("0 < {r} && (({psd}) && ({}))", tree(rows, false))
    }
}

pub(super) fn introduce(out: &mut String, point: &[Signed; 10], r: &str) {
    for term in point
        .iter()
        .map(|x| &x[0])
        .chain(point[4..].iter().map(|x| &x[1]))
    {
        writeln!(out, "    apply(Exists::intro, {term})").unwrap();
    }
    writeln!(out, "    apply(Exists::intro, {r})").unwrap();
}

pub(super) fn rules(out: &mut String) {
    out.push_str(
        "proof fn trace4_le(implicit a: Nat, implicit b: Nat, s: Nat)
    requires h: a+s == b
    ensures a <= b
by { rw(h.symm()) exact(Nat::le_add_right(a,s)) }

proof fn trace4_lt(implicit a: Nat, implicit b: Nat, s: Nat)
    requires h: a+1+s == b
    ensures a < b
by {
    bound: a+1 <= b := trace4_le(s,h)
    linarith()
}

",
    );
}
