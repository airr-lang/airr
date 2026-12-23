//! Elimination rules needed to elaborate proofs in the base package.
use super::*;
use crate::primitive::{decl, level, term};

// Transport through a conjunction also works in a logic-only proof.
pub(super) fn projections(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let prop = term!(m, (sort 0));
    decl!(m, thm "Iff.mp" [] [prop prop ("Iff" v1 v0) v2] v2 => ((proj "Iff" 0 v1) v0));
    decl!(m, thm "Iff.mpr" [] [prop prop ("Iff" v1 v0) v1] v3 => ((proj "Iff" 1 v1) v0));
    m.signature("Iff.mp", 0, &["?a", "?b", "self", "a"])?;
    m.signature("Iff.mpr", 0, &["?a", "?b", "self", ARROW])?;
    decl!(m, thm "Iff.symm" [] [prop prop ("Iff" v1 v0)] ("Iff" v1 v2) =>
        ("Iff.intro" v1 v2 ("Iff.mpr" v2 v1 v0) ("Iff.mp" v2 v1 v0)));
    m.signature("Iff.symm", 0, &["?a", "?b", "h"])?;
    decl!(m, thm "Iff.trans" [] [prop prop prop ("Iff" v2 v1) ("Iff" v2 v1)] ("Iff" v4 v2) =>
        ("Iff.intro" v4 v2
            (fun [v4] ("Iff.mp" v4 v3 v1 ("Iff.mp" v5 v4 v2 v0)))
            (fun [v2] ("Iff.mpr" v5 v4 v2 ("Iff.mpr" v4 v3 v1 v0)))));
    m.signature("Iff.trans", 0, &["?a", "?b", "?c", "h₁", "h₂"])?;

    decl!(m, thm "And.left" [] [prop prop ("And" v1 v0)] v2 => (proj "And" 0 v0));
    decl!(m, thm "And.right" [] [prop prop ("And" v1 v0)] v1 => (proj "And" 1 v0));
    for name in ["And.left", "And.right"] {
        m.signature(name, 0, &["?a", "?b", "self"])?;
    }
    Ok(())
}

pub(super) fn build(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
    let prop = term!(m, (sort 0));
    let sort = term!(m, (sort u));

    decl!(m, thm "Exists.elim" [u]
        [sort (pi [v0] prop) prop ("Exists" [u] v2 (fun [v2] (v2 v0))) (pi [v3 (v3 v0)] v3)] v2 =>
        ("Exists.rec" [u] v4 v3 (fun [("Exists" [u] v4 v3)] v3) v0 v1));
    m.signature(
        "Exists.elim",
        0,
        &["?α", "?p", ARROW, "?b", "h₁", "x", "h₂", "a", ARROW],
    )?;

    let eq = term!(m, ("Eq"[u]));
    decl!(m, thm "Eq.trans" [u] [sort v0 v1 v2 (eq v3 v2 v1) (eq v4 v2 v1)] (eq v5 v4 v2) =>
        ("Eq.ndrec" [0 u] v5 v3 (fun [v5] (eq v6 v5 v0)) v1 v2 v0));
    m.signature("Eq.trans", 0, &["?α", "?a", "?b", "?c", "h₁", "h₂"])?;

    decl!(m, thm "congrFun" [u v]
        [sort (pi [v0] (sort v)) (pi [v1] (v1 v0)) (pi [v2] (v2 v0))
          ("Eq" [(IMax u v)] (pi [v3] (v3 v0)) v1 v0) v4]
        ("Eq" [v] (v4 v0) (v3 v0) (v2 v0)) =>
        ("congrArg" [(IMax u v) v] (pi [v5] (v5 v0)) (v4 v0) v3 v2
            (fun [(pi [v5] (v5 v0))] (v0 v1)) v1));
    m.signature(
        "congrFun",
        0,
        &["?α", "?β", ARROW, "?f", "x", "?g", "x", "h", "x", "a"],
    )?;

    let sub = term!(m, ("Subtype"[u]));
    let val = term!(m, ("Subtype.val"[u]));
    decl!(m, thm "Subtype.property" [u]
        [sort (pi [v0] prop) (sub v1 v0)] (v1 (val v2 v1 v0)) => (proj "Subtype" 1 v0));
    m.signature("Subtype.property", 0, &["?α", "?p", ARROW, "self"])?;

    // Transport the first value, generalizing the evidence on the second.
    // Proof irrelevance and structure eta discharge the reflexive case.
    let eq_sub = term!(m, ("Eq" [(Max 1 u)]));
    decl!(m, thm "Subtype.ext" [u]
        [sort (pi [v0] prop) (sub v1 (fun [v1] (v1 v0))) (sub v2 (fun [v2] (v2 v0)))
            (eq v3 (val v3 (fun [v3] (v3 v0)) v1) (val v3 (fun [v3] (v3 v0)) v0))]
        (eq_sub (sub v4 (fun [v4] (v4 v0))) v2 v1) =>
        ("Eq.ndrec" [0 u] v4 (val v4 v3 v2)
            (fun [v4] (pi [(v4 v0)] (eq_sub (sub v6 v5) v4 ("Subtype.mk" [u] v6 v5 v1 v0))))
            (fun [(v3 (val v4 v3 v2))] ("Eq.refl" [(Max 1 u)] (sub v5 v4) v3))
            (val v4 v3 v1) v0 ("Subtype.property" [u] v4 v3 v1)));
    m.signature(
        "Subtype.ext",
        0,
        &[
            "?α", "?p", ARROW, "?a1", "x", "?a2", "x", ARROW, "x", "x", "x",
        ],
    )?;

    let nat = term!(m, "Nat");
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    decl!(m, thm "Nat.lt_trans" [] [nat nat nat (lt v2 v1) (lt v2 v1)] (lt v4 v2) =>
        ("Nat.lt_of_lt_of_le" v4 v3 v2 v1
            ("Nat.le_trans" v3 ("Nat.succ" v3) v2 ("Nat.le.step" v3 v3 ("Nat.le.refl" v3)) v0)));
    m.signature("Nat.lt_trans", 0, &["?n", "?m", "?k", "h₁", ARROW])
}

pub(super) fn integers(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2] = m.vars();
    let nat = term!(m, "Nat");
    let int = term!(m, "Int");
    let eq = term!(m, ("Eq"[1]));
    let pos = term!(m, "Int.ofNat");
    let neg = term!(m, "Int.negSucc");
    let lit = m.node(Expr::Nat("0".into()));
    let zero = term!(m, ("OfNat.ofNat" [0] int lit ("instOfNat" lit)));
    decl!(m, thm "Int.ofNat.inj" []
        [nat nat (eq int (pos v1) (pos v0))] (eq nat v2 v1) =>
        ("congrArg" [1 1] int nat (pos v2) (pos v1) "Int.natAbs" v0));
    let arg = format!("?{ARROW}");
    m.signature(
        "Int.ofNat.inj",
        0,
        &[
            &arg,
            &arg,
            "x._@.Init.Data.Int.Basic.2590120253._hygCtx._hyg.11",
        ],
    )?;

    // The sign predicate is false on every nonnegative integer.
    let sign =
        term!(m, ("Int.rec" [1] (fun [int] (sort 0)) (fun [nat] "False") (fun [nat] "True")));
    decl!(m, thm "Int.negSucc_ne_zero" [] [nat] ("Ne" [1] int (neg v0) zero) =>
        (fun [(eq int (neg v0) zero)] ("Eq.ndrec" [0 1] int (neg v1) sign "True.intro" zero v0)));
    m.signature("Int.negSucc_ne_zero", 0, &["n"])?;
    decl!(m, thm "Nat.pred_succ" [] [nat] (eq nat ("Nat.pred" ("Nat.succ" v0)) v0) =>
        ("Eq.refl" [1] nat v0));
    m.signature("Nat.pred_succ", 0, &["n"])?;
    let succ = term!(m, "Nat.succ");
    decl!(m, thm "Nat.succ.inj" [] [nat nat (eq nat (succ v1) (succ v0))] (eq nat v2 v1) =>
        ("congrArg" [1 1] nat nat (succ v2) (succ v1) "Nat.pred" v0));
    m.signature("Nat.succ.inj", 0, &["?m", "?n", ARROW])
}

pub(super) fn conditionals(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
    let prop = term!(m, (sort 0));
    let sort = term!(m, (sort u));
    let eq = term!(m, ("Eq"[u]));
    let ite = term!(m, ("ite"[u]));
    for (name, left) in [("ite_eq_left", true), ("ite_eq_right", false)] {
        let condition = if left { v1 } else { term!(m, ("Not" v1)) };
        let (expected, selected) = if left { (v1, v2) } else { (v0, v1) };
        let motive = term!(m, (fun [("Decidable" v5)] (eq v3 (ite v3 v6 v0 v2 v1) selected)));
        let refl = term!(m, ("Eq.refl" [u] v3 selected));
        let mismatch = term!(m, (eq v3 (ite v3 v6
            {if left {term!(m, ("Decidable.isFalse" v6 v0))} else {term!(m, ("Decidable.isTrue" v6 v0))}} v2 v1) selected));
        let contradiction = if left {
            term!(m,(v0 v4))
        } else {
            term!(m,(v4 v0))
        };
        let impossible = term!(m, ("False.elim" [0] mismatch contradiction));
        let (no, yes) = if left {
            (impossible, refl)
        } else {
            (refl, impossible)
        };
        decl!(m, thm name [u] [prop ("Decidable" v0) condition sort v0 v1]
            (eq v2 (ite v2 v5 v4 v1 v0) expected) =>
            ("Decidable.falseTrueCases" [0] v5 motive (fun [("Not" v5)] no) (fun [v5] yes) v4));
        m.signature(
            name,
            0,
            &[
                "?c",
                "?h",
                if left { "hc" } else { "hnc" },
                "?α",
                "?t",
                "?e",
            ],
        )?;
    }
    let nat = term!(m, "Nat");
    let zero = m.numeral(nat, "0");
    decl!(m, thm "Nat.pos_of_ne_zero" [] [nat ("Ne" [1] nat v0 zero)]
        ("LT.lt" [0] nat "instLTNat" zero v1) => ("Nat.zero_lt_of_ne_zero" v1 v0));
    m.signature("Nat.pos_of_ne_zero", 0, &["?n", ARROW])
}
