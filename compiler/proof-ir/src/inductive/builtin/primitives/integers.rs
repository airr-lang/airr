//! Signed constructor cases. A negative value stores its magnitude minus one.
use super::*;
use crate::primitive::{Family, decl, family, level, term};

pub(super) fn arithmetic(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
    let int = term!(m, "Int");
    let nat = term!(m, "Nat");
    let pos = term!(m, "Int.ofNat");
    let neg = term!(m, "Int.negSucc");
    let succ = term!(m, "Nat.succ");
    let sort = term!(m,(sort u_1));
    let zero = m.numeral(nat, "0");
    let numeral = m.node(Expr::Nat("0".into()));
    let sub = term!(m,("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));

    decl!(m, def "instOfNat" [] [nat] ("OfNat" [0] int v0) =>
        ("OfNat.mk" [0] int v0 (pos v0)));
    m.signature("instOfNat", 1, &["?n"])?;
    decl!(m, def "Int.casesOn" [u]
        [(pi [int] (sort u)) int (pi [nat] (v2 (pos v0))) (pi [nat] (v3 (neg v0)))] (v3 v2) =>
        ("Int.rec" [u] v3 (fun [nat] (v2 v0)) (fun [nat] (v1 v0)) v2));
    m.signature(
        "Int.casesOn",
        0,
        &["?motive", "t", "t", "ofNat", ARROW, "negSucc", ARROW],
    )?;

    // Addition and multiplication dispatch on both signs in constructor order.
    decl!(m, def "Int.add.match_1" [u_1]
        [(pi [int int] sort) int int
         (pi [nat nat] (v4 (pos v1) (pos v0))) (pi [nat nat] (v5 (pos v1) (neg v0)))
         (pi [nat nat] (v6 (neg v1) (pos v0))) (pi [nat nat] (v7 (neg v1) (neg v0)))] (v6 v5 v4) =>
        ("Int.casesOn" [u_1] (fun [int] (v7 v0 v5)) v5
            (fun [nat] ("Int.casesOn" [u_1] (fun [int] (v8 (pos v1) v0)) v5
                (fun [nat] (v5 v1 v0)) (fun [nat] (v4 v1 v0))))
            (fun [nat] ("Int.casesOn" [u_1] (fun [int] (v8 (neg v1) v0)) v5
                (fun [nat] (v3 v1 v0)) (fun [nat] (v2 v1 v0))))));
    let a = "m._@.Init.Data.Int.Basic.2314059840._hygCtx._hyg.11";
    let b = "n._@.Init.Data.Int.Basic.2314059840._hygCtx._hyg.13";
    m.signature(
        "Int.add.match_1",
        0,
        &[
            "motive", a, b, a, b, "h_1", "m", "n", "h_2", "m", "n", "h_3", "m", "n", "h_4", "m",
            "n",
        ],
    )?;

    decl!(m, def "Int.negOfNat.match_1" [u_1]
        [(pi [nat] sort) nat (pi ["Unit"] (v2 zero)) (pi [nat] (v3 (succ v0)))] (v3 v2) =>
        ("Nat.casesOn" [u_1] (fun [nat] (v4 v0)) v2 (v1 "Unit.unit") (fun [nat] (v1 v0))));
    m.unary_matcher("Int.negOfNat.match_1")?;
    decl!(m, def "Int.negOfNat" [] [nat] int =>
        ("Int.negOfNat.match_1" [1] (fun [nat] int) v0
            (fun ["Unit"] ("OfNat.ofNat" [0] int numeral ("instOfNat" numeral))) (fun [nat] (neg v0))));
    m.signature("Int.negOfNat", 2, &[ARROW])?;
    // The truncated difference n-m is positive precisely in the negative branch.
    decl!(m, def "Int.subNatNat" [] [nat nat] int =>
        ("Int.negOfNat.match_1" [1] (fun [nat] int) (sub v0 v1)
            (fun ["Unit"] (pos (sub v2 v1))) (fun [nat] (neg v0))));
    m.signature("Int.subNatNat", 5, &["m", ARROW])?;
    decl!(m, def "Int.instAdd" [] [] ("Add" [0] int) => ("Add.mk" [0] int "Int.add"));
    decl!(m, def "Int.instMul" [] [] ("Mul" [0] int) => ("Mul.mk" [0] int "Int.mul"));
    m.signature("Int.instAdd", 7, &[])?;
    m.signature("Int.instMul", 5, &[])
}

pub(super) fn casts(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4] = m.vars();
    let int = term!(m, "Int");
    let nat = term!(m, "Nat");
    let pos = term!(m, "Int.ofNat");
    let neg = term!(m, "Int.negSucc");
    let succ = term!(m, "Nat.succ");
    let ty = term!(m,(sort (succ u)));

    family!(m, "NatCast" [u] (1,0,false,false)
        (pi [ty] ty),
        rec [u_1]
        (pi [ty (pi [("NatCast" [u] v0)] (sort u_1))
            (pi [(pi [nat] v2)] (v1 ("NatCast.mk" [u] v2 v0))) ("NatCast" [u] v2)] (v2 v0)),
        "NatCast.mk" 1 (pi [ty (pi [nat] v1)] ("NatCast" [u] v1)) =>
            (fun [(pi [nat] v3)] (v1 v0)),
    );
    m.signature("NatCast", 0, &["α"])?;
    m.signature("NatCast.mk", 0, &["?R", "natCast", ARROW])?;
    m.signature(
        "NatCast.rec",
        0,
        &["?R", "?motive", "t", "mk", "natCast", ARROW, "t"],
    )?;
    decl!(m, def "NatCast.natCast" [u] [ty ("NatCast" [u] v0)] (pi [nat] v2) =>
        (proj "NatCast" 0 v0));
    decl!(m, def "Nat.cast" [u] [ty ("NatCast" [u] v0)] (pi [nat] v2) =>
        ("NatCast.natCast" [u] v1 v0));
    m.signature("NatCast.natCast", 0, &["?R", "@self", ARROW])?;
    m.signature("Nat.cast", 1, &["?R", "@self", ARROW])?;
    decl!(m, def "instNatCastInt" [] [] ("NatCast" [0] int) =>
        ("NatCast.mk" [0] int (fun [nat] (pos v0))));
    m.signature("instNatCastInt", 1, &[])?;

    decl!(m, def "Int.neg.match_1" [u_1]
        [(pi [int] (sort u_1)) int (pi [nat] (v2 (pos v0))) (pi [nat] (v3 (neg v0)))] (v3 v2) =>
        ("Int.casesOn" [u_1] (fun [int] (v4 v0)) v2 (fun [nat] (v2 v0)) (fun [nat] (v1 v0))));
    m.signature(
        "Int.neg.match_1",
        0,
        &[
            "motive",
            "n._@.Init.Data.Int.Basic.2314059840._hygCtx._hyg.13",
            "t",
            "ofNat",
            ARROW,
            "negSucc",
            ARROW,
        ],
    )?;
    decl!(m, def "Int.natAbs" [] [int] nat =>
        ("Int.neg.match_1" [1] (fun [int] nat) v0 (fun [nat] v0) (fun [nat] (succ v0))));
    m.signature("Int.natAbs", 1, &["m"])?;
    // The signed absolute value and the truncating conversion differ for
    // negative inputs. Keep both definitions available to the proof kernel.
    let zero = m.node(Expr::Nat("0".into()));
    decl!(m, def "AirR.Int.abs" [] [int] int => (pos ("Int.natAbs" v0)));
    decl!(m, def "AirR.Int.toNat" [] [int] nat =>
        ("Int.rec" [1] (fun [int] nat) (fun [nat] v0) (fun [nat] zero) v0));
    decl!(m, def "Int.neg" [] [int] int =>
        ("Int.neg.match_1" [1] (fun [int] int) v0
            (fun [nat] ("Int.negOfNat" v0)) (fun [nat] ("Nat.cast" [0] int "instNatCastInt" (succ v0)))));
    m.signature("Int.neg", 3, &["n"])?;

    Ok(())
}

pub(super) fn power(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5, _, v7] = m.vars();
    let int = term!(m, "Int");
    let nat = term!(m, "Nat");
    let pos = term!(m, "Int.ofNat");
    let neg = term!(m, "Int.negSucc");
    // Preserve the equation binding the negative input to its constructor.
    decl!(m, def "Int.pow.match_1" [u_1]
        [(pi [int nat] (sort u_1)) int nat (pi [nat nat] (v4 (pos v1) v0))
         (pi [int nat ("Eq" [1] int v1 (neg v0)) nat]
             (v7 ("namedPattern" [1] int v3 (neg v2) v1) v0))] (v4 v3 v2) =>
        ("Int.casesOn" [u_1] (fun [int] (v5 v0 v3)) v3 (fun [nat] (v2 v0 v3))
            (fun [nat] (v1 (neg v0) v0 ("Eq.refl" [1] int (neg v0)) v3))));
    let scope = 427_477_602;
    let x = matcher("Data.Int.Basic", scope, 7, 26);
    m.signature(
        "Int.pow.match_1",
        0,
        &[
            "motive",
            &x,
            &prelude(MUL, 14, 35),
            &x,
            &matcher("Data.Int.Basic", scope, 8, 29),
            "h_1",
            "m",
            "n",
            "h_2",
            "m",
            "a._@._internal.0.Init.Data.Int.Basic.427477602._hygCtx._hyg.61",
            "h._@.Init.Data.Int.Basic.427477602._hygCtx._hyg.50",
            "n",
        ],
    )
}

// Int.subNatNat inspects the two truncated differences. Removing a
// successor on each side preserves both, including the zero branch.
pub(super) fn difference(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2] = m.vars();
    let nat = term!(m, "Nat");
    let int = term!(m, "Int");
    let pos = term!(m, "Int.ofNat");
    let succ = term!(m, "Nat.succ");
    let zero = m.numeral(nat, "0");
    let diff = term!(m, "Int.subNatNat");
    let sub = term!(m, "Nat.sub");
    let eq = term!(m, ("Eq"[1]));
    let delta = term!(m, "AirR.Init.Int.delta");
    decl!(m, def "AirR.Init.Int.delta" [] [nat nat] int =>
        ("Int.negOfNat.match_1" [1] (fun [nat] int) v0
            (fun ["Unit"] (pos v2)) (fun [nat] ("Int.negSucc" v0))));
    decl!(m, thm "AirR.Init.Int.zero_sub" [] [nat] (eq nat (sub zero v0) zero) =>
        ("Nat.rec" [0] (fun [nat] (eq nat (sub zero v0) zero))
            ("Eq.refl" [1] nat zero)
            (fun [nat (eq nat (sub zero v0) zero)]
                ("congrArg" [1 1] nat nat (sub zero v1) zero "Nat.pred" v0)) v0));

    decl!(m, thm "AirR.Init.Int.sub_zero" [] [nat] (eq int (diff v0 zero) (pos v0)) =>
        ("congrArg" [1 1] nat int (sub zero v0) zero (delta v0) ("AirR.Init.Int.zero_sub" v0)));
    m.signature("AirR.Init.Int.sub_zero", 0, &["n"])?;
    let left = term!(m,(sub (succ v1) (succ v0)));
    let right = term!(m,(sub (succ v0) (succ v1)));
    decl!(m, thm "AirR.Init.Int.sub_succ" [] [nat nat]
        (eq int (diff (succ v1) (succ v0)) (diff v1 v0)) =>
        ("Eq.trans" [1] int (delta left right) (delta (sub v1 v0) right) (diff v1 v0)
            ("congrArg" [1 1] nat int left (sub v1 v0)
                (fun [nat] (delta v0 (sub (succ v1) (succ v2))))
                ("Nat.succ_sub_succ_eq_sub" v1 v0))
            ("congrArg" [1 1] nat int right (sub v0 v1)
                (delta (sub v1 v0)) ("Nat.succ_sub_succ_eq_sub" v0 v1))));
    m.signature("AirR.Init.Int.sub_succ", 0, &["m", "n"])
}
