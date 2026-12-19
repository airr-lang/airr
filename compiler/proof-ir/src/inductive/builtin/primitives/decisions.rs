//! Decidable branches used by Nat comparisons, conditional reads and fuel.
use super::*;
use crate::primitive::{decl, level, term};

pub(super) fn build(m: &mut Terms) -> Result<()> {
    primitive::classes::decisions(m);
    primitive::decisions::decisions(m);
    m.signature("Decidable", 0, &["p"])?;
    m.signature("Decidable.intro", 0, &["?p", "decide", "reflects_decide"])?;
    m.signature(
        "Decidable.rec",
        0,
        &[
            "?p",
            "?motive",
            "t",
            "intro",
            "decide",
            "reflects_decide",
            "t",
        ],
    )?;
    for name in ["Decidable.decide", "Decidable.reflects_decide"] {
        m.signature(name, 0, &["p", "@self"])?;
    }

    m.signature("Bool.casesOn", 0, &["?motive", "t", "t", "false", "true"])?;
    m.signature("Bool.Reflects", 0, &[ARROW, "b"])?;
    let a = prelude(3_273_385_309, 7, 26);
    let b = prelude(3_273_385_309, 8, 29);
    m.signature(
        "Bool.Reflects.match_1",
        0,
        &["motive", &a, &b, &a, &b, "h_1", "p", "h_2", "p"],
    )?;
    m.signature(
        "Nat.decEq.match_1",
        0,
        &[
            "motive",
            &scoped("b", 18_944_135, 21),
            &scoped("x", 18_944_136, 27),
            "h_1",
            "h",
            "h_2",
            "h",
        ],
    )?;

    let [v0, v1, v2] = m.vars();
    decl!(m, def "DecidableEq" [u] [(sort u)] (sort (Max 1 u)) =>
        (pi [v0 v1] ("Decidable" ("Eq" [u] v2 v1 v0))));
    m.signature("DecidableEq", 0, &["α"])?;
    decl!(m, def "Ne" [u] [(sort u) v0 v1] (sort 0) =>
        ("Not" ("Eq" [u] v2 v1 v0)));
    m.signature("Ne", 2, &["?α", ARROW, ARROW])
}

pub(super) fn comparison(m: &mut Terms) -> Result<()> {
    primitive::decisions::comparison(m);
    m.signature("dite", 2, &["?α", "c", "@h", "t", ARROW, "e", ARROW])?;
    m.signature("ite", 3, &["?α", "c", "@h", ARROW, ARROW])?;
    m.signature("Nat.decLe", 2, &["n", "m"])?;
    m.signature("Nat.decLt", 3, &["n", "m"])
}

pub(super) fn cases(m: &mut Terms) -> Result<()> {
    primitive::decisions::cases(m);
    m.signature("Nat.ctorIdx", 1, &["n"])?;
    m.signature(
        "Nat.le.casesOn",
        0,
        &[
            "?n",
            "?motive",
            ARROW,
            "t",
            &format!("?{ARROW}"),
            "t",
            "refl",
            "step",
            "?m",
            ARROW,
        ],
    )
}

// The measure guard compares Booleans. Prove the four outcomes by
// eliminating each input and transporting reflexivity in the mixed cases.
pub(super) fn boolean_equality(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4] = m.vars();
    let b = term!(m, "Bool");
    let f = term!(m, "Bool.false");
    let t = term!(m, "Bool.true");
    let eq = term!(m,("Eq" [1] b));
    let prop = term!(m,(sort 0));
    let unit = term!(m, "Unit");
    decl!(m, def "Bool.Internal.and.match_1" [u_1]
        [(pi [b] (sort u_1)) b (pi [unit] (v2 f)) (pi [unit] (v3 t))] (v3 v2) =>
        ("Bool.casesOn" [u_1] (fun [b] (v4 v0)) v2 (v1 "Unit.unit") (v0 "Unit.unit")));
    let x = scoped("x", 2_579_035_303, 8);
    m.signature(
        "Bool.Internal.and.match_1",
        0,
        &["motive", &x, &x, "h_1", "_", "h_2", "_"],
    )?;
    decl!(m, def "Bool.not" [] [b] b =>
        ("Bool.rec" [1] (fun [b] b) t f v0));
    m.signature("Bool.not", 1, &["x"])?;
    decl!(m, def "Bool.beq" [] [b b] b =>
        ("Bool.Internal.and.match_1" [1] (fun [b] b) v0 (fun [unit] ("Bool.not" v2)) (fun [unit] v2)));
    m.signature("Bool.beq", 2, &["a", "x"])?;

    let refl_f = term!(m, ("Eq.refl" [1] b f));
    let refl_t = term!(m, ("Eq.refl" [1] b t));
    let different = term!(m, (fun [(eq f t)]
        ("Eq.rec" [0 1] b f
            (fun [b (eq f v0)] ("Bool.rec" [1] (fun [b] prop) (eq f f) "False" v1))
            refl_f t v0)));
    let reverse = term!(m, (fun [(eq t f)]
        ("Eq.rec" [0 1] b t
            (fun [b (eq t v0)] ("Bool.rec" [1] (fun [b] prop) "False" (eq t t) v1))
            refl_t f v0)));
    let reflects = term!(m, (fun [b b] ("Bool.Reflects" ("Bool.beq" v1 v0) (eq v1 v0))));
    decl!(m, thm "Bool.decEq._proof_1" [] [b b] ("Bool.Reflects" ("Bool.beq" v1 v0) (eq v1 v0)) =>
        ("Bool.rec" [0] (fun [b] (pi [b] (reflects v1 v0)))
            ("Bool.rec" [0] (reflects f) refl_f different)
            ("Bool.rec" [0] (reflects t) reverse refl_t)
            v1 v0));
    m.signature("Bool.decEq._proof_1", 0, &["a", "b"])?;
    decl!(m, def "Bool.decEq" [] [b b] ("Decidable" (eq v1 v0)) =>
        ("Decidable.intro" (eq v1 v0) ("Bool.beq" v1 v0) ("Bool.decEq._proof_1" v1 v0)));
    m.signature("Bool.decEq", 3, &["a", "b"])?;
    decl!(m, def "instDecidableEqBool" [] [] ("DecidableEq" [1] b) => "Bool.decEq");
    m.signature("instDecidableEqBool", 4, &[])
}
