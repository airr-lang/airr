//! Recursion with a strictly decreasing Nat measure.
use super::*;
use crate::primitive::{decl, level, term};

const X1: &str = "x1._@.Init.WF.1007480251._hygCtx._hyg.20";
const X2: &str = "x2._@.Init.WF.1007480251._hygCtx._hyg.20";

pub(super) fn build(m: &mut Terms) -> Result<()> {
    guard(m)?;
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m,(sort 0));
    let domain = term!(m,(sort u));
    let target = term!(m,(sort v));
    let lt = term!(m,("LT.lt" [0] nat "instLTNat"));
    let order = term!(m,(fun [nat nat] (lt v1 v0)));

    decl!(m, def "InvImage" [u v]
        [domain target (pi [v0 v1] prop) (pi [v2] v2) v3 v4] prop =>
        (v3 (v2 v1) (v2 v0)));
    m.signature(
        "InvImage",
        1,
        &["?α", "?β", "r", ARROW, ARROW, "f", "a", ARROW, ARROW],
    )?;

    // No input can have a measure below zero. In the successor branch,
    // the smaller argument must fit in the predecessor's fuel.
    let measure = term!(m,(pi [v0] nat));
    decl!(m, thm "WellFounded.Nat.fix.go._proof_1" [u_1]
        [(sort u_1) measure v1 (lt (v1 v0) zero)] "False" =>
        ("Nat.not_succ_le_zero" (v2 v1) v0));
    m.signature(
        "WellFounded.Nat.fix.go._proof_1",
        0,
        &[
            "?α",
            "h",
            ARROW,
            "x._@.Init.WF.1007480251._hygCtx._hyg.78",
            "hfuel",
        ],
    )?;
    decl!(m, thm "WellFounded.Nat.fix._proof_1" [u_1]
        [(sort u_1) measure nat v2 (lt (v2 v0) (succ v1)) v4
         ("InvImage" [u_1 1] v5 nat order v4 v0 v2)] (lt (v5 v1) v4) =>
        ("Nat.lt_of_lt_of_le" (v5 v1) (v5 v3) v4 v0 ("Nat.le_of_lt_succ" (v5 v3) v4 v2)));
    m.signature(
        "WellFounded.Nat.fix._proof_1",
        0,
        &[
            "?α",
            "h",
            ARROW,
            "x._@.Init.WF.1007480251._hygCtx._hyg.91",
            "x",
            "hfuel",
            "y",
            "hy",
            X1,
            X2,
        ],
    )?;

    // The F argument only sees calls at a smaller measure. The worker
    // recurses structurally on fuel, even for a dependent result type.
    let motive = term!(m,(pi [v0] target));
    let size = term!(m,(pi [v1] nat));
    let decrease = term!(m,("InvImage" [u 1] v4 nat order v2 v0 v1));
    let step = term!(m,(pi [v2 (pi [v3 decrease] (v4 v1))] (v3 v1)));
    let result = term!(m,(pi [v4 (lt (v3 v0) v1)] (v5 v1)));
    let branch = term!(m,(pi [v5 (lt (v4 v0) v1)] (v6 v1)));
    decl!(m, def "WellFounded.Nat.fix.go" [u v]
        [domain motive size step nat] result =>
        ("Nat.rec" [(IMax u v)] (fun [nat] branch)
            (fun [v4 (lt (v3 v0) zero)]
                ("False.elim" [v] (v5 v1) ("WellFounded.Nat.fix.go._proof_1" [u] v6 v4 v1 v0)))
            (fun [nat branch v6 (lt (v5 v0) (succ v2))]
                (v5 v1 (fun [v8 ("InvImage" [u 1] v9 nat order v7 v0 v2)]
                    (v4 v1 ("WellFounded.Nat.fix._proof_1" [u] v10 v8 v5 v3 v2 v1 v0)))))
            v0));
    m.signature(
        "WellFounded.Nat.fix.go",
        3,
        &[
            "?α", "?motive", ARROW, "h", ARROW, "F", "x", ARROW, "y", ARROW, X1, X2, "fuel", "x",
            ARROW,
        ],
    )?;

    let add = term!(m,("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let one = m.numeral(nat, "1");
    let eager = term!(m, "WellFounded.Nat.eager");
    let start = term!(m,(add (v1 v0) one));
    decl!(m, thm "WellFounded.Nat.fix._proof_2" [u_1] [(sort u_1) measure v1]
        (lt (v1 v0) (eager start)) =>
        ("Eq.rec" [0 1] nat start
            (fun [nat ("Eq" [1] nat (add (v2 v1) one) v0)] (lt (v3 v2) v1))
            ("Nat.lt_succ_self" (v1 v0)) (eager start)
            ("Eq.symm" [1] nat (eager start) start ("WellFounded.Nat.eager_eq" start))));
    m.signature("WellFounded.Nat.fix._proof_2", 0, &["?α", "h", ARROW, "x"])?;
    decl!(m, def "WellFounded.Nat.fix" [u v] [domain motive size step v3] (v3 v0) =>
        ("WellFounded.Nat.fix.go" [u v] v4 v3 v2 v1 (eager (add (v2 v0) one)) v0
            ("WellFounded.Nat.fix._proof_2" [u] v4 v2 v0)));
    m.signature(
        "WellFounded.Nat.fix",
        6,
        &[
            "?α", "?motive", ARROW, "h", ARROW, "F", "x", ARROW, "y", ARROW, X1, X2, "x",
        ],
    )
}

// Eager keeps the symbolic fuel behind a comparison. Both outcomes
// return n. Prove that fact by eliminating the Boolean and its witness.
fn guard(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4] = m.vars();
    let b = term!(m, "Bool");
    let nat = term!(m, "Nat");
    let test = term!(m,("Nat.beq" v0 v0));
    let condition = term!(m,("Eq" [1] b test "Bool.true"));
    let decision = term!(m,("instDecidableEqBool" test "Bool.true"));
    decl!(m, def "WellFounded.Nat.eager" [] [nat] nat =>
        ("ite" [1] nat condition decision v0 v0));
    m.signature("WellFounded.Nat.eager", 5, &["n"])?;

    let claim = term!(m,(fun [(sort 0) nat b]
        (pi [("Bool.Reflects" v0 v2)]
            ("Eq" [1] nat
                ("Bool.casesOn" [1] (fun [b] (pi [("Bool.Reflects" v0 v4)] nat))
                    v1 (fun [("Not" v3)] v3) (fun [v3] v3) v0) v2))));
    decl!(m, thm "WellFounded.Nat.eager_eq" [] [nat]
        ("Eq" [1] nat ("WellFounded.Nat.eager" v0) v0) =>
        ("Bool.rec" [0] (claim condition v0)
            (fun [("Not" condition)] ("Eq.refl" [1] nat v1))
            (fun [condition] ("Eq.refl" [1] nat v1))
            ("Decidable.decide" condition decision)
            ("Decidable.reflects_decide" condition decision)));
    m.signature("WellFounded.Nat.eager_eq", 0, &["n"])
}
