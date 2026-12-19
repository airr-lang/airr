//! Computation underlying Decidable and Nat order.
use super::*;

// Reflects connects a Boolean value to a proof of the proposition or its negation.
pub(crate) fn decisions(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
    let bool_ty = term!(m, "Bool");
    let prop = term!(m, (sort 0));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");

    decl!(m, def "Bool.casesOn" [u]
        [(pi [bool_ty] (sort u)) bool_ty (v1 falsity) (v2 truth)] (v3 v2) =>
        ("Bool.rec" [u] v3 v1 v0 v2));

    decl!(m, def "Bool.Reflects.match_1" [u_1]
        [(pi [bool_ty prop] (sort u_1)) bool_ty prop (pi [prop] (v3 falsity v0))
            (pi [prop] (v4 truth v0))]
            (v4 v3 v2) =>
        ("Bool.casesOn" [u_1] (fun [bool_ty] (v5 v0 v3)) v3 (v1 v2) (v0 v2)));

    decl!(m, def "Bool.Reflects" [] [bool_ty prop] prop =>
        ("Bool.Reflects.match_1" [1] (fun [bool_ty prop] prop) v1 v0 (fun [prop] ("Not" v0))
            (fun [prop] v0)));

    decl!(m, def "Decidable.decide" [] [prop ("Decidable" v0)] bool_ty =>
        (proj "Decidable" 0 v0));

    decl!(m, thm "Decidable.reflects_decide" []
        [prop ("Decidable" v0)] ("Bool.Reflects" ("Decidable.decide" v1 v0) v1) =>
        (proj "Decidable" 1 v0));

    decl!(m, def "Nat.decEq.match_1" []
        [(pi [bool_ty] prop) bool_ty (pi [(eq_bool v0 truth)] (v2 truth))
            (pi [(eq_bool v1 falsity)] (v3 falsity))]
            (v3 v2) =>
        ((fun [bool_ty]
             ("Bool.casesOn" [0] (fun [bool_ty] (pi [(eq_bool v4 v0)] (v6 v1))) v0 v1 v2))
            v2 ("Eq.refl" [1] bool_ty v2)));
}

pub(crate) fn comparison(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, _, v6] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let bool_ty = term!(m, "Bool");

    decl!(m, def "dite" [u]
        [(sort u) prop ("Decidable" v0) (pi [v1] v3) (pi [("Not" v2)] v4)] v4 =>
        ("Bool.casesOn" [u] (fun [bool_ty] (pi [("Bool.Reflects" v0 v4)] v6))
            ("Decidable.decide" v3 v2) v0 v1 ("Decidable.reflects_decide" v3 v2)));

    decl!(m, def "ite" [u] [(sort u) prop ("Decidable" v0) v2 v3] v4 =>
        ("dite" [u] v4 v3 v2 (fun [v3] v2) (fun [("Not" v3)] v1)));

    decl!(m, def "Nat.decLe" [] [nat nat] ("Decidable" (le v1 v0)) =>
        ("Decidable.intro" (le v1 v0) ("Nat.ble" v1 v0) ("Nat.decLe._proof_1" v1 v0)));

    decl!(m, def "Nat.decLt" [] [nat nat] ("Decidable" (lt v1 v0)) => ("Nat.decLe" (succ v1) v0));
}

pub(crate) fn cases(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lit0 = m.node(Expr::Nat("0".into()));
    let lit1 = m.node(Expr::Nat("1".into()));

    decl!(m, def "Nat.ctorIdx" [] [nat] nat =>
        ("Nat.casesOn" [1] (fun [nat] nat) v0 lit0 (fun [nat] lit1)));

    decl!(m, def "Nat.le.casesOn" []
        [nat (pi [nat ("Nat.le" v1 v0)] prop) nat ("Nat.le" v2 v0) (v2 v3 ("Nat.le.refl" v3))
            (pi [nat ("Nat.le" v5 v0)] (v5 (succ v1) ("Nat.le.step" v6 v1 v0)))]
            (v4 v3 v2) =>
        ("Nat.le.rec" v5 v4 v1 (fun [nat ("Nat.le" v6 v0) (v6 v1 v0)] (v3 v2 v1)) v3 v2));
}
