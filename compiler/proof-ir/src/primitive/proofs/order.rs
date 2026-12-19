//! The logical support for decidable natural number order.
use super::*;

pub(crate) fn transitive(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    decl!(m, thm "Nat.le_refl" [] [nat] (le v0 v0) => ("Nat.le.refl" v0));
    decl!(m, thm "Nat.le.brecOn" []
        [nat (pi [nat ("Nat.le" v1 v0)] prop) nat ("Nat.le" v2 v0)
            (pi [nat ("Nat.le" v4 v0) ("Nat.le.below" v5 v4 v1 v0)] (v5 v2 v1))]
            (v3 v2 v1) =>
        (v0 v2 v1
            ("Nat.le.rec" v4 ("Nat.le.below" v4 v3) ("Nat.le.below.refl" v4 v3)
                (fun [nat ("Nat.le" v5 v0) ("Nat.le.below" v6 v5 v1 v0)]
                    ("Nat.le.below.step" v7 v6 v2 v1 v0 (v3 v2 v1 v0)))
                v2 v1)));

    decl!(m, def "Nat.le.below.casesOn" []
        [nat (pi [nat ("Nat.le" v1 v0)] prop)
            (pi [nat ("Nat.le" v2 v0) ("Nat.le.below" v3 v2 v1 v0)] prop) nat ("Nat.le" v3 v0)
            ("Nat.le.below" v4 v3 v1 v0)
            (v3 v5 ("Nat.le.refl" v5) ("Nat.le.below.refl" v5 v4))
            (pi [nat ("Nat.le" v7 v0) ("Nat.le.below" v8 v7 v1 v0) (v8 v2 v1)]
                (v8 (succ v3) ("Nat.le.step" v10 v3 v2)
                    ("Nat.le.below.step" v10 v9 v3 v2 v1 v0)))]
            (v5 v4 v3 v2) =>
        ("Nat.le.below.rec" v7 v6 v5 v1
            (fun [nat ("Nat.le" v8 v0) ("Nat.le.below" v9 v8 v1 v0) (v9 v2 v1) (v9 v3 v2 v1)]
                (v5 v4 v3 v2 v1))
            v4 v3 v2));

    transitive_cases(m);
    transitivity(m);
}

pub(crate) fn comparison(m: &mut Model) {
    zero_and_successor(m);
    from_comparison(m);
    to_comparison(m);
    step_cases(m);
}

pub(crate) fn logic(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
    let prop = term!(m, (sort 0));
    decl!(m, def "Eq.casesOn" [u u_1]
        [(sort u_1) v0 (pi [v1 ("Eq" [u_1] v2 v1 v0)] (sort u)) v2 ("Eq" [u_1] v3 v2 v0)
            (v2 v3 ("Eq.refl" [u_1] v4 v3))]
            (v3 v2 v1) =>
        ("Eq.rec" [u u_1] v5 v4 v3 v0 v2 v1));

    decl!(m, def "rfl" [u] [(sort u) v0] ("Eq" [u] v1 v0 v0) => ("Eq.refl" [u] v1 v0));

    decl!(m, thm "congrArg" [u v]
        [(sort u) (sort v) v1 v2 (pi [v3] v3) ("Eq" [u] v4 v2 v1)] ("Eq" [v] v4 (v1 v3) (v1 v2)) =>
        ("Eq.rec" [0 u] v5 v3 (fun [v5 ("Eq" [u] v6 v4 v0)] ("Eq" [v] v6 (v3 v5) (v3 v1)))
            ("rfl" [v] v4 (v1 v3)) v2 v0));

    decl!(m, def "Eq.ndrec" [u1 u2]
        [(sort u2) v0 (pi [v1] (sort u1)) (v0 v1) v3 ("Eq" [u2] v4 v3 v0)] (v3 v1) =>
        ("Eq.rec" [u1 u2] v5 v4 (fun [v5 ("Eq" [u2] v6 v5 v0)] (v5 v1)) v2 v1 v0));

    decl!(m, thm "Eq.symm" [u] [(sort u) v0 v1 ("Eq" [u] v2 v1 v0)] ("Eq" [u] v3 v1 v2) =>
        ("Eq.rec" [0 u] v3 v2 (fun [v3 ("Eq" [u] v4 v3 v0)] ("Eq" [u] v5 v1 v4))
            ("rfl" [u] v3 v2) v1 v0));

    decl!(m, def "cast" [u] [(sort u) (sort u) ("Eq" [(succ u)] (sort u) v1 v0) v2] v2 =>
        ("Eq.rec" [u (succ u)] (sort u) v3 (fun [(sort u) ("Eq" [(succ u)] (sort u) v4 v0)] v1)
            v0 v2 v1));

    decl!(m, thm "eq_of_heq" [u] [(sort u) v0 v1 ("HEq" [u] v2 v1 v2 v0)] ("Eq" [u] v3 v2 v1) =>
        (let
            (pi
                [(sort u) (sort u) v1 v1 ("HEq" [u] v3 v1 v2 v0)
                    ("Eq" [(succ u)] (sort u) v4 v3)]
                ("Eq" [u] v4 ("cast" [u] v5 v4 v0 v3) v2))
            (fun [(sort u) (sort u) v1 v1 ("HEq" [u] v3 v1 v2 v0)]
                ("HEq.rec" [0 u] v4 v2
                    (fun [(sort u) v0 ("HEq" [u] v6 v4 v1 v0)]
                        (pi [("Eq" [(succ u)] (sort u) v7 v2)]
                            ("Eq" [u] v3 ("cast" [u] v8 v3 v0 v6) v2)))
                    (fun [("Eq" [(succ u)] (sort u) v4 v4)]
                        ("rfl" [u] v5 ("cast" [u] v5 v5 v0 v3)))
                    v3 v1 v0))
            (v0 v4 v4 v3 v2 v1 ("rfl" [(succ u)] (sort u) v4))));

    decl!(m, def "absurd" [v] [prop (sort v) v1 ("Not" v2)] v2 =>
        ("False.rec" [v] (fun ["False"] v3) (v0 v1)));
}

pub(crate) fn constructor_equality(m: &mut Model) {
    let lit0 = m.node(Expr::Nat("0".into()));
    let lit1 = m.node(Expr::Nat("1".into()));
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let eq = term!(m, ("Eq" [1] nat));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));

    let same = term!(m, (fun [nat]
                                ("Bool.rec" [1] (fun [bool_ty] prop) "False" "True"
                                    ("Nat.beq" v0 v0))));
    decl!(m, def "_private.Init.Prelude.0.noConfusion_of_Nat.aux._f" []
        [nat ("Nat.below" [0] same v0)]
            ("Bool.rec" [1] (fun [bool_ty] prop) "False" "True" ("Nat.beq" v1 v1)) =>
        ("_private.Init.Prelude.0.noConfusion_of_Nat.aux.match_1_1"
            (fun [nat]
                (pi [("Nat.below" [0] same v0)]
                    ("Bool.rec" [1] (fun [bool_ty] prop) "False" "True" ("Nat.beq" v1 v1))))
            v1 (fun ["Unit" ("Nat.below" [0] same zero)] "True.intro")
            (fun [nat ("Nat.below" [0] same (succ v0))] (proj "PProd" 0 v0)) v0));

    decl!(m, thm "_private.Init.Prelude.0.noConfusion_of_Nat.aux" []
        [nat] ("Bool.rec" [1] (fun [bool_ty] prop) "False" "True" ("Nat.beq" v0 v0)) =>
        ("Nat.brecOn" [0] same v0 "_private.Init.Prelude.0.noConfusion_of_Nat.aux._f"));
    decl!(m, thm "noConfusion_of_Nat" [u]
        [(sort u) (pi [v0] nat) v1 v2 ("Eq" [u] v3 v1 v0)]
            ("Bool.rec" [1] (fun [bool_ty] prop) "False" "True" ("Nat.beq" (v3 v2) (v3 v1))) =>
        ("Eq.rec" [0 1] nat (v3 v2)
            (fun [nat (eq (v4 v3) v0)]
                ("Bool.rec" [1] (fun [bool_ty] prop) "False" "True" ("Nat.beq" (v5 v4) v1)))
            ("_private.Init.Prelude.0.noConfusion_of_Nat.aux" (v3 v2)) (v3 v1)
            ("congrArg" [u 1] v4 nat v2 v1 v3 v0)));

    decl!(m, def "Bool.ctorIdx" [] [bool_ty] nat =>
        ("Bool.casesOn" [1] (fun [bool_ty] nat) v0 lit0 lit1));

    decl!(m, def "Bool.noConfusionType" [u] [(sort u) bool_ty bool_ty] (sort u) =>
        ("Bool.casesOn" [(succ u)] (fun [bool_ty] (sort u)) v1
            ("Bool.casesOn" [(succ u)] (fun [bool_ty] (sort u)) v0 (pi [v2] v3) v2)
            ("Bool.casesOn" [(succ u)] (fun [bool_ty] (sort u)) v0 v2 (pi [v2] v3))));

    decl!(m, def "Bool.noConfusion" [u]
        [(sort u) bool_ty bool_ty (eq_bool v1 v0)] ("Bool.noConfusionType" [u] v3 v2 v1) =>
        ("Eq.ndrec" [u 1] bool_ty v2 (fun [bool_ty] ("Bool.noConfusionType" [u] v4 v3 v0))
            ("Bool.casesOn" [u] (fun [bool_ty] ("Bool.noConfusionType" [u] v4 v0 v0)) v2
                (fun [v3] v0) (fun [v3] v0))
            v1 v0));

    decl!(m, def "Nat.noConfusionType" [u] [(sort u) nat nat] (sort u) =>
        ("Nat.casesOn" [(succ u)] (fun [nat] (sort u)) v1
            ("Nat.casesOn" [(succ u)] (fun [nat] (sort u)) v0 (pi [v2] v3) (fun [nat] v3))
            (fun [nat]
                ("Nat.casesOn" [(succ u)] (fun [nat] (sort u)) v1 v3
                    (fun [nat] (pi [(pi [(eq v1 v0)] v5)] v5))))));

    decl!(m, def "Nat.noConfusion" [u]
        [(sort u) nat nat (eq v1 v0)] ("Nat.noConfusionType" [u] v3 v2 v1) =>
        ("Eq.ndrec" [u 1] nat v2 (fun [nat] ("Nat.noConfusionType" [u] v4 v3 v0))
            ("Nat.casesOn" [u] (fun [nat] ("Nat.noConfusionType" [u] v4 v0 v0)) v2 (fun [v3] v0)
                (fun [nat (pi [(eq v0 v0)] v5)] (v0 ("Eq.refl" [1] nat v1))))
            v1 v0));
}

// Different private names can have identical definitions. Keep those names distinct.
pub(crate) fn matching(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, _, v7, v8, v9] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");
    let n0 = m.numeral(nat, "0");

    for name in [
        "_private.Init.Prelude.0.noConfusion_of_Nat.aux.match_1_1",
        "_private.Init.Prelude.0.Nat.zero_le.match_1_1",
        "_private.Init.Prelude.0.Nat.pred_le.match_1_1",
        "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_5",
    ] {
        decl!(m, def name []
            [(pi [nat] prop) nat (pi ["Unit"] (v2 zero)) (pi [nat] (v3 (succ v0)))] (v3 v2) =>
            ("Nat.casesOn" [0] (fun [nat] (v4 v0)) v2 (v1 "Unit.unit") (fun [nat] (v1 v0))));
    }
    for name in [
        "_private.Init.Prelude.0.Nat.le_of_ble_eq_true.match_1_1",
        "_private.Init.Prelude.0.Nat.ble_succ_eq_true.match_1_1",
    ] {
        decl!(m, def name []
            [(pi [nat nat (eq_bool ("Nat.ble" v1 v0) truth)] prop) nat nat
                (eq_bool ("Nat.ble" v1 v0) truth)
                (pi [nat (eq_bool ("Nat.ble" n0 v0) truth)] (v5 n0 v1 v0))
                (pi [nat nat (eq_bool ("Nat.ble" (succ v1) (succ v0)) truth)]
                    (v7 (succ v2) (succ v1) v0))]
                (v5 v4 v3 v2) =>
            ("Nat.casesOn" [0] (fun [nat] (pi [(eq_bool ("Nat.ble" v0 v4) truth)] (v7 v1 v5 v0)))
                v4 (fun [(eq_bool ("Nat.ble" zero v3) truth)] (v2 v4 v0))
                (fun [nat (eq_bool ("Nat.ble" (succ v0) v4) truth)]
                    ("Nat.casesOn" [0]
                        (fun [nat]
                            (pi [(eq_bool ("Nat.ble" (succ v2) v0) truth)]
                                (v9 (succ v3) v1 v0)))
                        v5
                        (fun [(eq_bool ("Nat.ble" (succ v1) zero) truth)]
                            ("False.elim" [0] (v8 (succ v2) zero v0)
                                ("Eq.casesOn" [0 1] bool_ty ("Nat.ble" (succ v2) zero)
                                    (fun [bool_ty (eq_bool ("Nat.ble" (succ v3) zero) v0)]
                                        (pi
                                            [(eq_bool truth v1)
                                                ("HEq" [0]
                                                    (eq_bool ("Nat.ble" (succ v5) zero)
                                                        truth)
                                                    v3
                                                    (eq_bool ("Nat.ble" (succ v5) zero)
                                                        v2)
                                                    v1)]
                                            "False"))
                                    truth v0
                                    (fun [(eq_bool truth ("Nat.ble" (succ v2) zero))]
                                        ("False.elim" [0]
                                            (pi
                                                [("HEq" [0]
                                                     (eq_bool
                                                         ("Nat.ble" (succ v3) zero)
                                                         truth)
                                                     v1
                                                     (eq_bool
                                                         ("Nat.ble" (succ v3) zero)
                                                         ("Nat.ble" (succ v3) zero))
                                                     ("Eq.refl" [1] bool_ty
                                                         ("Nat.ble" (succ v3) zero)))]
                                                "False")
                                            ("noConfusion_of_Nat" [1] bool_ty
                                                "Bool.ctorIdx" truth falsity v0)))
                                    ("Eq.refl" [1] bool_ty truth)
                                    ("HEq.refl" [0]
                                        (eq_bool ("Nat.ble" (succ v2) zero) truth) v0))))
                        (fun [nat (eq_bool ("Nat.ble" (succ v2) (succ v0)) truth)]
                            (v4 v3 v1 v0))
                        v0))
                v2));
    }
    for name in [
        "_private.Init.Prelude.0.Nat.ble_self_eq_true.match_1_1",
        "_private.Init.Prelude.0.Nat.not_succ_le_self.match_1_1",
    ] {
        decl!(m, def name []
            [(pi [nat] prop) nat (pi ["Unit"] (v2 n0)) (pi [nat] (v3 (succ v0)))] (v3 v2) =>
            ("Nat.casesOn" [0] (fun [nat] (v4 v0)) v2 (v1 "Unit.unit") (fun [nat] (v1 v0))));
    }
}

fn zero_and_successor(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let n0 = m.numeral(nat, "0");
    let n1 = m.numeral(nat, "1");

    let lower_bound = term!(m, (fun [nat] (le n0 v0)));
    decl!(m, def "Nat.zero_le._f" [] [nat ("Nat.below" [0] lower_bound v0)] (le n0 v1) =>
        ("_private.Init.Prelude.0.Nat.zero_le.match_1_1"
            (fun [nat] (pi [("Nat.below" [0] lower_bound v0)] (le n0 v1))) v1
            (fun ["Unit" ("Nat.below" [0] lower_bound zero)] ("Nat.le.refl" n0))
            (fun [nat ("Nat.below" [0] lower_bound (succ v0))]
                ("Nat.le.step" n0 v1 (proj "PProd" 0 v0)))
            v0));

    decl!(m, thm "Nat.zero_le" [] [nat] (le n0 v0) =>
        ("Nat.brecOn" [0] lower_bound v0 "Nat.zero_le._f"));
    decl!(m, thm "Nat.succ_le_succ" [] [nat nat (le v1 v0)] (le (succ v2) (succ v1)) =>
        (let (pi [nat (le v3 v0)] prop) (fun [nat (le v3 v0)] (le (succ v4) (succ v1)))
            ("Nat.le.brecOn" v3 (fun [nat (le v4 v0)] (v2 v1 v0)) v2 v1
                (fun
                    [nat (le v4 v0)
                        ("Nat.le.below" v5 (fun [nat (le v6 v0)] (v4 v1 v0)) v1 v0)]
                    ("_private.Init.Prelude.0.Nat.succ_le_succ.match_1_7" v6 v3
                        (fun
                            [nat (le v7 v0)
                                ("Nat.le.below" v8 (fun [nat (le v9 v0)] (v7 v1 v0)) v1 v0)]
                            (le (succ v9) (succ v2)))
                        v2 v1 v0 (fun ["Unit"] ("Nat.le.refl" (succ v7)))
                        (fun
                            [nat ("Nat.le" v7 v0)
                                ("Nat.le.below" v8 (fun [nat (le v9 v0)] (v7 v1 v0)) v1 v0)
                                (v6 v2 v1)]
                            ("Nat.le.step" (succ v10) (add v3 n1) v0)))))));
}

fn from_comparison(m: &mut Model) {
    let [v0, v1, v2, v3] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let succ = term!(m, "Nat.succ");
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let truth = term!(m, "Bool.true");
    let n0 = m.numeral(nat, "0");

    let sound = term!(m, (fun [nat] (pi [nat (eq_bool ("Nat.ble" v1 v0) truth)] (le v2 v1))));
    decl!(m, def "Nat.le_of_ble_eq_true._f" []
        [nat ("Nat.below" [0] sound v0) nat (eq_bool ("Nat.ble" v2 v0) truth)] (le v3 v1) =>
        ("_private.Init.Prelude.0.Nat.le_of_ble_eq_true.match_1_1"
            (fun [nat nat (eq_bool ("Nat.ble" v1 v0) truth)]
                (pi [("Nat.below" [0] sound v2)] (le v3 v2)))
            v3 v1 v0
            (fun [nat (eq_bool ("Nat.ble" n0 v0) truth) ("Nat.below" [0] sound n0)]
                ("Nat.zero_le" v2))
            (fun
                [nat nat (eq_bool ("Nat.ble" (succ v1) (succ v0)) truth)
                    ("Nat.below" [0] sound (succ v2))]
                ("Nat.succ_le_succ" v3 v2 ((proj "PProd" 0 v0) v2 v1)))
            v2));

    decl!(m, thm "Nat.le_of_ble_eq_true" []
        [nat nat (eq_bool ("Nat.ble" v1 v0) truth)] (le v2 v1) =>
        ("Nat.brecOn" [0] sound v2 "Nat.le_of_ble_eq_true._f" v1 v0));
}

fn to_comparison(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");
    let n0 = m.numeral(nat, "0");

    let reflexive = term!(m, (fun [nat] (eq_bool ("Nat.ble" v0 v0) truth)));
    decl!(m, def "Nat.ble_self_eq_true._f" []
        [nat ("Nat.below" [0] reflexive v0)] (eq_bool ("Nat.ble" v1 v1) truth) =>
        ("_private.Init.Prelude.0.Nat.ble_self_eq_true.match_1_1"
            (fun [nat] (pi [("Nat.below" [0] reflexive v0)] (eq_bool ("Nat.ble" v1 v1) truth)))
            v1
            (fun ["Unit" ("Nat.below" [0] reflexive n0)] ("rfl" [1] bool_ty ("Nat.ble" n0 n0)))
            (fun [nat ("Nat.below" [0] reflexive (succ v0))] (proj "PProd" 0 v0)) v0));

    decl!(m, thm "Nat.ble_self_eq_true" [] [nat] (eq_bool ("Nat.ble" v0 v0) truth) =>
        ("Nat.brecOn" [0] reflexive v0 "Nat.ble_self_eq_true._f"));
    let monotone = term!(m, (fun [nat]
                                (pi [nat (eq_bool ("Nat.ble" v1 v0) truth)]
                                    (eq_bool ("Nat.ble" v2 (succ v1)) truth))));
    decl!(m, def "Nat.ble_succ_eq_true._f" []
        [nat ("Nat.below" [0] monotone v0) nat (eq_bool ("Nat.ble" v2 v0) truth)]
            (eq_bool ("Nat.ble" v3 (succ v1)) truth) =>
        ("_private.Init.Prelude.0.Nat.ble_succ_eq_true.match_1_1"
            (fun [nat nat (eq_bool ("Nat.ble" v1 v0) truth)]
                (pi [("Nat.below" [0] monotone v2)] (eq_bool ("Nat.ble" v3 (succ v2)) truth)))
            v3 v1 v0
            (fun [nat (eq_bool ("Nat.ble" n0 v0) truth) ("Nat.below" [0] monotone n0)]
                ("rfl" [1] bool_ty ("Nat.ble" n0 (succ v2))))
            (fun
                [nat nat (eq_bool ("Nat.ble" (succ v1) (succ v0)) truth)
                    ("Nat.below" [0] monotone (succ v2))]
                ((proj "PProd" 0 v0) v2 v1))
            v2));

    decl!(m, thm "Nat.ble_succ_eq_true" []
        [nat nat (eq_bool ("Nat.ble" v1 v0) truth)] (eq_bool ("Nat.ble" v2 (succ v1)) truth) =>
        ("Nat.brecOn" [0] monotone v2 "Nat.ble_succ_eq_true._f" v1 v0));
    decl!(m, thm "Nat.ble_eq_true_of_le" []
        [nat nat (le v1 v0)] (eq_bool ("Nat.ble" v2 v1) truth) =>
        (let (pi [nat (le v3 v0)] prop) (fun [nat (le v3 v0)] (eq_bool ("Nat.ble" v4 v1) truth))
            ("Nat.le.brecOn" v3 (fun [nat (le v4 v0)] (v2 v1 v0)) v2 v1
                (fun
                    [nat (le v4 v0)
                        ("Nat.le.below" v5 (fun [nat (le v6 v0)] (v4 v1 v0)) v1 v0)]
                    ("_private.Init.Prelude.0.Nat.ble_eq_true_of_le.match_1_7" v6 v3
                        (fun
                            [nat (le v7 v0)
                                ("Nat.le.below" v8 (fun [nat (le v9 v0)] (v7 v1 v0)) v1 v0)]
                            (eq_bool ("Nat.ble" v9 v2) truth))
                        v2 v1 v0 (fun ["Unit"] ("Nat.ble_self_eq_true" v7))
                        (fun
                            [nat ("Nat.le" v7 v0)
                                ("Nat.le.below" v8 (fun [nat (le v9 v0)] (v7 v1 v0)) v1 v0)
                                (v6 v2 v1)]
                            ("Nat.ble_succ_eq_true" v10 v3 v0)))))));

    decl!(m, thm "Nat.not_le_of_not_ble_eq_true" []
        [nat nat ("Not" (eq_bool ("Nat.ble" v1 v0) truth))] ("Not" (le v2 v1)) =>
        (fun [(le v2 v1)]
            ("absurd" [0] (eq_bool ("Nat.ble" v3 v2) truth) "False"
                ("Nat.ble_eq_true_of_le" v3 v2 v0) v1)));

    decl!(m, thm "Nat.decLe._proof_1" []
        [nat nat] ("Bool.Reflects" ("Nat.ble" v1 v0) (le v1 v0)) =>
        ("Nat.decEq.match_1" (fun [bool_ty] ("Bool.Reflects" v0 (le v2 v1))) ("Nat.ble" v1 v0)
            (fun [(eq_bool ("Nat.ble" v1 v0) truth)] ("Nat.le_of_ble_eq_true" v2 v1 v0))
            (fun [(eq_bool ("Nat.ble" v1 v0) falsity)]
                ("Nat.not_le_of_not_ble_eq_true" v2 v1
                    (fun [(eq_bool ("Nat.ble" v2 v1) truth)]
                        ("Bool.noConfusion" [0] "False" truth falsity
                            ("Eq.rec" [0 1] bool_ty ("Nat.ble" v3 v2)
                                (fun [bool_ty (eq_bool ("Nat.ble" v4 v3) v0)]
                                    (eq_bool v1 falsity))
                                v1 truth v0)))))));
}

// The induction hypothesis moves under one more binder with each transport.
// Build its motive at each depth for the two matches on Nat.le.below.
fn step_cases(m: &mut Model) {
    let [
        v0,
        v1,
        v2,
        v3,
        v4,
        v5,
        v6,
        v7,
        v8,
        v9,
        v10,
        v11,
        v12,
        v13,
        v14,
        v15,
        v16,
        v17,
        v18,
    ] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));

    let motives = m
        .vars::<19>()
        .map(|i| term!(m, (fun [nat (le i v0)] (i v1 v0))));
    for name in [
        "_private.Init.Prelude.0.Nat.succ_le_succ.match_1_7",
        "_private.Init.Prelude.0.Nat.ble_eq_true_of_le.match_1_7",
    ] {
        decl!(m, def name []
            [nat (pi [nat (le v1 v0)] prop)
                (pi [nat (le v2 v0) ("Nat.le.below" v3 {motives[4]} v1 v0)] prop) nat
                (le v3 v0) ("Nat.le.below" v4 {motives[5]} v1 v0)
                (pi ["Unit"] (v4 v6 ("Nat.le.refl" v6) ("Nat.le.below.refl" v6 {motives[7]})))
                (pi [nat ("Nat.le" v7 v0) ("Nat.le.below" v8 {motives[9]} v1 v0) (v8 v2 v1)]
                    (v8 (succ v3) ("Nat.le.step" v10 v3 v2)
                        ("Nat.le.below.step" v10 {motives[11]} v3 v2 v1 v0)))]
                (v5 v4 v3 v2) =>
            ("Nat.le.below.casesOn" v7 {motives[8]}
                (fun [nat ("Nat.le" v8 v0) ("Nat.le.below" v9 {motives[10]} v1 v0)]
                    (pi
                        [(eq v7 v2) ("HEq" [0] (le v11 v8) v7 ("Nat.le" v11 v3) v2)
                            ("HEq" [0] ("Nat.le.below" v12 {motives[13]} v9 v8) v7
                                ("Nat.le.below" v12 {motives[13]} v4 v3) v2)]
                        (v11 v10 v9 v8)))
                v4 v3 v2
                (fun [(eq v4 v7)]
                    ("Eq.ndrec" [0 1] nat v8
                        (fun [nat]
                            (pi
                                [(le v9 v0) ("Nat.le.below" v10 {motives[11]} v1 v0)
                                    ("HEq" [0] (le v11 v2) v1 ("Nat.le" v11 v11)
                                        ("Nat.le.refl" v11))
                                    ("HEq" [0] ("Nat.le.below" v12 {motives[13]} v3 v2) v1
                                        ("Nat.le.below" v12 {motives[13]} v12
                                            ("Nat.le.refl" v12))
                                        ("Nat.le.below.refl" v12 {motives[13]}))]
                                (v11 v4 v3 v2)))
                        (fun
                            [(le v8 v8) ("Nat.le.below" v9 {motives[10]} v9 v0)
                                ("HEq" [0] (le v10 v10) v1 ("Nat.le" v10 v10)
                                    ("Nat.le.refl" v10))]
                            ("Eq.ndrec" [0 0] (le v11 v11) ("Nat.le.refl" v11)
                                (fun [(le v11 v11)]
                                    (pi
                                        [("Nat.le.below" v12 {motives[13]} v12 v0)
                                            ("HEq" [0]
                                                ("Nat.le.below" v13 {motives[14]} v13 v1)
                                                v0
                                                ("Nat.le.below" v13 {motives[14]} v13
                                                    ("Nat.le.refl" v13))
                                                ("Nat.le.below.refl" v13 {motives[14]}))]
                                        (v12 v14 v2 v1)))
                                (fun
                                    [("Nat.le.below" v11 {motives[12]} v11
                                         ("Nat.le.refl" v11))
                                        ("HEq" [0]
                                            ("Nat.le.below" v12 {motives[13]} v12
                                                ("Nat.le.refl" v12))
                                            v0
                                            ("Nat.le.below" v12 {motives[13]} v12
                                                ("Nat.le.refl" v12))
                                            ("Nat.le.below.refl" v12 {motives[13]}))]
                                    ("Eq.ndrec" [0 0]
                                        ("Nat.le.below" v13 {motives[14]} v13
                                            ("Nat.le.refl" v13))
                                        ("Nat.le.below.refl" v13 {motives[14]})
                                        (fun
                                            [("Nat.le.below" v13 {motives[14]} v13
                                                 ("Nat.le.refl" v13))]
                                            (v12 v14 ("Nat.le.refl" v14) v0))
                                        (v7 "Unit.unit") v1
                                        ("Eq.symm" [0]
                                            ("Nat.le.below" v13 {motives[14]} v13
                                                ("Nat.le.refl" v13))
                                            v1 ("Nat.le.below.refl" v13 {motives[14]})
                                            ("eq_of_heq" [0]
                                                ("Nat.le.below" v13 {motives[14]} v13
                                                    ("Nat.le.refl" v13))
                                                v1
                                                ("Nat.le.below.refl" v13 {motives[14]})
                                                v0))))
                                v2
                                ("Eq.symm" [0] (le v11 v11) v2 ("Nat.le.refl" v11)
                                    ("eq_of_heq" [0] (le v11 v11) v2 ("Nat.le.refl" v11) v0))
                                v1))
                        v5 ("Eq.symm" [1] nat v5 v8 v0) v4 v3))
                (fun
                    [nat ("Nat.le" v8 v0) ("Nat.le.below" v9 {motives[10]} v1 v0) (v9 v2 v1)
                        (eq v8 (succ v3))]
                    ("Eq.ndrec" [0 1] nat (succ v4)
                        (fun [nat]
                            (pi
                                [(le v13 v0) ("Nat.le.below" v14 {motives[15]} v1 v0)
                                    ("HEq" [0] (le v15 v2) v1 ("Nat.le" v15 (succ v7))
                                        ("Nat.le.step" v15 v7 v6))
                                    ("HEq" [0] ("Nat.le.below" v16 {motives[17]} v3 v2) v1
                                        ("Nat.le.below" v16 {motives[17]} (succ v8)
                                            ("Nat.le.step" v16 v8 v7))
                                        ("Nat.le.below.step" v16 {motives[17]} v8 v7 v6 v5))]
                                (v15 v4 v3 v2)))
                        (fun
                            [(le v12 (succ v4))
                                ("Nat.le.below" v13 {motives[14]} (succ v5) v0)
                                ("HEq" [0] (le v14 (succ v6)) v1 ("Nat.le" v14 (succ v6))
                                    ("Nat.le.step" v14 v6 v5))]
                            ("Eq.ndrec" [0 0] (le v15 (succ v7)) ("Nat.le.step" v15 v7 v6)
                                (fun [(le v15 (succ v7))]
                                    (pi
                                        [("Nat.le.below" v16 {motives[17]} (succ v8) v0)
                                            ("HEq" [0]
                                                ("Nat.le.below" v17 {motives[18]}
                                                    (succ v9) v1)
                                                v0
                                                ("Nat.le.below" v17 {motives[18]}
                                                    (succ v9) ("Nat.le.step" v17 v9 v8))
                                                ("Nat.le.below.step" v17 {motives[18]}
                                                    v9 v8 v7 v6))]
                                        (v16 (succ v10) v2 v1)))
                                (fun
                                    [("Nat.le.below" v15 {motives[16]} (succ v7)
                                         ("Nat.le.step" v15 v7 v6))
                                        ("HEq" [0]
                                            ("Nat.le.below" v16 {motives[17]} (succ v8)
                                                ("Nat.le.step" v16 v8 v7))
                                            v0
                                            ("Nat.le.below" v16 {motives[17]} (succ v8)
                                                ("Nat.le.step" v16 v8 v7))
                                            ("Nat.le.below.step" v16 {motives[17]} v8 v7
                                                v6 v5))]
                                    ("Eq.ndrec" [0 0]
                                        ("Nat.le.below" v17 {motives[18]} (succ v9)
                                            ("Nat.le.step" v17 v9 v8))
                                        ("Nat.le.below.step" v17 {motives[18]} v9 v8 v7 v6)
                                        (fun
                                            [("Nat.le.below" v17 {motives[18]} (succ v9)
                                                 ("Nat.le.step" v17 v9 v8))]
                                            (v16 (succ v10) ("Nat.le.step" v18 v10 v9) v0))
                                        (v10 v9 v8 v7 v6) v1
                                        ("Eq.symm" [0]
                                            ("Nat.le.below" v17 {motives[18]} (succ v9)
                                                ("Nat.le.step" v17 v9 v8))
                                            v1
                                            ("Nat.le.below.step" v17 {motives[18]} v9 v8
                                                v7 v6)
                                            ("eq_of_heq" [0]
                                                ("Nat.le.below" v17 {motives[18]}
                                                    (succ v9) ("Nat.le.step" v17 v9 v8))
                                                v1
                                                ("Nat.le.below.step" v17 {motives[18]}
                                                    v9 v8 v7 v6)
                                                v0))))
                                v2
                                ("Eq.symm" [0] (le v15 (succ v7)) v2
                                    ("Nat.le.step" v15 v7 v6)
                                    ("eq_of_heq" [0] (le v15 (succ v7)) v2
                                        ("Nat.le.step" v15 v7 v6) v0))
                                v1))
                        v9 ("Eq.symm" [1] nat v9 (succ v4) v0) v8 v7))
                ("Eq.refl" [1] nat v4) ("HEq.refl" [0] (le v7 v4) v3)
                ("HEq.refl" [0] ("Nat.le.below" v7 {motives[8]} v4 v3) v2)));
    }
}

// Transitivity carries one extra inequality through the same transports.
fn transitive_cases(m: &mut Model) {
    let [
        v0,
        v1,
        v2,
        v3,
        v4,
        v5,
        v6,
        v7,
        v8,
        v9,
        v10,
        v11,
        v12,
        v13,
        v14,
        v15,
        v16,
        v17,
        v18,
        v19,
    ] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));

    let motives: [_; 20] = std::array::from_fn(|depth| {
        let i = m.node(Expr::BVar(depth as u64));
        let j = m.node(Expr::BVar(depth as u64 + 1));
        let k = m.node(Expr::BVar(depth as u64 + 2));
        term!(m, (fun [nat (le i v0)] (pi [(le k j)] (j v2 v0 v1))))
    });
    decl!(m, def "_private.Init.Prelude.0.Nat.le_trans.match_1_10" []
        [nat nat (pi [nat (le v2 v1) (le v2 v1)] prop)
            (pi [nat (le v3 v2) (le v3 v1) ("Nat.le.below" v4 {motives[5]} v2 v0)] prop) nat
            (le v4 v3) (le v4 v1) ("Nat.le.below" v5 {motives[6]} v2 v0)
            (pi [(le v7 v6)]
                (v5 v7 v0 ("Nat.le.refl" v7) ("Nat.le.below.refl" v7 {motives[8]})))
            (pi
                [(le v8 v7) nat ("Nat.le" v9 v0) ("Nat.le.below" v10 {motives[11]} v1 v0)
                    (pi [(le v12 v11)] (v11 v3 v0 v2))]
                (v10 (succ v3) v4 ("Nat.le.step" v12 v3 v2)
                    ("Nat.le.below.step" v12 {motives[13]} v3 v2 v1 v0)))]
            (v6 v5 v4 v3 v2) =>
        ("Nat.le.below.casesOn" v8 {motives[9]}
            (fun [nat ("Nat.le" v9 v0) ("Nat.le.below" v10 {motives[11]} v1 v0)]
                (pi
                    [(eq v8 v2) ("HEq" [0] (le v12 v9) v7 ("Nat.le" v12 v3) v2)
                        ("HEq" [0] ("Nat.le.below" v13 {motives[14]} v10 v8) v7
                            ("Nat.le.below" v13 {motives[14]} v4 v3) v2)]
                    (v12 v11 v10 v9 v8)))
            v5 v3 v2
            (fun [(eq v5 v8)]
                ("Eq.ndrec" [0 1] nat v9
                    (fun [nat]
                        (pi
                            [(le v10 v0) ("Nat.le.below" v11 {motives[12]} v1 v0)
                                ("HEq" [0] (le v12 v2) v1 ("Nat.le" v12 v12)
                                    ("Nat.le.refl" v12))
                                ("HEq" [0] ("Nat.le.below" v13 {motives[14]} v3 v2) v1
                                    ("Nat.le.below" v13 {motives[14]} v13
                                        ("Nat.le.refl" v13))
                                    ("Nat.le.below.refl" v13 {motives[14]}))]
                            (v12 v4 v10 v3 v2)))
                    (fun
                        [(le v9 v9) ("Nat.le.below" v10 {motives[11]} v10 v0)
                            ("HEq" [0] (le v11 v11) v1 ("Nat.le" v11 v11)
                                ("Nat.le.refl" v11))]
                        ("Eq.ndrec" [0 0] (le v12 v12) ("Nat.le.refl" v12)
                            (fun [(le v12 v12)]
                                (pi
                                    [("Nat.le.below" v13 {motives[14]} v13 v0)
                                        ("HEq" [0]
                                            ("Nat.le.below" v14 {motives[15]} v14 v1) v0
                                            ("Nat.le.below" v14 {motives[15]} v14
                                                ("Nat.le.refl" v14))
                                            ("Nat.le.below.refl" v14 {motives[15]}))]
                                    (v13 v15 v11 v2 v1)))
                            (fun
                                [("Nat.le.below" v12 {motives[13]} v12 ("Nat.le.refl" v12))
                                    ("HEq" [0]
                                        ("Nat.le.below" v13 {motives[14]} v13
                                            ("Nat.le.refl" v13))
                                        v0
                                        ("Nat.le.below" v13 {motives[14]} v13
                                            ("Nat.le.refl" v13))
                                        ("Nat.le.below.refl" v13 {motives[14]}))]
                                ("Eq.ndrec" [0 0]
                                    ("Nat.le.below" v14 {motives[15]} v14
                                        ("Nat.le.refl" v14))
                                    ("Nat.le.below.refl" v14 {motives[15]})
                                    (fun
                                        [("Nat.le.below" v14 {motives[15]} v14
                                             ("Nat.le.refl" v14))]
                                        (v13 v15 v11 ("Nat.le.refl" v15) v0))
                                    (v7 v10) v1
                                    ("Eq.symm" [0]
                                        ("Nat.le.below" v14 {motives[15]} v14
                                            ("Nat.le.refl" v14))
                                        v1 ("Nat.le.below.refl" v14 {motives[15]})
                                        ("eq_of_heq" [0]
                                            ("Nat.le.below" v14 {motives[15]} v14
                                                ("Nat.le.refl" v14))
                                            v1 ("Nat.le.below.refl" v14 {motives[15]}) v0))))
                            v2
                            ("Eq.symm" [0] (le v12 v12) v2 ("Nat.le.refl" v12)
                                ("eq_of_heq" [0] (le v12 v12) v2 ("Nat.le.refl" v12) v0))
                            v1))
                    v6 ("Eq.symm" [1] nat v6 v9 v0) v4 v3))
            (fun
                [nat ("Nat.le" v9 v0) ("Nat.le.below" v10 {motives[11]} v1 v0)
                    (pi [(le v12 v11)] (v11 v3 v0 v2)) (eq v9 (succ v3))]
                ("Eq.ndrec" [0 1] nat (succ v4)
                    (fun [nat]
                        (pi
                            [(le v14 v0) ("Nat.le.below" v15 {motives[16]} v1 v0)
                                ("HEq" [0] (le v16 v2) v1 ("Nat.le" v16 (succ v7))
                                    ("Nat.le.step" v16 v7 v6))
                                ("HEq" [0] ("Nat.le.below" v17 {motives[18]} v3 v2) v1
                                    ("Nat.le.below" v17 {motives[18]} (succ v8)
                                        ("Nat.le.step" v17 v8 v7))
                                    ("Nat.le.below.step" v17 {motives[18]} v8 v7 v6 v5))]
                            (v16 v4 v14 v3 v2)))
                    (fun
                        [(le v13 (succ v4)) ("Nat.le.below" v14 {motives[15]} (succ v5) v0)
                            ("HEq" [0] (le v15 (succ v6)) v1 ("Nat.le" v15 (succ v6))
                                ("Nat.le.step" v15 v6 v5))]
                        ("Eq.ndrec" [0 0] (le v16 (succ v7)) ("Nat.le.step" v16 v7 v6)
                            (fun [(le v16 (succ v7))]
                                (pi
                                    [("Nat.le.below" v17 {motives[18]} (succ v8) v0)
                                        ("HEq" [0]
                                            ("Nat.le.below" v18 {motives[19]} (succ v9)
                                                v1)
                                            v0
                                            ("Nat.le.below" v18 {motives[19]} (succ v9)
                                                ("Nat.le.step" v18 v9 v8))
                                            ("Nat.le.below.step" v18 {motives[19]} v9 v8
                                                v7 v6))]
                                    (v17 (succ v10) v15 v2 v1)))
                            (fun
                                [("Nat.le.below" v16 {motives[17]} (succ v7)
                                     ("Nat.le.step" v16 v7 v6))
                                    ("HEq" [0]
                                        ("Nat.le.below" v17 {motives[18]} (succ v8)
                                            ("Nat.le.step" v17 v8 v7))
                                        v0
                                        ("Nat.le.below" v17 {motives[18]} (succ v8)
                                            ("Nat.le.step" v17 v8 v7))
                                        ("Nat.le.below.step" v17 {motives[18]} v8 v7 v6
                                            v5))]
                                ("Eq.ndrec" [0 0]
                                    ("Nat.le.below" v18 {motives[19]} (succ v9)
                                        ("Nat.le.step" v18 v9 v8))
                                    ("Nat.le.below.step" v18 {motives[19]} v9 v8 v7 v6)
                                    (fun
                                        [("Nat.le.below" v18 {motives[19]} (succ v9)
                                             ("Nat.le.step" v18 v9 v8))]
                                        (v17 (succ v10) v15 ("Nat.le.step" v19 v10 v9) v0))
                                    (v10 v14 v9 v8 v7 v6) v1
                                    ("Eq.symm" [0]
                                        ("Nat.le.below" v18 {motives[19]} (succ v9)
                                            ("Nat.le.step" v18 v9 v8))
                                        v1
                                        ("Nat.le.below.step" v18 {motives[19]} v9 v8 v7
                                            v6)
                                        ("eq_of_heq" [0]
                                            ("Nat.le.below" v18 {motives[19]} (succ v9)
                                                ("Nat.le.step" v18 v9 v8))
                                            v1
                                            ("Nat.le.below.step" v18 {motives[19]} v9 v8
                                                v7 v6)
                                            v0))))
                            v2
                            ("Eq.symm" [0] (le v16 (succ v7)) v2 ("Nat.le.step" v16 v7 v6)
                                ("eq_of_heq" [0] (le v16 (succ v7)) v2
                                    ("Nat.le.step" v16 v7 v6) v0))
                            v1))
                    v10 ("Eq.symm" [1] nat v10 (succ v4) v0) v8 v7))
            ("Eq.refl" [1] nat v5) ("HEq.refl" [0] (le v8 v5) v3)
            ("HEq.refl" [0] ("Nat.le.below" v8 {motives[9]} v5 v3) v2)));
}

fn transitivity(m: &mut Model) {
    let [
        v0,
        v1,
        v2,
        v3,
        v4,
        v5,
        v6,
        v7,
        v8,
        v9,
        v10,
        v11,
        v12,
        v13,
        v14,
    ] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));

    decl!(m, thm "Nat.le_trans" [] [nat nat nat (le v2 v1) (le v2 v1)] (le v4 v2) =>
        (let (pi [nat (le v5 v4) (le v5 v1)] prop) (fun [nat (le v5 v4) (le v5 v1)] (le v7 v2))
            ("Nat.le.brecOn" v4 (fun [nat (le v5 v0)] (pi [(le v7 v6)] (v3 v2 v0 v1))) v3 v1
                (fun
                    [nat (le v5 v0)
                        ("Nat.le.below" v6
                            (fun [nat (le v7 v0)] (pi [(le v9 v8)] (v5 v2 v0 v1))) v1 v0)
                        (le v8 v7)]
                    ("_private.Init.Prelude.0.Nat.le_trans.match_1_10" v9 v8 v4
                        (fun
                            [nat (le v10 v9) (le v10 v1)
                                ("Nat.le.below" v11
                                    (fun [nat (le v12 v0)]
                                        (pi [(le v14 v13)] (v10 v2 v0 v1)))
                                    v2 v0)]
                            (le v13 v3))
                        v3 v0 v2 v1 (fun [(le v9 v8)] v0)
                        (fun
                            [(le v9 v8) nat ("Nat.le" v10 v0)
                                ("Nat.le.below" v11
                                    (fun [nat (le v12 v0)]
                                        (pi [(le v14 v13)] (v10 v2 v0 v1)))
                                    v1 v0)
                                (pi [(le v13 v12)] (v9 v3 v0 v2))]
                            ("Nat.le.step" v14 v3 (v0 v4)))))
                v2)));

    decl!(m, thm "Nat.lt_of_lt_of_le" [] [nat nat nat] (pi [(lt v2 v1) (le v2 v1)] (lt v4 v2)) =>
        ("Nat.le_trans" (succ v2) v1 v0));
}
