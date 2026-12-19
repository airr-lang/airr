//! Natural quotient and remainder share the same decreasing fuel argument.
use super::*;

pub(crate) fn build(m: &mut Model) {
    predecessor(m);
    subtraction(m);
    decrease(m);
}

fn predecessor(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let sub = term!(m, ("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));
    let n0 = m.numeral(nat, "0");
    let n1 = m.numeral(nat, "1");

    decl!(m, thm "Nat.not_succ_le_zero" [] [nat] (pi [(le (succ v0) n0)] "False") =>
        (let (pi [nat (eq v0 n0) (le (succ v2) v1)] "False")
            (fun [nat (eq v0 n0) (le (succ v2) v1)]
                ("Nat.le.casesOn" (succ v3)
                    (fun [nat ("Nat.le" (succ v4) v0)] (pi [(eq v1 n0)] "False")) v2 v0
                    (fun [(eq (succ v3) n0)] ("Nat.noConfusion" [0] "False" (succ v4) n0 v0))
                    (fun [nat ("Nat.le" (succ v4) v0) (eq (succ v1) n0)]
                        ("Nat.noConfusion" [0] "False" (succ v2) n0 v0))
                    v1))
            (v0 n0 ("rfl" [1] nat n0))));

    decl!(m, def "_private.Init.Prelude.0.Nat.pred_le_pred.match_1_1" []
        [(pi [nat nat (le v1 v0)] prop) nat nat (le v1 v0)
            (pi [nat] (v4 v0 v0 ("Nat.le.refl" v0)))
            (pi [nat ("Nat.le" n0 v0)] (v6 n0 (succ v1) ("Nat.le.step" n0 v1 v0)))
            (pi [nat nat ("Nat.le" (succ v1) v0)]
                (v8 (succ v2) (succ v1) ("Nat.le.step" (succ v2) v1 v0)))]
            (v6 v5 v4 v3) =>
        ("Nat.le.casesOn" v5
            (fun [nat ("Nat.le" v6 v0)]
                (pi [(eq v6 v1) ("HEq" [0] (le v8 v7) v6 ("Nat.le" v8 v2) v1)] (v10 v9 v8 v7)))
            v4 v3
            (fun [(eq v4 v5)]
                ("Eq.ndrec" [0 1] nat v6
                    (fun [nat]
                        (pi
                            [(le v7 v0)
                                ("HEq" [0] (le v8 v1) v0 ("Nat.le" v8 v8)
                                    ("Nat.le.refl" v8))]
                            (v10 v9 v2 v1)))
                    (fun
                        [(le v6 v6)
                            ("HEq" [0] (le v7 v7) v0 ("Nat.le" v7 v7) ("Nat.le.refl" v7))]
                        ("Eq.ndrec" [0 0] (le v8 v8) ("Nat.le.refl" v8)
                            (fun [(le v8 v8)] (v10 v9 v9 v0)) (v5 v8) v1
                            ("Eq.symm" [0] (le v8 v8) v1 ("Nat.le.refl" v8)
                                ("eq_of_heq" [0] (le v8 v8) v1 ("Nat.le.refl" v8) v0))))
                    v5 ("Eq.symm" [1] nat v5 v6 v0) v4))
            (fun [nat ("Nat.le" v6 v0) (eq v6 (succ v1))]
                ("Eq.ndrec" [0 1] nat (succ v2)
                    (fun [nat]
                        (pi
                            [(le v9 v0)
                                ("HEq" [0] (le v10 v1) v0 ("Nat.le" v10 (succ v4))
                                    ("Nat.le.step" v10 v4 v3))]
                            (v12 v11 v2 v1)))
                    (fun
                        [(le v8 (succ v2))
                            ("HEq" [0] (le v9 (succ v3)) v0 ("Nat.le" v9 (succ v3))
                                ("Nat.le.step" v9 v3 v2))]
                        ("Eq.ndrec" [0 0] (le v10 (succ v4)) ("Nat.le.step" v10 v4 v3)
                            (fun [(le v10 (succ v4))] (v12 v11 (succ v5) v0))
                            ("Nat.casesOn" [0]
                                (fun [nat]
                                    (pi [("Nat.le" v0 v5)]
                                        (v13 v1 (succ v6) ("Nat.le.step" v1 v6 v0))))
                                v10 (fun [("Nat.le" zero v4)] (v7 v5 v0))
                                (fun [nat ("Nat.le" (succ v0) v5)] (v7 v1 v6 v0)) v3)
                            v1
                            ("Eq.symm" [0] (le v10 (succ v4)) v1 ("Nat.le.step" v10 v4 v3)
                                ("eq_of_heq" [0] (le v10 (succ v4)) v1
                                    ("Nat.le.step" v10 v4 v3) v0))))
                    v7 ("Eq.symm" [1] nat v7 (succ v2) v0) v6))
            ("Eq.refl" [1] nat v4) ("HEq.refl" [0] (le v5 v4) v3)));

    decl!(m, thm "Nat.le_succ" [] [nat] (le v0 (succ v0)) =>
        ("Nat.le.step" v0 v0 ("Nat.le.refl" v0)));

    decl!(m, thm "Nat.pred_le_pred" []
        [nat nat (le v1 v0)] (le ("Nat.pred" v2) ("Nat.pred" v1)) =>
        ("_private.Init.Prelude.0.Nat.pred_le_pred.match_1_1"
            (fun [nat nat (le v1 v0)] (le ("Nat.pred" v2) ("Nat.pred" v1))) v2 v1 v0
            (fun [nat] ("Nat.le.refl" ("Nat.pred" v0))) (fun [nat ("Nat.le" n0 v0)] v0)
            (fun [nat nat ("Nat.le" (succ v1) v0)]
                ("Nat.le_trans" ("Nat.pred" (succ v2)) (succ ("Nat.pred" (succ v2)))
                    ("Nat.pred" (succ v1)) ("Nat.le_succ" ("Nat.pred" (succ v2))) v0))));

    decl!(m, thm "Nat.le_of_succ_le_succ" []
        [nat nat] (pi [(le (succ v1) (succ v0))] (le v2 v1)) =>
        ("Nat.pred_le_pred" (succ v1) (succ v0)));
    let motive = term!(m, (fun [nat] ("Not" (le (succ v0) v0))));
    decl!(m, def "Nat.not_succ_le_self._f" []
        [nat ("Nat.below" [0] motive v0)] ("Not" (le (succ v1) v1)) =>
        ("_private.Init.Prelude.0.Nat.not_succ_le_self.match_1_1"
            (fun [nat] (pi [("Nat.below" [0] motive v0)] ("Not" (le (succ v1) v1)))) v1
            (fun ["Unit" ("Nat.below" [0] motive n0)] ("Nat.not_succ_le_zero" n0))
            (fun [nat ("Nat.below" [0] motive (succ v0)) (le (succ (succ v1)) (succ v1))]
                ("absurd" [0] (le (add v2 n1) v2) "False"
                    ("Nat.le_of_succ_le_succ" (add v2 n1) v2 v0) (proj "PProd" 0 v1)))
            v0));

    decl!(m, thm "Nat.not_succ_le_self" [] [nat] ("Not" (le (succ v0) v0)) =>
        ("Nat.brecOn" [0] motive v0 "Nat.not_succ_le_self._f"));
    decl!(m, thm "Nat.lt_irrefl" [] [nat] ("Not" (lt v0 v0)) => ("Nat.not_succ_le_self" v0));

    decl!(m, thm "Nat.lt_succ_of_le" [] [nat nat] (pi [(le v1 v0)] (lt v2 (succ v1))) =>
        ("Nat.succ_le_succ" v1 v0));

    decl!(m, thm "Nat.pred_le" [] [nat] (le ("Nat.pred" v0) v0) =>
        ("_private.Init.Prelude.0.Nat.pred_le.match_1_1" (fun [nat] (le ("Nat.pred" v0) v0)) v0
            (fun ["Unit"] ("Nat.le.refl" ("Nat.pred" zero)))
            (fun [nat] ("Nat.le_succ" ("Nat.pred" (succ v0))))));

    decl!(m, thm "Nat.sub_le" [] [nat nat] (le (sub v1 v0) v1) =>
        ("Nat.rec" [0] (fun [nat] (le (sub v2 v0) v2)) ("Nat.le_refl" (sub v1 zero))
            (fun [nat (le (sub v2 v0) v2)]
                ("Nat.le_trans" (sub v3 (succ v1)) ("Nat.sub" v3 v1) v3
                    ("Nat.pred_le" ("Nat.sub" v3 v1)) v0))
            v0));
}

pub(crate) fn cancel(m: &mut Model) {
    let [v0, v1, v2, v3] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let eq = term!(m, ("Eq" [1] nat));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let sub = term!(m, ("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));
    let n1 = m.numeral(nat, "1");

    decl!(m, thm "Nat.succ_sub_succ_eq_sub" []
        [nat nat] (eq (sub (succ v1) (succ v0)) (sub v1 v0)) =>
        ("Nat.rec" [0] (fun [nat] (eq (sub (succ v2) (succ v0)) (sub v2 v0)))
            ("rfl" [1] nat (sub (succ v1) (succ zero)))
            (fun [nat (eq (sub (succ v2) (succ v0)) (sub v2 v0))]
                ("congrArg" [1 1] nat nat ("Nat.sub" (succ v3) (add v1 n1)) ("Nat.sub" v3 v1)
                    "Nat.pred" v0))
            v0));
}

fn subtraction(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let eq = term!(m, ("Eq" [1] nat));
    let sub = term!(m, ("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));
    let n0 = m.numeral(nat, "0");

    decl!(m, def "_private.Init.Prelude.0.Nat.sub_lt.match_1_1" []
        [(pi [nat nat (lt n0 v1) (lt n0 v1)] prop) nat nat (lt n0 v1) (lt n0 v1)
            (pi [nat (lt n0 n0) (lt n0 v1)] (v7 n0 v2 v1 v0))
            (pi [nat (lt n0 (succ v0)) (lt n0 n0)] (v8 (succ v2) n0 v1 v0))
            (pi [nat nat (lt n0 (succ v1)) (lt n0 (succ v1))] (v10 (succ v3) (succ v2) v1 v0))]
            (v7 v6 v5 v4 v3) =>
        ("Nat.casesOn" [0] (fun [nat] (pi [(lt n0 v0)] (v9 v1 v7 v0 v5))) v6
            (fun [(lt n0 zero)] (v3 v6 v0 v4))
            (fun [nat (lt n0 (succ v0))]
                ("Nat.casesOn" [0] (fun [nat] (pi [(lt n0 v0)] (v11 (succ v3) v1 v2 v0))) v7
                    (fun [(lt n0 zero)] (v4 v2 v1 v0))
                    (fun [nat (lt n0 (succ v0))] (v4 v3 v1 v2 v0)) v5))
            v4));

    decl!(m, thm "Nat.sub_lt" [] [nat nat (lt n0 v1) (lt n0 v1)] (lt (sub v3 v2) v3) =>
        ("_private.Init.Prelude.0.Nat.sub_lt.match_1_1"
            (fun [nat nat (lt n0 v1) (lt n0 v1)] (lt (sub v3 v2) v3)) v3 v2 v1 v0
            (fun [nat (lt n0 n0) (lt n0 v1)]
                ("absurd" [0] (lt n0 n0) (lt (sub n0 v2) n0) v1 ("Nat.lt_irrefl" n0)))
            (fun [nat (lt n0 (succ v0)) (lt n0 n0)]
                ("absurd" [0] (lt n0 n0) (lt (sub (succ v2) n0) (succ v2)) v0
                    ("Nat.lt_irrefl" n0)))
            (fun [nat nat (lt n0 (succ v1)) (lt n0 (succ v1))]
                ("Eq.rec" [0 1] nat (sub v3 v2)
                    (fun [nat (eq (sub v4 v3) v0)] (lt v1 (succ v5)))
                    (let (lt (sub v3 v2) (succ v3))
                        ("Nat.lt_succ_of_le" (sub v3 v2) v3 ("Nat.sub_le" v3 v2)) v0)
                    (sub (succ v3) (succ v2))
                    ("Eq.symm" [1] nat (sub (succ v3) (succ v2)) (sub v3 v2)
                        ("Nat.succ_sub_succ_eq_sub" v3 v2))))));
}

fn decrease(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let sub = term!(m, ("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));
    let n0 = m.numeral(nat, "0");
    let n1 = m.numeral(nat, "1");

    decl!(m, def "And.casesOn" [u]
        [prop prop (pi [("And" v1 v0)] (sort u)) ("And" v2 v1)
            (pi [v3 v3] (v3 ("And.intro" v5 v4 v1 v0)))]
            (v2 v1) =>
        (v0 (proj "And" 0 v1) (proj "And" 1 v1)));

    decl!(m, def "_private.Init.Prelude.0.Nat.div_rec_lemma.match_1_1" []
        [nat nat (pi [("And" (lt n0 v0) (le v0 v1))] prop) ("And" (lt n0 v1) (le v1 v2))
            (pi [(lt n0 v2) (le v3 v4)] (v3 ("And.intro" (lt n0 v4) (le v4 v5) v1 v0)))]
            (v2 v1) =>
        ("And.casesOn" [0] (lt n0 v3) (le v3 v4) (fun [("And" (lt n0 v3) (le v3 v4))] (v3 v0)) v1
            (fun [(lt n0 v3) (le v4 v5)] (v2 v1 v0))));

    decl!(m, thm "Nat.div_rec_lemma" []
        [nat nat ("And" (lt n0 v0) (le v0 v1))] (lt (sub v2 v1) v2) =>
        ("_private.Init.Prelude.0.Nat.div_rec_lemma.match_1_1" v2 v1
            (fun [("And" (lt n0 v1) (le v1 v2))] (lt (sub v3 v2) v3)) v0
            (fun [(lt n0 v1) (le v2 v3)]
                ("Nat.sub_lt" v4 v3 ("Nat.lt_of_lt_of_le" n0 v3 v4 v1 v0) v1))));

    decl!(m, thm "Nat.le_of_lt_succ" [] [nat nat] (pi [(lt v1 (succ v0))] (le v2 v1)) =>
        ("Nat.le_of_succ_le_succ" v1 v0));

    decl!(m, thm "Nat.div_rec_fuel_lemma" []
        [nat nat nat (lt n0 v1) (le v2 v3) (lt v4 (add v2 n1))] (lt (sub v5 v4) v3) =>
        ("Nat.lt_of_lt_of_le" (sub v5 v4) v5 v3
            ("Nat.div_rec_lemma" v5 v4 ("And.intro" (lt n0 v4) (le v4 v5) v2 v1))
            ("Nat.le_of_lt_succ" v5 v3 v0)));

    decl!(m, thm "Nat.lt_add_one" [] [nat] (lt v0 (add v0 n1)) => ("Nat.le_refl" (succ v0)));

    decl!(m, thm "Nat.lt_succ_self" [] [nat] (lt v0 (succ v0)) => ("Nat.lt_add_one" v0));
}
