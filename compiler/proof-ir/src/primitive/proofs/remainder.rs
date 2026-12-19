//! Equality decisions, order alternatives and the strict remainder bound.
use super::*;

pub(crate) fn branches(m: &mut Model) {
    let [v0, v1, v2, v3, v4, _, v6, v7] = m.vars();
    let bool_ty = term!(m, "Bool");
    let prop = term!(m, (sort 0));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");
    decl!(m, def "Decidable.isFalse" [] [prop ("Not" v0)] ("Decidable" v1) =>
        ("Decidable.intro" v1 falsity v0));

    decl!(m, def "Decidable.isTrue" [] [prop v0] ("Decidable" v1) =>
        ("Decidable.intro" v1 truth v0));

    decl!(m, def "Decidable.casesOn" [u]
        [prop (pi [("Decidable" v0)] (sort u)) ("Decidable" v1)
            (pi [bool_ty ("Bool.Reflects" v0 v3)] (v3 ("Decidable.intro" v4 v1 v0)))]
            (v2 v1) =>
        ("Decidable.rec" [u] v3 v2 (fun [bool_ty ("Bool.Reflects" v0 v4)] (v2 v1 v0)) v1));

    decl!(m, def "Decidable.falseTrueCases" [u]
        [prop (pi [("Decidable" v0)] (sort u))
            (pi [("Not" v1)] (v1 ("Decidable.isFalse" v2 v0)))
            (pi [v2] (v2 ("Decidable.isTrue" v3 v0))) ("Decidable" v3)]
            (v3 v0) =>
        ("Decidable.casesOn" [u] v4 (fun [("Decidable" v4)] (v4 v0)) v0
            (fun [bool_ty]
                ("Bool.casesOn" [u]
                    (fun [bool_ty]
                        (pi [("Bool.Reflects" v0 v6)] (v6 ("Decidable.intro" v7 v1 v0))))
                    v0 v3 v2))));
}

pub(crate) fn equality(m: &mut Model) {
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
        _,
        v13,
        v14,
    ] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let eq = term!(m, ("Eq" [1] nat));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");

    decl!(m, def "_private.Init.Prelude.0.Nat.eq_of_beq_eq_true.match_1_1" []
        [(pi [nat nat (eq_bool ("Nat.beq" v1 v0) truth)] prop) nat nat
            (eq_bool ("Nat.beq" v1 v0) truth)
            (pi [(eq_bool ("Nat.beq" zero zero) truth)] (v4 zero zero v0))
            (pi [nat (eq_bool ("Nat.beq" zero (succ v0)) truth)] (v6 zero (succ v1) v0))
            (pi [nat (eq_bool ("Nat.beq" (succ v0) zero) truth)] (v7 (succ v1) zero v0))
            (pi [nat nat (eq_bool ("Nat.beq" (succ v1) (succ v0)) truth)]
                (v9 (succ v2) (succ v1) v0))]
            (v7 v6 v5 v4) =>
        ("Nat.casesOn" [0] (fun [nat] (pi [(eq_bool ("Nat.beq" v0 v6) truth)] (v9 v1 v7 v0))) v6
            (fun [(eq_bool ("Nat.beq" zero v5) truth)]
                ("Nat.casesOn" [0]
                    (fun [nat] (pi [(eq_bool ("Nat.beq" zero v0) truth)] (v10 zero v1 v0))) v6
                    (fun [(eq_bool ("Nat.beq" zero zero) truth)] (v5 v0))
                    (fun [nat (eq_bool ("Nat.beq" zero (succ v0)) truth)] (v5 v1 v0)) v0))
            (fun [nat (eq_bool ("Nat.beq" (succ v0) v6) truth)]
                ("Nat.casesOn" [0]
                    (fun [nat]
                        (pi [(eq_bool ("Nat.beq" (succ v2) v0) truth)] (v11 (succ v3) v1 v0)))
                    v7 (fun [(eq_bool ("Nat.beq" (succ v1) zero) truth)] (v4 v2 v0))
                    (fun [nat (eq_bool ("Nat.beq" (succ v2) (succ v0)) truth)] (v4 v3 v1 v0))
                    v0))
            v4));
    let when_true = term!(m, (fun [nat] (pi [nat (eq_bool ("Nat.beq" v1 v0) truth)] (eq v2 v1))));
    decl!(m, def "Nat.eq_of_beq_eq_true._f" []
        [nat ("Nat.below" [0] when_true v0) nat (eq_bool ("Nat.beq" v2 v0) truth)] (eq v3 v1) =>
        ("_private.Init.Prelude.0.Nat.eq_of_beq_eq_true.match_1_1"
            (fun [nat nat (eq_bool ("Nat.beq" v1 v0) truth)]
                (pi [("Nat.below" [0] when_true v2)] (eq v3 v2)))
            v3 v1 v0
            (fun [(eq_bool ("Nat.beq" zero zero) truth) ("Nat.below" [0] when_true zero)]
                ("rfl" [1] nat zero))
            (fun
                [nat (eq_bool ("Nat.beq" zero (succ v0)) truth)
                    ("Nat.below" [0] when_true zero)]
                ("Bool.noConfusion" [0] (eq zero (succ v2)) ("Nat.beq" zero (succ v2)) truth v1))
            (fun
                [nat (eq_bool ("Nat.beq" (succ v0) zero) truth)
                    ("Nat.below" [0] when_true (succ v1))]
                ("Bool.noConfusion" [0] (eq (succ v2) zero) ("Nat.beq" (succ v2) zero) truth v1))
            (fun
                [nat nat (eq_bool ("Nat.beq" (succ v1) (succ v0)) truth)
                    ("Nat.below" [0] when_true (succ v2))]
                (let (eq_bool ("Nat.beq" v3 v2) truth) v1
                    (let (eq v4 v3) ((proj "PProd" 0 v1) v3 v0)
                        ("Eq.rec" [0 1] nat v5
                            (fun [nat (eq v6 v0)] (eq (succ v7) (succ v1)))
                            ("rfl" [1] nat (succ v5)) v4 v0))))
            v2));

    decl!(m, thm "Nat.eq_of_beq_eq_true" []
        [nat nat (eq_bool ("Nat.beq" v1 v0) truth)] (eq v2 v1) =>
        ("Nat.brecOn" [0] when_true v2 "Nat.eq_of_beq_eq_true._f" v1 v0));
    decl!(m, def "_private.Init.Prelude.0.Nat.ne_of_beq_eq_false.match_1_1" []
        [(pi [nat nat (eq_bool ("Nat.beq" v1 v0) falsity) (eq v2 v1)] prop) nat nat
            (eq_bool ("Nat.beq" v1 v0) falsity) (eq v2 v1)
            (pi [(eq_bool ("Nat.beq" zero zero) falsity) (eq zero zero)] (v6 zero zero v1 v0))
            (pi [nat (eq_bool ("Nat.beq" zero (succ v0)) falsity) (eq zero (succ v1))]
                (v8 zero (succ v2) v1 v0))
            (pi [nat (eq_bool ("Nat.beq" (succ v0) zero) falsity) (eq (succ v1) zero)]
                (v9 (succ v2) zero v1 v0))
            (pi
                [nat nat (eq_bool ("Nat.beq" (succ v1) (succ v0)) falsity)
                    (eq (succ v2) (succ v1))]
                (v11 (succ v3) (succ v2) v1 v0))]
            (v8 v7 v6 v5 v4) =>
        ("Nat.casesOn" [0]
            (fun [nat] (pi [(eq_bool ("Nat.beq" v0 v7) falsity) (eq v1 v8)] (v11 v2 v9 v1 v0)))
            v7
            (fun [(eq_bool ("Nat.beq" zero v6) falsity) (eq zero v7)]
                ("Nat.casesOn" [0]
                    (fun [nat]
                        (pi [(eq_bool ("Nat.beq" zero v0) falsity) (eq zero v1)]
                            (v13 zero v2 v1 v0)))
                    v8
                    (fun [(eq_bool ("Nat.beq" zero zero) falsity) (eq zero zero)] (v7 v1 v0))
                    (fun
                        [nat (eq_bool ("Nat.beq" zero (succ v0)) falsity) (eq zero (succ v1))]
                        (v7 v2 v1 v0))
                    v1 v0))
            (fun [nat (eq_bool ("Nat.beq" (succ v0) v7) falsity) (eq (succ v1) v8)]
                ("Nat.casesOn" [0]
                    (fun [nat]
                        (pi [(eq_bool ("Nat.beq" (succ v3) v0) falsity) (eq (succ v4) v1)]
                            (v14 (succ v5) v2 v1 v0)))
                    v9
                    (fun [(eq_bool ("Nat.beq" (succ v2) zero) falsity) (eq (succ v3) zero)]
                        (v6 v4 v1 v0))
                    (fun
                        [nat (eq_bool ("Nat.beq" (succ v3) (succ v0)) falsity)
                            (eq (succ v4) (succ v1))]
                        (v6 v5 v2 v1 v0))
                    v1 v0))
            v5 v4));
    let when_false = term!(m, (fun [nat]
                                (pi [nat (eq_bool ("Nat.beq" v1 v0) falsity) (eq v2 v1)] "False")));
    decl!(m, def "Nat.ne_of_beq_eq_false._f" []
        [nat ("Nat.below" [0] when_false v0) nat (eq_bool ("Nat.beq" v2 v0) falsity)
            (eq v3 v1)]
            "False" =>
        ("_private.Init.Prelude.0.Nat.ne_of_beq_eq_false.match_1_1"
            (fun [nat nat (eq_bool ("Nat.beq" v1 v0) falsity) (eq v2 v1)]
                (pi [("Nat.below" [0] when_false v3)] "False"))
            v4 v2 v1 v0
            (fun
                [(eq_bool ("Nat.beq" zero zero) falsity) (eq zero zero)
                    ("Nat.below" [0] when_false zero)]
                ("Bool.noConfusion" [0] "False" ("Nat.beq" zero zero) falsity v2))
            (fun
                [nat (eq_bool ("Nat.beq" zero (succ v0)) falsity) (eq zero (succ v1))
                    ("Nat.below" [0] when_false zero)]
                ("Nat.noConfusion" [0] "False" zero (succ v3) v1))
            (fun
                [nat (eq_bool ("Nat.beq" (succ v0) zero) falsity) (eq (succ v1) zero)
                    ("Nat.below" [0] when_false (succ v2))]
                ("Nat.noConfusion" [0] "False" (succ v3) zero v1))
            (fun
                [nat nat (eq_bool ("Nat.beq" (succ v1) (succ v0)) falsity)
                    (eq (succ v2) (succ v1)) ("Nat.below" [0] when_false (succ v3))]
                (let (eq_bool ("Nat.beq" v4 v3) falsity) v2
                    ("Nat.noConfusion" [0] "False" (succ v5) (succ v4) v2
                        (fun [(eq v5 v4)]
                            ("absurd" [0] (eq v6 v5) "False" v0 ((proj "PProd" 0 v2) v5 v1))))))
            v3));

    decl!(m, thm "Nat.ne_of_beq_eq_false" []
        [nat nat (eq_bool ("Nat.beq" v1 v0) falsity)] ("Not" (eq v2 v1)) =>
        (fun [(eq v2 v1)] ("Nat.brecOn" [0] when_false v3 "Nat.ne_of_beq_eq_false._f" v2 v1 v0)));
    decl!(m, thm "Nat.decEq._proof_1" []
        [nat nat] ("Bool.Reflects" ("Nat.beq" v1 v0) (eq v1 v0)) =>
        ("Nat.decEq.match_1" (fun [bool_ty] ("Bool.Reflects" v0 (eq v2 v1))) ("Nat.beq" v1 v0)
            (fun [(eq_bool ("Nat.beq" v1 v0) truth)] ("Nat.eq_of_beq_eq_true" v2 v1 v0))
            (fun [(eq_bool ("Nat.beq" v1 v0) falsity)] ("Nat.ne_of_beq_eq_false" v2 v1 v0))));
}

pub(crate) fn alternatives(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));

    decl!(m, def "Or.casesOn" []
        [prop prop (pi [("Or" v1 v0)] prop) ("Or" v2 v1) (pi [v3] (v2 ("Or.inl" v4 v3 v0)))
            (pi [v3] (v3 ("Or.inr" v5 v4 v0)))]
            (v3 v2) =>
        ("Or.rec" v5 v4 v3 (fun [v5] (v2 v0)) (fun [v4] (v1 v0)) v2));

    decl!(m, def "_private.Init.Prelude.0.Or.elim.match_1_1" []
        [prop prop (pi [("Or" v1 v0)] prop) ("Or" v2 v1) (pi [v3] (v2 ("Or.inl" v4 v3 v0)))
            (pi [v3] (v3 ("Or.inr" v5 v4 v0)))]
            (v3 v2) =>
        ("Or.casesOn" v5 v4 (fun [("Or" v5 v4)] (v4 v0)) v2 (fun [v5] (v2 v0)) (fun [v4] (v1 v0))));

    decl!(m, thm "Or.elim" [] [prop prop prop ("Or" v2 v1) (pi [v3] v2) (pi [v3] v3)] v3 =>
        ("_private.Init.Prelude.0.Or.elim.match_1_1" v5 v4 (fun [("Or" v5 v4)] v4) v2
            (fun [v5] (v2 v0)) (fun [v4] (v1 v0))));

    decl!(m, def "id" [u] [(sort u) v0] v1 => v0);

    decl!(m, thm "Or.resolve_right" [] [prop prop ("Or" v1 v0) ("Not" v1)] v3 =>
        ("Or.elim" v3 v2 v3 v1 ("id" [0] v3) (fun [v2] ("absurd" [0] v3 v4 v0 v1))));

    decl!(m, def "GE.ge" [u] [(sort (succ u)) ("LE" [u] v0) v1 v2] prop =>
        ("LE.le" [u] v3 v2 v0 v1));

    decl!(m, thm "Nat.le_succ_of_le" [] [nat nat (le v1 v0)] (le v2 (succ v1)) =>
        ("Nat.le.step" v2 v1 v0));
}

pub(crate) fn comparison(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, _, v9, v10, v11] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let n1 = m.numeral(nat, "1");

    decl!(m, def "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_3" []
        [nat nat (pi [("Or" (lt v1 v0) ("GE.ge" [0] nat "instLENat" v1 v0))] prop)
            ("Or" (lt v2 v1) ("GE.ge" [0] nat "instLENat" v2 v1))
            (pi [(lt v3 v2)]
                (v2 ("Or.inl" (lt v4 v3) ("GE.ge" [0] nat "instLENat" v4 v3) v0)))
            (pi [("GE.ge" [0] nat "instLENat" v4 v3)]
                (v3 ("Or.inr" (lt v5 v4) ("GE.ge" [0] nat "instLENat" v5 v4) v0)))]
            (v3 v2) =>
        ("Or.casesOn" (lt v5 v4) ("GE.ge" [0] nat "instLENat" v5 v4)
            (fun [("Or" (lt v5 v4) ("GE.ge" [0] nat "instLENat" v5 v4))] (v4 v0)) v2
            (fun [(lt v5 v4)] (v2 v0)) (fun [("GE.ge" [0] nat "instLENat" v5 v4)] (v1 v0))));

    decl!(m, def "_private.Init.Prelude.0.Nat.lt_or_ge.match_1_1" []
        [nat nat (pi [("Or" (eq v0 v1) (lt v0 v1))] prop) ("Or" (eq v1 v2) (lt v1 v2))
            (pi [(eq v2 v3)] (v2 ("Or.inl" (eq v3 v4) (lt v3 v4) v0)))
            (pi [(lt v3 v4)] (v3 ("Or.inr" (eq v4 v5) (lt v4 v5) v0)))]
            (v3 v2) =>
        ("Or.casesOn" (eq v4 v5) (lt v4 v5) (fun [("Or" (eq v4 v5) (lt v4 v5))] (v4 v0)) v2
            (fun [(eq v4 v5)] (v2 v0)) (fun [(lt v4 v5)] (v1 v0))));

    decl!(m, def "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_3" []
        [(pi [nat nat (le v1 v0)] prop) nat nat (le v1 v0)
            (pi [(le zero zero)] (v4 zero zero v0))
            (pi [nat (le zero (succ v0))] (v6 zero (succ v1) v0))
            (pi [nat (le (succ v0) zero)] (v7 (succ v1) zero v0))
            (pi [nat nat (le (succ v1) (succ v0))] (v9 (succ v2) (succ v1) v0))]
            (v7 v6 v5 v4) =>
        ("Nat.casesOn" [0] (fun [nat] (pi [(le v0 v6)] (v9 v1 v7 v0))) v6
            (fun [(le zero v5)]
                ("Nat.casesOn" [0] (fun [nat] (pi [(le zero v0)] (v10 zero v1 v0))) v6
                    (fun [(le zero zero)] (v5 v0)) (fun [nat (le zero (succ v0))] (v5 v1 v0))
                    v0))
            (fun [nat (le (succ v0) v6)]
                ("Nat.casesOn" [0] (fun [nat] (pi [(le (succ v2) v0)] (v11 (succ v3) v1 v0)))
                    v7 (fun [(le (succ v1) zero)] (v4 v2 v0))
                    (fun [nat (le (succ v2) (succ v0))] (v4 v3 v1 v0)) v0))
            v4));

    decl!(m, def "_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_1" []
        [nat nat (pi [("Or" (eq v1 v0) (lt v1 v0))] prop) ("Or" (eq v2 v1) (lt v2 v1))
            (pi [(eq v3 v2)] (v2 ("Or.inl" (eq v4 v3) (lt v4 v3) v0)))
            (pi [(lt v4 v3)] (v3 ("Or.inr" (eq v5 v4) (lt v5 v4) v0)))]
            (v3 v2) =>
        ("Or.casesOn" (eq v5 v4) (lt v5 v4) (fun [("Or" (eq v5 v4) (lt v5 v4))] (v4 v0)) v2
            (fun [(eq v5 v4)] (v2 v0)) (fun [(lt v5 v4)] (v1 v0))));
    let split = term!(m, (fun [nat] (pi [nat (le v1 v0)] ("Or" (eq v2 v1) (lt v2 v1)))));
    decl!(m, def "Nat.eq_or_lt_of_le._f" []
        [nat ("Nat.below" [0] split v0) nat (le v2 v0)] ("Or" (eq v3 v1) (lt v3 v1)) =>
        ("_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_3"
            (fun [nat nat (le v1 v0)]
                (pi [("Nat.below" [0] split v2)] ("Or" (eq v3 v2) (lt v3 v2))))
            v3 v1 v0
            (fun [(le zero zero) ("Nat.below" [0] split zero)]
                ("Or.inl" (eq zero zero) (lt zero zero) ("rfl" [1] nat zero)))
            (fun [nat (le zero (succ v0)) ("Nat.below" [0] split zero)]
                ("Or.inr" (eq zero (succ v2)) (lt zero (succ v2))
                    ("Nat.succ_le_succ" zero v2 ("Nat.zero_le" v2))))
            (fun [nat (le (succ v0) zero) ("Nat.below" [0] split (succ v1))]
                ("absurd" [0] (le (succ v2) zero)
                    ("Or" (eq (succ v2) zero) (lt (succ v2) zero)) v1
                    ("Nat.not_succ_le_zero" v2)))
            (fun [nat nat (le (succ v1) (succ v0)) ("Nat.below" [0] split (succ v2))]
                (let (le v3 v2) ("Nat.le_of_succ_le_succ" v3 v2 v1)
                    ("_private.Init.Prelude.0.Nat.eq_or_lt_of_le.match_1_1" v4 v3
                        (fun [("Or" (eq v4 v3) (lt v4 v3))]
                            ("Or" (eq (succ v5) (succ v4)) (lt (succ v5) (succ v4))))
                        ((proj "PProd" 0 v1) v3 v0)
                        (fun [(eq v4 v3)]
                            ("Or.inl" (eq (succ v5) (succ v4)) (lt (succ v5) (succ v4))
                                ("Eq.rec" [0 1] nat v5
                                    (fun [nat (eq v6 v0)] (eq (succ v7) (succ v1)))
                                    ("rfl" [1] nat (succ v5)) v4 v0)))
                        (fun [(lt v4 v3)]
                            ("Or.inr" (eq (succ v5) (succ v4)) (lt (succ v5) (succ v4))
                                ("Nat.succ_le_succ" (add v5 n1) v4 v0))))))
            v2));

    decl!(m, thm "Nat.eq_or_lt_of_le" [] [nat nat (le v1 v0)] ("Or" (eq v2 v1) (lt v2 v1)) =>
        ("Nat.brecOn" [0] split v2 "Nat.eq_or_lt_of_le._f" v1 v0));
    let compare = term!(m, (fun [nat] ("Or" (lt v2 v0) ("GE.ge" [0] nat "instLENat" v2 v0))));
    decl!(m, def "Nat.lt_or_ge._f" []
        [nat nat ("Nat.below" [0] compare v0)]
            ("Or" (lt v2 v1) ("GE.ge" [0] nat "instLENat" v2 v1)) =>
        ("_private.Init.Prelude.0.Nat.lt_or_ge.match_1_5"
            (fun [nat]
                (pi
                    [("Nat.below" [0]
                         (fun [nat] ("Or" (lt v4 v0) ("GE.ge" [0] nat "instLENat" v4 v0))) v0)]
                    ("Or" (lt v4 v1) ("GE.ge" [0] nat "instLENat" v4 v1))))
            v1
            (fun
                ["Unit"
                    ("Nat.below" [0]
                        (fun [nat] ("Or" (lt v4 v0) ("GE.ge" [0] nat "instLENat" v4 v0))) zero)]
                ("Or.inr" (lt v4 zero) ("GE.ge" [0] nat "instLENat" v4 zero) ("Nat.zero_le" v4)))
            (fun
                [nat
                    ("Nat.below" [0]
                        (fun [nat] ("Or" (lt v4 v0) ("GE.ge" [0] nat "instLENat" v4 v0)))
                        (succ v0))]
                ("_private.Init.Prelude.0.Nat.lt_or_ge.match_1_3" v4 v1
                    (fun [("Or" (lt v4 v1) ("GE.ge" [0] nat "instLENat" v4 v1))]
                        ("Or" (lt v5 (succ v2)) ("GE.ge" [0] nat "instLENat" v5 (succ v2))))
                    (proj "PProd" 0 v0)
                    (fun [(lt v4 v1)]
                        ("Or.inl" (lt v5 (succ v2))
                            ("GE.ge" [0] nat "instLENat" v5 (succ v2))
                            ("Nat.le_succ_of_le" (succ v5) v2 v0)))
                    (fun [("GE.ge" [0] nat "instLENat" v4 v1)]
                        ("_private.Init.Prelude.0.Nat.lt_or_ge.match_1_1" v5 v2
                            (fun [("Or" (eq v2 v5) (lt v2 v5))]
                                ("Or" (lt v6 (succ v3))
                                    ("GE.ge" [0] nat "instLENat" v6 (succ v3))))
                            ("Nat.eq_or_lt_of_le" v2 v5 v0)
                            (fun [(eq v2 v5)]
                                ("Or.inl" (lt v6 (succ v3))
                                    ("GE.ge" [0] nat "instLENat" v6 (succ v3))
                                    ("Eq.rec" [0 1] nat v3
                                        (fun [nat (eq v4 v0)] (lt v1 (succ v5)))
                                        ("Nat.le_refl" (succ v3)) v6 v0)))
                            (fun [(lt v2 v5)]
                                ("Or.inr" (lt v6 (succ v3))
                                    ("GE.ge" [0] nat "instLENat" v6 (succ v3)) v0))))))
            v0));

    decl!(m, thm "Nat.lt_or_ge" []
        [nat nat] ("Or" (lt v1 v0) ("GE.ge" [0] nat "instLENat" v1 v0)) =>
        ("Nat.brecOn" [0] compare v0 ("Nat.lt_or_ge._f" v1)));
    decl!(m, thm "Nat.lt_of_not_le" [] [nat nat ("Not" (le v1 v0))] (lt v1 v2) =>
        ("Or.resolve_right" (lt v1 v2) ("GE.ge" [0] nat "instLENat" v1 v2) ("Nat.lt_or_ge" v1 v2)
            v0));
}

pub(crate) fn positive(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let eq = term!(m, ("Eq" [1] nat));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let n0 = m.numeral(nat, "0");
    let n1 = m.numeral(nat, "1");

    decl!(m, thm "Nat.zero_lt_succ" [] [nat] (lt n0 (succ v0)) =>
        ("Nat.succ_le_succ" n0 v0 ("Nat.zero_le" v0)));

    decl!(m, thm "Nat.not_lt_zero" [] [nat] ("Not" (lt v0 n0)) => ("Nat.not_succ_le_zero" v0));

    decl!(m, def "_private.Init.Data.Nat.Basic.0.Nat.zero_lt_of_ne_zero.match_1_1" []
        [(pi [nat ("Ne" [1] nat v0 n0)] prop) nat ("Ne" [1] nat v0 n0)
            (pi [("Ne" [1] nat n0 n0)] (v3 n0 v0))
            (pi [nat ("Ne" [1] nat (add v0 n1) n0)] (v5 (succ v1) v0))]
            (v4 v3 v2) =>
        ("Nat.casesOn" [0] (fun [nat] (pi [("Ne" [1] nat v0 n0)] (v6 v1 v0))) v3
            (fun [("Ne" [1] nat zero n0)] (v2 v0))
            (fun [nat ("Ne" [1] nat (succ v0) n0)] (v2 v1 v0)) v2));

    decl!(m, thm "Nat.zero_lt_of_ne_zero" [] [nat ("Ne" [1] nat v0 n0)] (lt n0 v1) =>
        ("_private.Init.Data.Nat.Basic.0.Nat.zero_lt_of_ne_zero.match_1_1"
            (fun [nat ("Ne" [1] nat v0 n0)] (lt n0 v1)) v1 v0
            (fun [("Ne" [1] nat n0 n0)]
                ("absurd" [0] (eq n0 n0) (lt n0 n0) ("Eq.refl" [1] nat n0) v0))
            (fun [nat ("Ne" [1] nat (add v0 n1) n0)] ("Nat.zero_lt_succ" v1))));
}

// The decrease proof depends on the full modCore.go recursion.
pub(crate) fn mod_bound(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));
    let sub = term!(m, ("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));
    let modulo = term!(m, ("HMod.hMod" [0 0 0] nat nat nat ("instHMod" [0] nat "Nat.instMod")));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");
    let n0 = m.numeral(nat, "0");

    decl!(m, def "_private.Init.Prelude.0.Nat.mod_lt.match_1_3" []
        [(pi [nat nat (lt n0 v0)] prop) nat nat (lt n0 v0)
            (pi [nat (lt n0 (succ v0))] (v5 n0 (succ v1) v0))
            (pi [nat nat (lt n0 v0)] (v7 (succ v2) v1 v0))]
            (v5 v4 v3 v2) =>
        ("Nat.casesOn" [0] (fun [nat] (v6 v0 v4 v3)) v4
            ("Nat.casesOn" [0] (fun [nat] (pi [(lt n0 v0)] (v7 zero v1 v0))) v3
                (fun [(lt n0 zero)]
                    ("False.elim" [0] (v6 zero zero v0)
                        ("Nat.le.casesOn" (succ n0)
                            (fun [nat ("Nat.le" (succ n0) v0)]
                                (pi
                                    [(eq zero v1)
                                        ("HEq" [0] (lt n0 zero) v3
                                            ("Nat.le" (succ n0) v2) v1)]
                                    "False"))
                            zero v0
                            (fun [(eq zero (succ n0))]
                                ("False.elim" [0]
                                    (pi
                                        [("HEq" [0] (lt n0 zero) v1
                                             ("Nat.le" (succ n0) (succ n0))
                                             ("Nat.le.refl" (succ n0)))]
                                        "False")
                                    ("noConfusion_of_Nat" [1] nat "Nat.ctorIdx" zero
                                        (succ n0) v0)))
                            (fun [nat ("Nat.le" (succ n0) v0) (eq zero (succ v1))]
                                ("False.elim" [0]
                                    (pi
                                        [("HEq" [0] (lt n0 zero) v3
                                             ("Nat.le" (succ n0) (succ v2))
                                             ("Nat.le.step" (succ n0) v2 v1))]
                                        "False")
                                    ("noConfusion_of_Nat" [1] nat "Nat.ctorIdx" zero
                                        (succ v2) v0)))
                            ("Eq.refl" [1] nat zero) ("HEq.refl" [0] (lt n0 zero) v0))))
                (fun [nat (lt n0 (succ v0))] (v3 v1 v0)) v2)
            (fun [nat] (v1 v0 v4 v3))));

    decl!(m, def "_private.Init.Prelude.0.Nat.mod_lt.match_1_1" []
        [nat nat (pi [("Decidable" (le v0 (succ v1)))] prop) ("Decidable" (le v1 (succ v2)))
            (pi [(le v2 (succ v3))] (v2 ("Decidable.intro" (le v3 (succ v4)) truth v0)))
            (pi [("Not" (le v3 (succ v4)))]
                (v3 ("Decidable.intro" (le v4 (succ v5)) falsity v0)))]
            (v3 v2) =>
        ("Decidable.casesOn" [0] (le v4 (succ v5))
            (fun [("Decidable" (le v4 (succ v5)))] (v4 v0)) v2
            (fun [bool_ty ("Bool.Reflects" v0 (le v5 (succ v6)))]
                ("Bool.casesOn" [0]
                    (fun [bool_ty]
                        (pi [("Bool.Reflects" v0 (le v7 (succ v8)))]
                            (v7 ("Decidable.intro" (le v8 (succ v9)) v1 v0))))
                    v1 (fun [("Bool.Reflects" falsity (le v6 (succ v7)))] (v3 v0))
                    (fun [("Bool.Reflects" truth (le v6 (succ v7)))] (v4 v0)) v0))));

    decl!(m, def "_private.Init.Prelude.0.Nat.modCore_lt.match_1_1" []
        [nat (pi [("Decidable" (lt n0 v0))] prop) ("Decidable" (lt n0 v1))
            (pi [(lt n0 v2)] (v2 ("Decidable.intro" (lt n0 v3) truth v0)))
            (pi [("Not" (lt n0 v3))] (v3 ("Decidable.intro" (lt n0 v4) falsity v0)))]
            (v3 v2) =>
        ("Decidable.casesOn" [0] (lt n0 v4) (fun [("Decidable" (lt n0 v4))] (v4 v0)) v2
            (fun [bool_ty ("Bool.Reflects" v0 (lt n0 v5))]
                ("Bool.casesOn" [0]
                    (fun [bool_ty]
                        (pi [("Bool.Reflects" v0 (lt n0 v7))]
                            (v7 ("Decidable.intro" (lt n0 v8) v1 v0))))
                    v1 (fun [("Bool.Reflects" falsity (lt n0 v6))] (v3 v0))
                    (fun [("Bool.Reflects" truth (lt n0 v6))] (v4 v0)) v0))));

    decl!(m, def "_private.Init.Prelude.0.Nat.modCoreGo_lt.match_1_1" []
        [nat nat (pi [("Decidable" (le v1 v0))] prop) ("Decidable" (le v2 v1))
            (pi [(le v3 v2)] (v2 ("Decidable.intro" (le v4 v3) truth v0)))
            (pi [("Not" (le v4 v3))] (v3 ("Decidable.intro" (le v5 v4) falsity v0)))]
            (v3 v2) =>
        ("Decidable.casesOn" [0] (le v5 v4) (fun [("Decidable" (le v5 v4))] (v4 v0)) v2
            (fun [bool_ty ("Bool.Reflects" v0 (le v6 v5))]
                ("Bool.casesOn" [0]
                    (fun [bool_ty]
                        (pi [("Bool.Reflects" v0 (le v8 v7))]
                            (v7 ("Decidable.intro" (le v9 v8) v1 v0))))
                    v1 (fun [("Bool.Reflects" falsity (le v7 v6))] (v3 v0))
                    (fun [("Bool.Reflects" truth (le v7 v6))] (v4 v0)) v0))));

    decl!(m, thm "Nat.modCoreGo_lt" []
        [nat nat (lt n0 v0)] (pi [nat (lt v0 v3)] (lt ("Nat.modCore.go" v3 v2 v4 v1 v0) v3)) =>
        ("Nat.rec" [0]
            (fun [nat] (pi [nat (lt v0 v1)] (lt ("Nat.modCore.go" v4 v3 v2 v1 v0) v4)))
            (fun [nat (lt v0 zero)]
                ("absurd" [0] (lt v1 zero) (lt ("Nat.modCore.go" v3 v2 zero v1 v0) v3) v0
                    ("Nat.not_lt_zero" v1)))
            (fun
                [nat (pi [nat (lt v0 v1)] (lt ("Nat.modCore.go" v4 v3 v2 v1 v0) v4)) nat
                    (lt v0 (succ v2))]
                (let
                    (lt
                        ("dite" [1] nat (le v5 v1) ("Nat.decLe" v5 v1)
                            (fun [(le v5 v1)]
                                ("Nat.modCore.go" v6 v5 v4 (sub v2 v6)
                                    ("Nat.div_rec_fuel_lemma" v2 v6 v4 v5 v0 v1)))
                            (fun [("Not" (le v5 v1))] v2))
                        v5)
                    ("_private.Init.Prelude.0.Nat.modCoreGo_lt.match_1_1" v5 v1
                        (fun [("Decidable" (le v5 v1))]
                            (lt
                                ("dite" [1] nat (le v6 v2) v0
                                    (fun [(le v6 v2)]
                                        ("Nat.modCore.go" v7 v6 v5 (sub v3 v7)
                                            ("Nat.div_rec_fuel_lemma" v3 v7 v5 v6 v0 v2)))
                                    (fun [("Not" (le v6 v2))] v3))
                                v6))
                        ("Nat.decLe" v5 v1)
                        (fun [(le v5 v1)]
                            (v3 (sub v2 v6)
                                ("Nat.div_rec_fuel_lemma" v2 v6 v4 v5
                                    ("Decidable.reflects_decide" (le v6 v2)
                                        ("Decidable.isTrue" (le v6 v2) v0))
                                    v1)))
                        (fun [("Not" (le v5 v1))]
                            ("Nat.lt_of_not_le" v6
                                ("dite" [1] nat (le v6 v2)
                                    ("Decidable.isFalse" (le v6 v2) v0)
                                    (fun [(le v6 v2)]
                                        ("Nat.modCore.go" v7 v6 v5 (sub v3 v7)
                                            ("Nat.div_rec_fuel_lemma" v3 v7 v5 v6 v0 v2)))
                                    (fun [("Not" (le v6 v2))] v3))
                                v0)))
                    v0))
            v2));

    decl!(m, thm "Nat.modCore_lt" [] [nat nat (lt n0 v0)] (lt ("Nat.modCore" v2 v1) v1) =>
        (let
            (lt
                ("dite" [1] nat (lt n0 v1) ("Nat.decLt" n0 v1)
                    (fun [(lt n0 v1)]
                        ("Nat.modCore.go" v2 v0 (succ v3) v3 ("Nat.lt_succ_self" v3)))
                    (fun [("Not" (lt n0 v1))] v3))
                v1)
            ("_private.Init.Prelude.0.Nat.modCore_lt.match_1_1" v1
                (fun [("Decidable" (lt n0 v1))]
                    (lt
                        ("dite" [1] nat (lt n0 v2) v0
                            (fun [(lt n0 v2)]
                                ("Nat.modCore.go" v3 v0 (succ v4) v4
                                    ("Nat.lt_succ_self" v4)))
                            (fun [("Not" (lt n0 v2))] v4))
                        v2))
                ("Nat.decLt" n0 v1)
                (fun [(lt n0 v1)]
                    ("Nat.modCoreGo_lt" (succ v3) v2 v1 v3 ("Nat.lt_succ_self" v3)))
                (fun [("Not" (lt n0 v1))]
                    ("absurd" [0] (lt n0 v2)
                        (lt
                            ("dite" [1] nat (lt n0 v2) ("Decidable.isFalse" (lt n0 v2) v0)
                                (fun [(lt n0 v2)]
                                    ("Nat.modCore.go" v3 v0 (succ v4) v4
                                        ("Nat.lt_succ_self" v4)))
                                (fun [("Not" (lt n0 v2))] v4))
                            v2)
                        v1 v0)))
            v0));

    decl!(m, thm "Nat.mod_lt" [] [nat nat (lt n0 v0)] (lt (modulo v2 v1) v1) =>
        ("_private.Init.Prelude.0.Nat.mod_lt.match_1_3"
            (fun [nat nat (lt n0 v0)] (lt (modulo v2 v1) v1)) v2 v1 v0
            (fun [nat (lt n0 (succ v0))] ("Nat.zero_lt_succ" v1))
            (fun [nat nat (lt n0 v0)]
                (let
                    (lt
                        ("ite" [1] nat (le v1 (succ v2)) ("Nat.decLe" v1 (succ v2))
                            ("Nat.modCore" (succ v2) v1) (succ v2))
                        v1)
                    ("_private.Init.Prelude.0.Nat.mod_lt.match_1_1" v2 v1
                        (fun [("Decidable" (le v1 (succ v2)))]
                            (lt
                                ("ite" [1] nat (le v2 (succ v3)) v0
                                    ("Nat.modCore" (succ v3) v2) (succ v3))
                                v2))
                        ("Nat.decLe" v1 (succ v2))
                        (fun [(le v1 (succ v2))] ("Nat.modCore_lt" (succ v3) v2 v1))
                        (fun [("Not" (le v1 (succ v2)))]
                            ("Nat.lt_of_not_le" v2
                                ("ite" [1] nat (le v2 (succ v3))
                                    ("Decidable.isFalse" (le v2 (succ v3)) v0)
                                    ("Nat.modCore" (succ v3) v2) (succ v3))
                                v0)))
                    v0))));
}
