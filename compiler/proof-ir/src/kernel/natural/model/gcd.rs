//! Euclid's recursion and the strict bound on the remainder.
use super::*;

pub(super) fn build(m: &mut Model) {
    euclid(m);
    well_founded(m);
    decisions(m);
    use primitive::proofs::remainder;
    remainder::branches(m);
    remainder::equality(m);
    nat_equality(m);
    remainder::alternatives(m);
    remainder::comparison(m);
    let [v0, v1, v2] = m.vars();
    let prop = term!(m, (sort 0));
    decl!(m, def "Ne" [u] [(sort u) v0 v1] prop => ("Not" ("Eq" [u] v2 v1 v0)));
    remainder::positive(m);
    remainder::mod_bound(m);
}

// Lean packages the two arguments in a dependent pair. The measure
// selects the first component. In the nonzero branch, (m, n) becomes
// (n % m, m) and the private proof supplies n % m < m.
fn euclid(m: &mut Model) {
    let [v0, v1, v2, v3] = m.vars();
    let nat = term!(m, "Nat");
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let eq = term!(m, ("Eq" [1] nat));
    let modulo = term!(m, ("HMod.hMod" [0 0 0] nat nat nat ("instHMod" [0] nat "Nat.instMod")));
    let n0 = m.numeral(nat, "0");

    let component = term!(m, (fun [nat] nat));
    let pair = term!(m, ("PSigma" [1 1] nat component));
    let pack = term!(m, ("PSigma.mk" [1 1] nat component));
    let cases = term!(m, ("PSigma.casesOn" [1 1 1] nat component));
    let target = term!(m, (fun [pair] nat));
    let measure = term!(m, (fun [pair] (cases target v0 (fun [nat nat] v1))));
    let smaller = term!(m, ("InvImage" [1 1] pair nat (fun [nat nat] (lt v1 v0)) measure));
    let recurse = term!(m, (pi [pair (smaller v0 v1)] nat));
    let on_pair = term!(m, (pi [pair (smaller v0 (pack v2 v1))] nat));

    decl!(m, thm "_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1" []
        [nat nat ("Not" (eq v1 n0))] (lt (modulo v1 v2) v2) =>
        ("Nat.mod_lt" v1 v2 ("Nat.zero_lt_of_ne_zero" v2 v0)));

    decl!(m, def "Nat.gcd._unary" [] [] (pi [pair] nat) =>
        ("WellFounded.Nat.fix" [1 1] pair target measure
            (fun [pair recurse]
                (cases (fun [pair] (pi [recurse] nat)) v1
                    (fun [nat nat on_pair]
                        ("dite" [1] nat (eq v2 n0) ("instDecidableEqNat" v2 n0)
                            (fun [(eq v2 n0)] v2)
                            (fun [("Not" (eq v2 n0))]
                                (v1 (pack (modulo v2 v3) v3)
                                    ("_private.Init.Data.Nat.Gcd.0.Nat.gcd._unary._proof_1"
                                        v3 v2 v0)))))
                    v0))));
    decl!(m, def "Nat.gcd" [] [nat nat] nat => ("Nat.gcd._unary" (pack v1 v0)));
}

// The fixed point uses the initial measure plus one as fuel.
fn well_founded(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let truth = term!(m, "Bool.true");
    let n1 = m.numeral(nat, "1");

    decl!(m, def "InvImage" [u v]
        [(sort u) (sort v) (pi [v0 v1] prop) (pi [v2] v2) v3 v4] prop =>
        (v3 (v2 v1) (v2 v0)));

    decl!(m, thm "WellFounded.Nat.fix.go._proof_1" [u_1]
        [(sort u_1) (pi [v0] nat) v1 (lt (v1 v0) zero)] "False" =>
        ("Nat.not_succ_le_zero" (v2 v1) v0));

    decl!(m, thm "Nat.le_of_lt_add_one" [] [nat nat] (pi [(lt v1 (add v0 n1))] (le v2 v1)) =>
        ("Nat.le_of_succ_le_succ" v1 v0));

    decl!(m, thm "WellFounded.Nat.fix._proof_1" [u_1]
        [(sort u_1) (pi [v0] nat) nat v2 (lt (v2 v0) (succ v1)) v4
            ("InvImage" [u_1 1] v5 nat (fun [nat nat] (lt v1 v0)) v4 v0 v2)]
            (lt (v5 v1) v4) =>
        ("Nat.lt_of_lt_of_le" (v5 v1) (v5 v3) v4 v0 ("Nat.le_of_lt_add_one" (v5 v3) v4 v2)));

    decl!(m, def "WellFounded.Nat.fix.go" [u v]
        [(sort u) (pi [v0] (sort v)) (pi [v1] nat)
            (pi
                [v2
                    (pi [v3 ("InvImage" [u 1] v4 nat (fun [nat nat] (lt v1 v0)) v2 v0 v1)]
                        (v4 v1))]
                (v3 v1))
            nat]
            (pi [v4 (lt (v3 v0) v1)] (v5 v1)) =>
        ("Nat.rec" [(IMax u v)] (fun [nat] (pi [v5 (lt (v4 v0) v1)] (v6 v1)))
            (fun [v4 (lt (v3 v0) zero)]
                ("False.elim" [v] (v5 v1) ("WellFounded.Nat.fix.go._proof_1" [u] v6 v4 v1 v0)))
            (fun [nat (pi [v5 (lt (v4 v0) v1)] (v6 v1)) v6 (lt (v5 v0) (succ v2))]
                (v5 v1
                    (fun [v8 ("InvImage" [u 1] v9 nat (fun [nat nat] (lt v1 v0)) v7 v0 v2)]
                        (v4 v1 ("WellFounded.Nat.fix._proof_1" [u] v10 v8 v5 v3 v2 v1 v0)))))
            v0));

    decl!(m, def "WellFounded.Nat.eager" [] [nat] nat =>
        ("ite" [1] nat (eq_bool ("Nat.beq" v0 v0) truth)
            ("instDecidableEqBool" ("Nat.beq" v0 v0) truth) v0 v0));

    decl!(m, thm "ite_self" [u]
        [(sort u) prop ("Decidable" v0) v2] ("Eq" [u] v3 ("ite" [u] v3 v2 v1 v0 v0) v0) =>
        ("Decidable.falseTrueCases" [0] v2
            (fun [("Decidable" v2)]
                (pi [("Eq" [1] ("Decidable" v3) v2 v0)]
                    ("Eq" [u] v5 ("ite" [u] v5 v4 v3 v2 v2) v2)))
            (fun [("Not" v2) ("Eq" [1] ("Decidable" v3) v2 ("Decidable.isFalse" v3 v0))]
                ("Eq.ndrec" [0 1] ("Decidable" v4) ("Decidable.isFalse" v4 v1)
                    (fun [("Decidable" v4)] ("Eq" [u] v6 ("ite" [u] v6 v5 v0 v3 v3) v3))
                    ("Eq.refl" [u] v5 ("ite" [u] v5 v4 ("Decidable.isFalse" v4 v1) v2 v2)) v3
                    ("Eq.symm" [1] ("Decidable" v4) v3 ("Decidable.isFalse" v4 v1) v0)))
            (fun [v2 ("Eq" [1] ("Decidable" v3) v2 ("Decidable.isTrue" v3 v0))]
                ("Eq.ndrec" [0 1] ("Decidable" v4) ("Decidable.isTrue" v4 v1)
                    (fun [("Decidable" v4)] ("Eq" [u] v6 ("ite" [u] v6 v5 v0 v3 v3) v3))
                    ("Eq.refl" [u] v5 ("ite" [u] v5 v4 ("Decidable.isTrue" v4 v1) v2 v2)) v3
                    ("Eq.symm" [1] ("Decidable" v4) v3 ("Decidable.isTrue" v4 v1) v0)))
            v1 ("Eq.refl" [1] ("Decidable" v2) v1)));

    decl!(m, thm "WellFounded.Nat.eager_eq" [] [nat] (eq ("WellFounded.Nat.eager" v0) v0) =>
        ("ite_self" [1] nat (eq_bool ("Nat.beq" v0 v0) truth)
            ("instDecidableEqBool" ("Nat.beq" v0 v0) truth) v0));

    decl!(m, thm "WellFounded.Nat.fix._proof_2" [u_1]
        [(sort u_1) (pi [v0] nat) v1] (lt (v1 v0) ("WellFounded.Nat.eager" (add (v1 v0) n1))) =>
        ("Eq.rec" [0 1] nat (add (v1 v0) n1) (fun [nat (eq (add (v2 v1) n1) v0)] (lt (v3 v2) v1))
            ("Nat.lt_add_one" (v1 v0)) ("WellFounded.Nat.eager" (add (v1 v0) n1))
            ("Eq.symm" [1] nat ("WellFounded.Nat.eager" (add (v1 v0) n1)) (add (v1 v0) n1)
                ("WellFounded.Nat.eager_eq" (add (v1 v0) n1)))));

    decl!(m, def "WellFounded.Nat.fix" [u v]
        [(sort u) (pi [v0] (sort v)) (pi [v1] nat)
            (pi
                [v2
                    (pi [v3 ("InvImage" [u 1] v4 nat (fun [nat nat] (lt v1 v0)) v2 v0 v1)]
                        (v4 v1))]
                (v3 v1))
            v3]
            (v3 v0) =>
        ("WellFounded.Nat.fix.go" [u v] v4 v3 v2 v1 ("WellFounded.Nat.eager" (add (v2 v0) n1)) v0
            ("WellFounded.Nat.fix._proof_2" [u] v4 v2 v0)));

    decl!(m, def "PSigma.casesOn" [u_1 u v]
        [(sort u) (pi [v0] (sort v)) (pi [("PSigma" [u v] v1 v0)] (sort u_1))
            ("PSigma" [u v] v2 v1) (pi [v3 (v3 v0)] (v3 ("PSigma.mk" [u v] v5 v4 v1 v0)))]
            (v2 v1) =>
        ("PSigma.rec" [u_1 u v] v4 v3 v2 (fun [v4 (v4 v0)] (v2 v1 v0)) v1));
}

fn decisions(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7] = m.vars();
    let bool_ty = term!(m, "Bool");
    let prop = term!(m, (sort 0));
    let eq_bool = term!(m, ("Eq" [1] bool_ty));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");

    decl!(m, def "DecidableEq" [u] [(sort u)] (sort (Max 1 u)) =>
        (pi [v0 v1] ("Decidable" ("Eq" [u] v2 v1 v0))));

    decl!(m, def "Bool.Internal.and.match_1" [u_1]
        [(pi [bool_ty] (sort u_1)) bool_ty (pi ["Unit"] (v2 falsity)) (pi ["Unit"] (v3 truth))]
            (v3 v2) =>
        ("Bool.casesOn" [u_1] (fun [bool_ty] (v4 v0)) v2 (v1 "Unit.unit") (v0 "Unit.unit")));

    decl!(m, def "Bool.not" [] [bool_ty] bool_ty =>
        ("Bool.rec" [1] (fun [bool_ty] bool_ty) truth falsity v0));

    decl!(m, def "Bool.beq" [] [bool_ty bool_ty] bool_ty =>
        ("Bool.Internal.and.match_1" [1] (fun [bool_ty] bool_ty) v0
            (fun ["Unit"] ("Bool.not" v2)) (fun ["Unit"] v2)));

    decl!(m, def "Bool.decEq.match_1" []
        [(pi [bool_ty bool_ty] prop) bool_ty bool_ty (pi ["Unit"] (v3 falsity falsity))
            (pi ["Unit"] (v4 falsity truth)) (pi ["Unit"] (v5 truth falsity))
            (pi ["Unit"] (v6 truth truth))]
            (v6 v5 v4) =>
        ("Bool.casesOn" [0] (fun [bool_ty] (v7 v0 v5)) v5
            ("Bool.casesOn" [0] (fun [bool_ty] (v7 falsity v0)) v4 (v3 "Unit.unit")
                (v2 "Unit.unit"))
            ("Bool.casesOn" [0] (fun [bool_ty] (v7 truth v0)) v4 (v1 "Unit.unit")
                (v0 "Unit.unit"))));

    decl!(m, thm "Bool.decEq._proof_1" []
        [bool_ty bool_ty] ("Bool.Reflects" ("Bool.beq" v1 v0) (eq_bool v1 v0)) =>
        ("Bool.decEq.match_1"
            (fun [bool_ty bool_ty] ("Bool.Reflects" ("Bool.beq" v1 v0) (eq_bool v1 v0))) v1 v0
            (fun ["Unit"] ("rfl" [1] bool_ty falsity))
            (fun ["Unit"] ("Bool.noConfusion" [0] "False" falsity truth))
            (fun ["Unit"] ("Bool.noConfusion" [0] "False" truth falsity))
            (fun ["Unit"] ("rfl" [1] bool_ty truth))));

    decl!(m, def "Bool.decEq" [] [bool_ty bool_ty] ("Decidable" (eq_bool v1 v0)) =>
        ("Decidable.intro" (eq_bool v1 v0) ("Bool.beq" v1 v0) ("Bool.decEq._proof_1" v1 v0)));

    decl!(m, def "instDecidableEqBool" [] [] ("DecidableEq" [1] bool_ty) => "Bool.decEq");
}

fn nat_equality(m: &mut Model) {
    let [v0, v1] = m.vars();
    let nat = term!(m, "Nat");
    let eq = term!(m, ("Eq" [1] nat));
    decl!(m, def "Nat.decEq" [] [nat nat] ("Decidable" (eq v1 v0)) =>
        ("Decidable.intro" (eq v1 v0) ("Nat.beq" v1 v0) ("Nat.decEq._proof_1" v1 v0)));

    decl!(m, def "instDecidableEqNat" [] [] ("DecidableEq" [1] nat) => "Nat.decEq");
}
