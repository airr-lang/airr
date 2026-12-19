//! Induct on the shared fuel of div.go and modCore.go. The recursive
//! calls have proof arguments, which are not terms in AirR's Nat syntax.
//! All arithmetic in the induction step is proved in source/division.airr.
use super::*;
use crate::primitive::{decl, level, term};

pub(super) fn build(m: &mut Terms) -> Result<()> {
    let [v0, v1, v2, v3, v4, v5, v6, v7] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let lt = term!(m, "Nat.lt");
    let le = term!(m, "Nat.le");
    let sub = term!(m, "Nat.sub");
    let eq = term!(m,("Eq" [1] nat));
    let split = term!(m,(fun [nat nat nat nat]
        (eq ("Nat.add" ("Nat.mul" v2 v1) v0) v3)));
    let quotient = term!(m, "Nat.div.go");
    let remainder = term!(m, "Nat.modCore.go");
    // Context for invariant: y, positive, fuel, x, bound.
    let invariant = term!(m,(split v1 v4 (quotient v4 v3 v2 v1 v0) (remainder v4 v3 v2 v1 v0)));
    let all = term!(m,(pi [nat (lt v0 v1)] invariant));

    // Context of the case split: y, positive, fuel, ih, x, bound, decision.
    let bound = term!(m,("Nat.div_rec_fuel_lemma" v3 v7 v5 v6 v0 v2));
    let count = term!(m,(fun [(le v6 v2)] (succ (quotient v7 v6 v5 (sub v3 v7) bound))));
    let rest = term!(m,(fun [(le v6 v2)] (remainder v7 v6 v5 (sub v3 v7) bound)));
    let none = term!(m,(fun [("Not" (le v6 v2))] zero));
    let keep = term!(m,(fun [("Not" (le v6 v2))] v3));
    let cases = term!(m,(fun [("Decidable" (le v5 v1))]
        (split v2 v6 ("dite" [1] nat (le v6 v2) v0 count none)
                     ("dite" [1] nat (le v6 v2) v0 rest keep))));
    // In the successful branch the very same bound justifies both calls.
    let next = term!(m,("Nat.div_rec_fuel_lemma" v2 v6 v4 v5 v0 v1));
    let step = term!(m,("AirR.Init.Nat.split_step" v2 v6
        (quotient v6 v5 v4 (sub v2 v6) next)
        (remainder v6 v5 v4 (sub v2 v6) next) v0 (v3 (sub v2 v6) next)));
    decl!(m,thm "AirR.Init.Nat.split_go" [] [nat (lt zero v0)] (pi [nat] all) =>
        ("Nat.rec" [0] (fun [nat] all)
            (fun [nat (lt v0 zero)]
                ("False.elim" [0] (split v1 v3 (quotient v3 v2 zero v1 v0)
                    (remainder v3 v2 zero v1 v0)) ("Nat.not_lt_zero" v1 v0)))
            (fun [nat all nat (lt v0 (succ v2))]
                ("Decidable.falseTrueCases" [0] (le v5 v1) cases
                    (fun [("Not" (le v5 v1))] ("Nat.zero_add" v2))
                    (fun [(le v5 v1)] step) ("Nat.decLe" v5 v1)))));
    let x = term!(m,(succ v1));
    let y = term!(m,(succ v0));
    let positive = term!(m,("Nat.zero_lt_succ" v0));
    let fits = term!(m,("Nat.lt_succ_self" x));
    decl!(m,thm "AirR.Init.Nat.split_succ" [] [nat nat]
        (eq ("Nat.add" ("Nat.mul" y ("Nat.div" x y)) ("Nat.modCore" x y)) x) =>
        ("AirR.Init.Nat.split_go" y positive (succ x) x fits));
    m.signature("AirR.Init.Nat.split_succ", 0, &["x", "y"])?;

    // The short path in % repeats the first test of modCore.go.
    // Once that test has failed, both paths return the dividend.
    let core = term!(m,("dite" [1] nat v3 v0 v2 (fun [("Not" v3)] v2)));
    let same = term!(m,(eq ("ite" [1] nat v3 v0 core v1) core));
    decl!(m,thm "AirR.Init.Nat.repeat_test" [] [(sort 0) (pi [v0] nat) nat]
        (pi [("Decidable" v2)] same) =>
        ("Decidable.falseTrueCases" [0] v2 (fun [("Decidable" v2)] same)
            (fun [("Not" v2)] ("Eq.refl" [1] nat v1))
            (fun [v2] ("Eq.refl" [1] nat (v2 v0)))));
    let a = term!(m,(succ v2));
    let b = term!(m,(succ v1));
    let again =
        term!(m,("Nat.div_rec_fuel_lemma" a b a ("Nat.zero_lt_succ" v1) v0 ("Nat.lt_succ_self" a)));
    decl!(m,thm "AirR.Init.Nat.mod_succ" [] [nat nat]
        (eq ("Nat.mod" x y) ("Nat.modCore" x y)) =>
        ("AirR.Init.Nat.repeat_test" (le y x)
            (fun [(le y x)] (remainder b ("Nat.zero_lt_succ" v1) a (sub a b) again))
            x ("Nat.decLe" y x)));
    m.signature("AirR.Init.Nat.mod_succ", 0, &["x", "y"])?;
    Ok(())
}
