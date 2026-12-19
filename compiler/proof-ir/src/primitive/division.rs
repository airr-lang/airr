//! Division, remainder and the match on nonzero fuel.
use super::*;

pub(crate) fn build(m: &mut Terms) {
    division(m);
    matching(m);
}

// The guard checks 0 < y, then starts with fuel x + 1. Each successful
// subtraction uses the same witness that the new dividend fits the next
// fuel. Division counts iterations. Remainder returns the last dividend.
fn division(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, v5, _, _, v8, v9] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let le = term!(m, ("LE.le" [0] nat "instLENat"));
    let eq = term!(m, ("Eq" [1] nat));
    let add = term!(m, ("HAdd.hAdd" [0 0 0] nat nat nat ("instHAdd" [0] nat "instAddNat")));
    let sub = term!(m, ("HSub.hSub" [0 0 0] nat nat nat ("instHSub" [0] nat "instSubNat")));
    let n0 = m.numeral(nat, "0");
    let n1 = m.numeral(nat, "1");

    let motive = term!(m, (fun [nat] (pi [nat (lt v0 v1)] nat)));
    let below = term!(m, ("Nat.below" [1] motive));
    let recurse = term!(m, ((proj "PProd" 0 v1) (sub v5 v9)
        ("Nat.div_rec_fuel_lemma" v5 v9 v3 v8 v0 v2)));
    let count = term!(m, (add recurse n1));
    for (name, go, step, next, stop, by_zero) in [
        ("Nat.div", "Nat.div.go", "Nat.div.go._f", count, n0, n0),
        (
            "Nat.modCore",
            "Nat.modCore.go",
            "Nat.modCore.go._f",
            recurse,
            v5,
            v2,
        ),
    ] {
        decl!(m, def step [] [nat (lt n0 v0) nat (below v0) nat (lt v0 v2)] nat =>
            ("Nat.div.go.match_1" [1] v1
                (fun [nat (lt v2 v0)] (pi [(below v1)] nat)) v3 v0
                (fun [nat (lt v2 (succ v0)) (below (succ v1))]
                    ("dite" [1] nat (le v8 v4) ("Nat.decLe" v8 v4)
                        (fun [(le v8 v4)] next) (fun [("Not" (le v8 v4))] stop)))
                v2));
        decl!(m, def go [] [nat (lt n0 v0) nat nat (lt v0 v1)] nat =>
            ("Nat.brecOn" [1] motive v2 (step [] v4 v3) v1 v0));
        decl!(m, def name [] [nat nat] nat =>
            ("dite" [1] nat (lt n0 v0) ("Nat.decLt" n0 v0)
                (fun [(lt n0 v0)] (go [] v1 v0 (succ v2) v2 ("Nat.lt_succ_self" v2)))
                (fun [("Not" (lt n0 v0))] by_zero)));
    }

    // Nat.mod handles zero and smaller dividends before entering modCore.
    decl!(m, def "Nat.mod" [] [nat nat] nat =>
        ("Nat.mod.match_1" [1] (fun [nat nat] nat) v1 v0 (fun [nat] n0)
            (fun [nat nat (eq v1 (succ v0)) nat]
                ("ite" [1] nat (le v0 v3) ("Nat.decLe" v0 v3) ("Nat.modCore" v3 v0) v3))));
}

fn matching(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let lt = term!(m, ("LT.lt" [0] nat "instLTNat"));
    let eq = term!(m, ("Eq" [1] nat));
    let n0 = m.numeral(nat, "0");

    decl!(m, def "namedPattern" [u] [(sort u) v0 v1 ("Eq" [u] v2 v1 v0)] v3 => v1);

    decl!(m, def "Nat.mod.match_1" [u_1]
        [(pi [nat nat] (sort u_1)) nat nat (pi [nat] (v3 n0 v0))
            (pi [nat nat (eq v1 (succ v0)) nat]
                (v7 ("namedPattern" [1] nat v3 (succ v2) v1) v0))]
            (v4 v3 v2) =>
        ("Nat.casesOn" [u_1] (fun [nat] (v5 v0 v3)) v3 (v1 v2)
            (fun [nat] (v1 (succ v0) v0 ("Eq.refl" [1] nat (succ v0)) v3))));

    decl!(m, def "Nat.div.go.match_1" [u_1]
        [nat (pi [nat (lt v1 v0)] (sort u_1)) nat (lt v2 v0)
            (pi [nat (lt v4 (succ v0))] (v4 (succ v1) v0))]
            (v3 v2 v1) =>
        ("Nat.casesOn" [u_1] (fun [nat] (pi [(lt v5 v0)] (v5 v1 v0))) v2
            (fun [(lt v4 zero)]
                ("False.elim" [u_1] (v4 zero v0)
                    ("Nat.le.casesOn" (succ v5)
                        (fun [nat ("Nat.le" (succ v6) v0)]
                            (pi
                                [(eq zero v1)
                                    ("HEq" [0] (lt v8 zero) v3 ("Nat.le" (succ v8) v2) v1)]
                                "False"))
                        zero v0
                        (fun [(eq zero (succ v5))]
                            ("False.elim" [0]
                                (pi
                                    [("HEq" [0] (lt v6 zero) v1
                                         ("Nat.le" (succ v6) (succ v6))
                                         ("Nat.le.refl" (succ v6)))]
                                    "False")
                                ("noConfusion_of_Nat" [1] nat "Nat.ctorIdx" zero (succ v6)
                                    v0)))
                        (fun [nat ("Nat.le" (succ v6) v0) (eq zero (succ v1))]
                            ("False.elim" [0]
                                (pi
                                    [("HEq" [0] (lt v8 zero) v3
                                         ("Nat.le" (succ v8) (succ v2))
                                         ("Nat.le.step" (succ v8) v2 v1))]
                                    "False")
                                ("noConfusion_of_Nat" [1] nat "Nat.ctorIdx" zero (succ v2)
                                    v0)))
                        ("Eq.refl" [1] nat zero) ("HEq.refl" [0] (lt v5 zero) v0))))
            (fun [nat (lt v5 (succ v0))] (v2 v1 v0)) v1));
}
