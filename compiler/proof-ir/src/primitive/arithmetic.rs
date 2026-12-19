//! Lean's course-of-values recursion records the result for the previous
//! argument in the first component of a PProd.
use super::*;

pub(crate) fn basic(m: &mut Terms, include_shift: bool) {
    recursion(m);
    arithmetic(m, include_shift);
    predecessor(m);
}

fn recursion(m: &mut Terms) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");

    decl!(m, def "Nat.below" [u] [(pi [nat] (sort u)) nat] (sort (Max 1 u)) =>
        ("Nat.rec" [(succ (Max 1 u))] (fun [nat] (sort (Max 1 u))) ("PUnit" [(Max 1 u)])
            (fun [nat (sort (Max 1 u))] ("PProd" [u (Max 1 u)] (v3 v1) v0)) v0));

    decl!(m, def "Nat.brecOn.go" [u]
        [(pi [nat] (sort u)) nat (pi [nat ("Nat.below" [u] v2 v0)] (v3 v1))]
            ("PProd" [u (Max 1 u)] (v2 v1) ("Nat.below" [u] v2 v1)) =>
        ("Nat.rec" [(Max 1 u)]
            (fun [nat] ("PProd" [u (Max 1 u)] (v3 v0) ("Nat.below" [u] v3 v0)))
            ("PProd.mk" [u (Max 1 u)] (v2 zero) ("PUnit" [(Max 1 u)])
                (v0 zero ("PUnit.unit" [(Max 1 u)])) ("PUnit.unit" [(Max 1 u)]))
            (fun [nat ("PProd" [u (Max 1 u)] (v3 v0) ("Nat.below" [u] v3 v0))]
                ("PProd.mk" [u (Max 1 u)] (v4 (succ v1))
                    ("PProd" [u (Max 1 u)] (v4 v1) ("Nat.below" [u] v4 v1)) (v2 (succ v1) v0)
                    v0))
            v1));

    decl!(m, def "Nat.brecOn" [u]
        [(pi [nat] (sort u)) nat (pi [nat ("Nat.below" [u] v2 v0)] (v3 v1))] (v2 v1) =>
        (proj "PProd" 0 ("Nat.brecOn.go" [u] v2 v1 v0)));

    decl!(m, def "Nat.casesOn" [u]
        [(pi [nat] (sort u)) nat (v1 zero) (pi [nat] (v3 (succ v0)))] (v3 v2) =>
        ("Nat.rec" [u] v3 v1 (fun [nat (v4 v0)] (v2 v1)) v2));

    decl!(m, def "OfNat.ofNat" [u] [(sort (succ u)) nat ("OfNat" [u] v1 v0)] v2 =>
        (proj "OfNat" 0 v0));

    decl!(m, def "instOfNatNat" [] [nat] ("OfNat" [0] nat v0) => ("OfNat.mk" [0] nat v0 v0));
}

// Add, multiply, subtract and shift recurse on the right operand. The
// previous result is a function of the left operand, which can change.
fn arithmetic(m: &mut Terms, include_shift: bool) {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let nat = term!(m, "Nat");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let mul = term!(m, ("HMul.hMul" [0 0 0] nat nat nat ("instHMul" [0] nat "instMulNat")));
    let n0 = m.numeral(nat, "0");
    let n2 = m.numeral(nat, "2");

    let motive = term!(m, (fun [nat] (pi [nat] nat)));
    let below = term!(m, ("Nat.below" [1] motive));
    let previous = term!(m, (proj "PProd" 0 v0));
    let result = term!(m, (previous v2));
    let plus_one = term!(m, (succ result));
    let plus_base = term!(m, ("Nat.add" result v2));
    let pred = term!(m, ("Nat.pred" result));
    let double = term!(m, (previous (mul n2 v2)));

    // Subtraction reuses the multiplication matcher. Addition matches
    // Nat.zero directly. The other matchers go through OfNat.ofNat.
    for (matcher, base) in [
        ("Nat.add.match_1", zero),
        ("Nat.mul.match_1", n0),
        ("Nat.shiftLeft.match_1", n0),
    ] {
        if !include_shift && matcher == "Nat.shiftLeft.match_1" {
            continue;
        }
        decl!(m, def matcher [u_1]
            [(pi [nat nat] (sort u_1)) nat nat (pi [nat] (v3 v0 base))
             (pi [nat nat] (v5 v1 (succ v0)))] (v4 v3 v2) =>
            ("Nat.casesOn" [u_1] (fun [nat] (v5 v4 v0)) v2 (v1 v3) (fun [nat] (v1 v4 v0))));
    }

    for (name, matcher, base, initial, next) in [
        ("Nat.add", "Nat.add.match_1", zero, v1, plus_one),
        ("Nat.mul", "Nat.mul.match_1", n0, n0, plus_base),
        ("Nat.sub", "Nat.mul.match_1", n0, v1, pred),
        ("Nat.shiftLeft", "Nat.shiftLeft.match_1", n0, v1, double),
    ] {
        if !include_shift && name == "Nat.shiftLeft" {
            continue;
        }
        let step = format!("{name}._f");
        let step_name = step.as_str();
        decl!(m, def step_name [] [nat (below v0) nat] nat =>
            (matcher [1] (fun [nat nat] (pi [(below v0)] nat)) v0 v2
                (fun [nat (below base)] initial)
                (fun [nat nat (below (succ v0))] next) v1));
        decl!(m, def name [] [nat nat] nat =>
            ("Nat.brecOn" [1] motive v0 (step_name []) v1));
    }
}

// Both comparisons recurse on the left. For zero on the left, ble
// always returns true, whereas beq also inspects the right operand.
pub(crate) fn comparison(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");

    decl!(m, def "Nat.ble.match_1" [u_1]
        [(pi [nat nat] (sort u_1)) nat nat (pi [nat] (v3 zero v0))
            (pi [nat] (v4 (succ v0) zero)) (pi [nat nat] (v6 (succ v1) (succ v0)))]
            (v5 v4 v3) =>
        ("Nat.casesOn" [u_1] (fun [nat] (v6 v0 v4)) v4 (v2 v3)
            (fun [nat]
                ("Nat.casesOn" [u_1] (fun [nat] (v7 (succ v1) v0)) v4 (v2 v0)
                    (fun [nat] (v2 v1 v0))))));

    decl!(m, def "Nat.beq.match_1" [u_1]
        [(pi [nat nat] (sort u_1)) nat nat (pi ["Unit"] (v3 zero zero))
            (pi [nat] (v4 zero (succ v0))) (pi [nat] (v5 (succ v0) zero))
            (pi [nat nat] (v7 (succ v1) (succ v0)))]
            (v6 v5 v4) =>
        ("Nat.casesOn" [u_1] (fun [nat] (v7 v0 v5)) v5
            ("Nat.casesOn" [u_1] (fun [nat] (v7 zero v0)) v4 (v3 "Unit.unit")
                (fun [nat] (v3 v0)))
            (fun [nat]
                ("Nat.casesOn" [u_1] (fun [nat] (v8 (succ v1) v0)) v5 (v2 v0)
                    (fun [nat] (v2 v1 v0))))));

    let motive = term!(m, (fun [nat] (pi [nat] bool_ty)));
    let below = term!(m, ("Nat.below" [1] motive));
    let target = term!(m, (fun [nat nat] (pi [(below v1)] bool_ty)));
    let positive_zero = term!(m, (fun [nat (below (succ v0))] falsity));
    let recurse = term!(m, (fun [nat nat (below (succ v1))] ((proj "PProd" 0 v0) v1)));

    decl!(m, def "Nat.ble._f" [] [nat (below v0) nat] bool_ty =>
        ("Nat.ble.match_1" [1] target v2 v0
            (fun [nat (below zero)] truth) positive_zero recurse v1));
    decl!(m, def "Nat.beq._f" [] [nat (below v0) nat] bool_ty =>
        ("Nat.beq.match_1" [1] target v2 v0
            (fun ["Unit" (below zero)] truth) (fun [nat (below zero)] falsity)
            positive_zero recurse v1));
    for (name, step) in [("Nat.ble", "Nat.ble._f"), ("Nat.beq", "Nat.beq._f")] {
        decl!(m, def name [] [nat nat] bool_ty =>
            ("Nat.brecOn" [1] motive v1 (step []) v0));
    }
}

// Pred and pow share the same unary match. The base is fixed throughout
// the exponent recursion, so its recursive result has type Nat.
fn predecessor(m: &mut Terms) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let n0 = m.numeral(nat, "0");

    decl!(m, def "Nat.pow.match_1" [u_1]
        [(pi [nat] (sort u_1)) nat (pi ["Unit"] (v2 n0)) (pi [nat] (v3 (succ v0)))] (v3 v2) =>
        ("Nat.casesOn" [u_1] (fun [nat] (v4 v0)) v2 (v1 "Unit.unit") (fun [nat] (v1 v0))));

    decl!(m, def "Nat.pred" [] [nat] nat =>
        ("Nat.pow.match_1" [1] (fun [nat] nat) v0 (fun ["Unit"] n0) (fun [nat] v0)));
}

pub(crate) fn power(m: &mut Terms) {
    let [v0, v1, _, _, v4] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let n0 = m.numeral(nat, "0");
    let n1 = m.numeral(nat, "1");
    let motive = term!(m, (fun [nat] nat));
    let below = term!(m, ("Nat.below" [1] motive));
    decl!(m, def "Nat.pow._f" [] [nat nat (below v0)] nat =>
        ("Nat.pow.match_1" [1] (fun [nat] (pi [(below v0)] nat)) v1
            (fun ["Unit" (below n0)] n1)
            (fun [nat (below (succ v0))] ("Nat.mul" (proj "PProd" 0 v0) v4)) v0));
    decl!(m, def "Nat.pow" [] [nat nat] nat =>
        ("Nat.brecOn" [1] motive v0 ("Nat.pow._f" v1)));
}
