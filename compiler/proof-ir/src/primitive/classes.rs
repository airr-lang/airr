//! Type classes and data required by the arithmetic equations.
use super::*;

pub(crate) fn units(m: &mut Terms) {
    let [v0, _, v2] = m.vars();
    let ty = term!(m,(sort 1));
    family!(m, "PUnit" [u] (0, 0, false, false)
        (sort u),
        rec [u_1]
        (pi [(pi [("PUnit" [u])] (sort u_1)) (v0 ("PUnit.unit" [u])) ("PUnit" [u])] (v2 v0)),
        "PUnit.unit" 0 ("PUnit" [u]) =>
            v0,
    );

    decl!(m, def "Unit" [] [] ty => ("PUnit" [1]));

    decl!(m, def "Unit.unit" [] [] "Unit" => ("PUnit.unit" [1]));
    decl!(m, def "outParam" [u] [(sort u)] (sort u) => v0);
}

pub(crate) fn data(m: &mut Terms) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let nat = term!(m, "Nat");
    family!(m, "PProd" [u v] (2, 0, false, false)
        (pi [(sort u) (sort v)] (sort (Max (Max 1 u) v))),
        rec [u_1]
        (pi
            [(sort u) (sort v) (pi [("PProd" [u v] v1 v0)] (sort u_1))
                (pi [v2 v2] (v2 ("PProd.mk" [u v] v4 v3 v1 v0))) ("PProd" [u v] v3 v2)]
            (v2 v0)),
        "PProd.mk" 2 (pi [(sort u) (sort v) v1 v1] ("PProd" [u v] v3 v2)) =>
            (fun [v3 v3] (v2 v1 v0)),
    );

    family!(m, "OfNat" [u] (2, 0, false, false)
        (pi [(sort (succ u)) nat] (sort (succ u))),
        rec [u_1]
        (pi
            [(sort (succ u)) nat (pi [("OfNat" [u] v1 v0)] (sort u_1))
                (pi [v2] (v1 ("OfNat.mk" [u] v3 v2 v0))) ("OfNat" [u] v3 v2)]
            (v2 v0)),
        "OfNat.mk" 1 (pi [(sort (succ u)) nat v1] ("OfNat" [u] v2 v1)) =>
            (fun [v3] (v1 v0)),
    );
}
pub(crate) fn decisions(m: &mut Terms) {
    let [v0, v1, v2, v3] = m.vars();
    let prop = term!(m,(sort 0));
    let ty = term!(m,(sort 1));
    let bool_ty = term!(m, "Bool");
    family!(m, "Decidable" [] (1, 0, false, false)
        (pi [prop] ty),
        rec [u]
        (pi
            [prop (pi [("Decidable" v0)] (sort u))
                (pi [bool_ty ("Bool.Reflects" v0 v2)] (v2 ("Decidable.intro" v3 v1 v0)))
                ("Decidable" v2)]
            (v2 v0)),
        "Decidable.intro" 2 (pi [prop bool_ty ("Bool.Reflects" v0 v1)] ("Decidable" v2)) =>
            (fun [bool_ty ("Bool.Reflects" v0 v3)] (v2 v1 v0)),
    );
}
pub(crate) fn heterogeneous_equality(m: &mut Terms) {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let prop = term!(m,(sort 0));
    family!(m, "HEq" [u] (2, 2, false, true)
        (pi [(sort u) v0 (sort u) v0] prop),
        rec [u_1]
        (pi
            [(sort u) v0 (pi [(sort u) v0 ("HEq" [u] v3 v2 v1 v0)] (sort u_1))
                (v0 v2 v1 ("HEq.refl" [u] v2 v1)) (sort u) v0 ("HEq" [u] v5 v4 v1 v0)]
            (v4 v2 v1 v0)),
        "HEq.refl" 0 (pi [(sort u) v0] ("HEq" [u] v1 v0 v1 v0)) =>
            v0,
    );
}

// HAdd, HSub, HMul, HDiv and HMod let the result type be an output parameter.
// Their recursors bind the plain type after eliminating the marker.
pub(crate) fn operators(m: &mut Terms, op_names: &[&str]) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let nat = term!(m, "Nat");

    for (class, method, instance, op) in [
        ("Add", "Add.add", "instAddNat", "Nat.add"),
        ("Sub", "Sub.sub", "instSubNat", "Nat.sub"),
        ("Mul", "Mul.mul", "instMulNat", "Nat.mul"),
        ("Div", "Div.div", "Nat.instDiv", "Nat.div"),
        ("Mod", "Mod.mod", "Nat.instMod", "Nat.mod"),
    ] {
        if !op_names.contains(&class) {
            continue;
        }
        let ctor = format!("{class}.mk");
        let ctor = ctor.as_str();
        heterogeneous(m, class);
        let hclass = format!("H{class}");
        let hclass = hclass.as_str();
        let hctor = format!("{hclass}.mk");
        let hctor = hctor.as_str();
        let inst = format!("inst{hclass}");
        let inst = inst.as_str();
        let a = term!(m, (sort (succ u)));
        family!(m, class [u] (1, 0, false, false)
            (pi [a] a),
            rec [u_1]
            (pi [a (pi [(class [u] v0)] (sort u_1))
                (pi [(pi [v1 v2] v3)] (v1 (ctor [u] v2 v0))) (class [u] v2)] (v2 v0)),
            ctor 1 (pi [a (pi [v0 v1] v2)] (class [u] v1)) =>
                (fun [(pi [v2 v3] v4)] (v1 v0)),
        );
        decl!(m, def method [u] [a (class [u] v0)] (pi [v1 v2] v3) =>
            (proj class 0 v0));
        decl!(m, def inst [u_1] [(sort (succ u_1)) (class [u_1] v0)]
            (hclass [u_1 u_1 u_1] v1 v1 v1) =>
            (hctor [u_1 u_1 u_1] v1 v1 v1 (fun [v1 v2] (method [u_1] v3 v2 v1 v0))));
        decl!(m, def instance [] [] (class [0] nat) => (ctor [0] nat (op [])));
    }
}

// The heterogeneous operator is shared by the binary classes and Pow.
pub(crate) fn heterogeneous(m: &mut Terms, class: &str) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let hetero = format!("H{class}");
    let hclass = hetero.as_str();
    let hctor = format!("{hclass}.mk");
    let hctor = hctor.as_str();
    let hmethod = format!("{hclass}.h{class}");
    let hmethod = hmethod.as_str();
    let a = term!(m, (sort (succ u)));
    let b = term!(m, (sort (succ v)));
    let c = term!(m, (sort (succ w)));
    let out = term!(m, ("outParam" [(succ (succ w))] c));

    family!(m, hclass [u v w] (3, 0, false, false)
        (pi [a b out] (sort (Max (Max (succ u) (succ v)) (succ w)))),
        rec [u_1]
        (pi [a b c (pi [(hclass [u v w] v2 v1 v0)] (sort u_1))
             (pi [(pi [v3 v3] v3)] (v1 (hctor [u v w] v4 v3 v2 v0)))
             (hclass [u v w] v4 v3 v2)] (v2 v0)),
        hctor 1 (pi [a b out (pi [v2 v2] v2)] (hclass [u v w] v3 v2 v1)) =>
            (fun [(pi [v4 v4] v4)] (v1 v0)),
    );
    decl!(m, def hmethod [u v w] [a b out (hclass [u v w] v2 v1 v0)]
        (pi [v3 v3] v3) => (proj hclass 0 v0));
}
