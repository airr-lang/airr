//! Single-family blocks used by the arithmetic equations and their proofs.
//! Each constructor is paired with its recursor branch in declaration order.
use super::*;

pub(super) fn build(m: &mut Model) {
    data(m);
    logic(m);
    relations(m);
    primitive::classes::operators(m, &["Add", "Sub", "Mul", "Mod"]);
}

fn data(m: &mut Model) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let nat = term!(m, "Nat");
    let bool_ty = term!(m, "Bool");
    let zero = term!(m, "Nat.zero");
    let succ = term!(m, "Nat.succ");
    let ty = term!(m, (sort 1));
    let truth = term!(m, "Bool.true");
    let falsity = term!(m, "Bool.false");

    family!(m, "Nat" [] (0, 0, true, false)
        ty,
        rec [u]
        (pi [(pi [nat] (sort u)) (v0 zero) (pi [nat (v2 v0)] (v3 (succ v1))) nat] (v3 v0)),
        "Nat.zero" 0 nat =>
            v1,
        "Nat.succ" 1 (pi [nat] nat) =>
            (fun [nat] (v1 v0 ("Nat.rec" [u] v3 v2 v1 v0))),
    );

    primitive::classes::units(m);
    primitive::classes::data(m);
    family!(m, "Bool" [] (0, 0, false, false)
        ty,
        rec [u]
        (pi [(pi [bool_ty] (sort u)) (v0 falsity) (v1 truth) bool_ty] (v3 v0)),
        "Bool.false" 0 bool_ty =>
            v1,
        "Bool.true" 0 bool_ty =>
            v0,
    );

    family!(m, "PSigma" [u v] (2, 0, false, false)
        (pi [(sort u) (pi [v0] (sort v))] (sort (Max (Max 1 u) v))),
        rec [u_1]
        (pi
            [(sort u) (pi [v0] (sort v)) (pi [("PSigma" [u v] v1 v0)] (sort u_1))
                (pi [v2 (v2 v0)] (v2 ("PSigma.mk" [u v] v4 v3 v1 v0))) ("PSigma" [u v] v3 v2)]
            (v2 v0)),
        "PSigma.mk" 2 (pi [(sort u) (pi [v0] (sort v)) v1 (v1 v0)] ("PSigma" [u v] v3 v2)) =>
            (fun [v3 (v3 v0)] (v2 v1 v0)),
    );
}

fn logic(m: &mut Model) {
    let [v0, v1, v2, v3, v4] = m.vars();
    let prop = term!(m, (sort 0));

    family!(m, "False" [] (0, 0, false, false)
        prop,
        rec [u]
        (pi [(pi ["False"] (sort u)) "False"] (v1 v0)),
    );

    primitive::proofs::truth(m);
    primitive::classes::decisions(m);
    family!(m, "Eq" [u_1] (2, 1, false, true)
        (pi [(sort u_1) v0 v1] prop),
        rec [u]
        (pi
            [(sort u_1) v0 (pi [v1 ("Eq" [u_1] v2 v1 v0)] (sort u))
                (v0 v1 ("Eq.refl" [u_1] v2 v1)) v3 ("Eq" [u_1] v4 v3 v0)]
            (v3 v1 v0)),
        "Eq.refl" 0 (pi [(sort u_1) v0] ("Eq" [u_1] v1 v0 v0)) =>
            v0,
    );

    primitive::classes::heterogeneous_equality(m);
    family!(m, "And" [] (2, 0, false, false)
        (pi [prop prop] prop),
        rec [u]
        (pi
            [prop prop (pi [("And" v1 v0)] (sort u)) (pi [v2 v2] (v2 ("And.intro" v4 v3 v1 v0)))
                ("And" v3 v2)]
            (v2 v0)),
        "And.intro" 2 (pi [prop prop v1 v1] ("And" v3 v2)) =>
            (fun [v3 v3] (v2 v1 v0)),
    );

    family!(m, "Or" [] (2, 0, false, false)
        (pi [prop prop] prop),
        rec []
        (pi
            [prop prop (pi [("Or" v1 v0)] prop) (pi [v2] (v1 ("Or.inl" v3 v2 v0)))
                (pi [v2] (v2 ("Or.inr" v4 v3 v0))) ("Or" v4 v3)]
            (v3 v0)),
        "Or.inl" 1 (pi [prop prop v1] ("Or" v2 v1)) =>
            (fun [v4] (v2 v0)),
        "Or.inr" 1 (pi [prop prop v0] ("Or" v2 v1)) =>
            (fun [v3] (v1 v0)),
    );
}

fn relations(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));

    family!(m, "Nat.le" [] (1, 1, true, false)
        (pi [nat nat] prop),
        rec []
        (pi
            [nat (pi [nat ("Nat.le" v1 v0)] prop) (v0 v1 ("Nat.le.refl" v1))
                (pi [nat ("Nat.le" v3 v0) (v3 v1 v0)] (v4 (succ v2) ("Nat.le.step" v5 v2 v1)))
                nat ("Nat.le" v4 v0)]
            (v4 v1 v0)),
        "Nat.le.refl" 0 (pi [nat] ("Nat.le" v0 v0)) =>
            v1,
        "Nat.le.step" 2 (pi [nat nat ("Nat.le" v1 v0)] ("Nat.le" v2 (succ v1))) =>
            (fun [nat ("Nat.le" v4 v0)] (v2 v1 v0 ("Nat.le.rec" v5 v4 v3 v2 v1 v0))),
    );

    decl!(m, def "Nat.lt" [] [nat nat] prop => ("Nat.le" (succ v1) v0));

    primitive::proofs::below(m);
    for (class, ctor, method, instance, relation) in [
        ("LT", "LT.mk", "LT.lt", "instLTNat", "Nat.lt"),
        ("LE", "LE.mk", "LE.le", "instLENat", "Nat.le"),
    ] {
        family!(m, class [u] (1, 0, false, false)
            (pi [(sort (succ u))] (sort (succ u))),
            rec [u_1]
            (pi [(sort (succ u)) (pi [(class [u] v0)] (sort u_1))
                (pi [(pi [v1 v2] prop)] (v1 (ctor [u] v2 v0))) (class [u] v2)] (v2 v0)),
            ctor 1 (pi [(sort (succ u)) (pi [v0 v1] prop)] (class [u] v1)) =>
                (fun [(pi [v2 v3] prop)] (v1 v0)),
        );
        decl!(m, def method [u] [(sort (succ u)) (class [u] v0)] (pi [v1 v2] prop) =>
            (proj class 0 v0));
        decl!(m, def instance [] [] (class [0] nat) => (ctor [0] nat (relation [])));
    }
}
