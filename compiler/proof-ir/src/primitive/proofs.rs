//! Proofs needed by natural number decisions and recursive division.
//! Both callers construct fresh terms. The kernel reference keeps its own
//! inductive families and never consults the frontend environment.
use super::{Family, Terms as Model};
use crate::{Expr, Level, LevelId, NameId};
pub(crate) mod division;
pub(crate) mod order;
pub(crate) mod remainder;

pub(crate) fn truth(m: &mut Model) {
    let [v0, _, v2] = m.vars();
    let prop = term!(m, (sort 0));
    family!(m, "True" [] (0, 0, false, true)
        prop,
        rec [u]
        (pi [(pi ["True"] (sort u)) (v0 "True.intro") "True"] (v2 v0)),
        "True.intro" 0 "True" =>
            v0,
    );
}

pub(crate) fn below(m: &mut Model) {
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
    let nat = term!(m, "Nat");
    let succ = term!(m, "Nat.succ");
    let prop = term!(m, (sort 0));
    family!(m, "Nat.le.below" [] (2, 2, true, false)
        (pi [nat (pi [nat ("Nat.le" v1 v0)] prop) nat ("Nat.le" v2 v0)] prop),
        rec []
        (pi
            [nat (pi [nat ("Nat.le" v1 v0)] prop)
                (pi [nat ("Nat.le" v2 v0) ("Nat.le.below" v3 v2 v1 v0)] prop)
                (v0 v2 ("Nat.le.refl" v2) ("Nat.le.below.refl" v2 v1))
                (pi [nat ("Nat.le" v4 v0) ("Nat.le.below" v5 v4 v1 v0) (v5 v2 v1) (v5 v3 v2 v1)]
                    (v6 (succ v4) ("Nat.le.step" v8 v4 v3)
                        ("Nat.le.below.step" v8 v7 v4 v3 v2 v1)))
                nat ("Nat.le" v5 v0) ("Nat.le.below" v6 v5 v1 v0)]
            (v5 v2 v1 v0)),
        "Nat.le.below.refl" 0 (pi [nat (pi [nat ("Nat.le" v1 v0)] prop)]
                                  ("Nat.le.below" v1 v0 v1 ("Nat.le.refl" v1))) =>
            v1,
        "Nat.le.below.step" 4 (pi
                                  [nat (pi [nat ("Nat.le" v1 v0)] prop) nat ("Nat.le" v2 v0)
                                      ("Nat.le.below" v3 v2 v1 v0) (v3 v2 v1)]
                                  ("Nat.le.below" v5 v4 (succ v3) ("Nat.le.step" v5 v3 v2))) =>
            (fun [nat ("Nat.le" v5 v0) ("Nat.le.below" v6 v5 v1 v0) (v6 v2 v1)]
                (v4 v3 v2 v1 v0 ("Nat.le.below.rec" v8 v7 v6 v5 v4 v3 v2 v1))),
    );
}
