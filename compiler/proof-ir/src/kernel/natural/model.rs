//! Construct a closed reference environment in memory. This module has no
//! input environment, file access or dependency on the frontend's library.
//! Only the fields compared by standard() are significant. In particular,
//! binder labels, binder visibility and reduction hints are immaterial.
use super::*;
use crate::Metadata;
use crate::primitive::{self, Family, Terms as Model, decl, family, level, term};

pub(super) fn build() -> Pending {
    let mut m = Model(Pending {
        metadata: Metadata::airr(),
        names: [Name::Anonymous].into(),
        levels: vec![Level::Zero],
        exprs: vec![],
        declarations: Default::default(),
        groups: vec![],
        group_index: Default::default(),
        dependency_index: None,
    });
    families::build(&mut m);
    primitive::arithmetic::basic(&mut m, true);
    primitive::arithmetic::comparison(&mut m);
    primitive::arithmetic::power(&mut m);
    decisions(&mut m);
    primitive::division::build(&mut m);
    primitive::proofs::division::cancel(&mut m);
    primitive::proofs::division::build(&mut m);
    gcd::build(&mut m);
    m.0
}

fn decisions(m: &mut Model) {
    use primitive::proofs::order;
    primitive::decisions::decisions(m);
    primitive::decisions::comparison(m);
    primitive::decisions::cases(m);
    let [v0, v1, v2] = m.vars();
    let prop = term!(m, (sort 0));
    decl!(m, def "Not" [] [prop] prop => (pi [v0] "False"));

    decl!(m, def "False.elim" [u] [(sort u) "False"] v1 =>
        ("False.rec" [u] (fun ["False"] v2) v0));

    order::logic(m);
    order::constructor_equality(m);
    order::matching(m);
    order::transitive(m);
    order::comparison(m);
}

mod families;
mod gcd;
