//! Empty propositions admit large elimination.
use super::{
    shape::{Shape::*, bind},
    *,
};
use crate::Group;

pub(super) fn check_empty(env: &Pending, g: &Group) -> Result<()> {
    let ([family], [], [rec]) = (g.types.as_slice(), g.ctors.as_slice(), g.recs.as_slice()) else {
        bail!("unsupported empty group")
    };
    let ty = &env.declarations[family];
    let elim = &env.declarations[rec];
    ensure!(
        matches!(&ty.kind,Kind::Inductive{num_params:0,num_indices:0,num_nested:0,
        is_rec:false,is_reflexive:false,is_unsafe:false,all,ctors} if all==&g.types && ctors.is_empty())
            && ty.level_params.is_empty()
            && Prop.matches(env, ty.ty),
        "invalid empty proposition"
    );
    let [m] = elim.level_params.as_slice() else {
        bail!("invalid empty recursor universe")
    };
    let motive = bind(&[Data(*family)], Sort(*m), Pi);
    ensure!(
        matches!(&elim.kind,Kind::Recursor{num_params:0,num_indices:0,num_motives:1,
        num_minors:0,k:false,is_unsafe:false,all,rules} if all==&g.types && rules.is_empty())
            && bind(&[motive, Data(*family)], Var(1).apply([Var(0)]), Pi).matches(env, elim.ty),
        "invalid empty proposition recursor"
    );
    Ok(())
}
