//! The first supported inductive schema is the identity family. Check the
//! entire group, including the recursor even when a proof only uses refl.
//! Names determine references inside the group, never its eligibility.
use super::{
    Kind, Pending, Result, bail, ensure,
    shape::{Shape, bind},
};
use crate::Group;

/// Return true for the heterogeneous family. Its index includes the type,
/// so it cannot be used as ordinary equality by tactics or quotient lift.
pub(super) fn check(env: &Pending, g: &Group) -> Result<bool> {
    use Shape::*;
    let ([family], [ctor], [rec]) = (g.types.as_slice(), g.ctors.as_slice(), g.recs.as_slice())
    else {
        bail!("unsupported inductive group")
    };
    let ty = &env.declarations[family];
    let intro = &env.declarations[ctor];
    let elim = &env.declarations[rec];
    let Kind::Inductive {
        num_params: 2,
        num_indices: indices @ (1 | 2),
        num_nested: 0,
        is_rec: false,
        is_reflexive: false,
        is_unsafe: false,
        all,
        ctors,
    } = &ty.kind
    else {
        bail!("unsupported inductive family")
    };
    ensure!(
        all == &g.types && ctors == &g.ctors,
        "invalid family members"
    );
    ensure!(
        matches!(intro.kind, Kind::Constructor {
        index: 0, num_params: 2, num_fields: 0, is_unsafe: false, induct,
    } if induct == *family),
        "invalid equality constructor"
    );
    let Kind::Recursor {
        num_params: 2,
        num_indices,
        num_motives: 1,
        num_minors: 1,
        k: true,
        is_unsafe: false,
        all,
        rules,
    } = &elim.kind
    else {
        bail!("invalid equality recursor")
    };
    let [rule] = rules.as_slice() else {
        bail!("expected a single recursor rule")
    };
    ensure!(
        num_indices == indices && all == &g.types && rule.ctor == *ctor && rule.num_fields == 0,
        "invalid recursor rule"
    );
    let ([u], [v], [motive_u, data_u]) = (
        ty.level_params.as_slice(),
        intro.level_params.as_slice(),
        elim.level_params.as_slice(),
    ) else {
        bail!("invalid equality universe parameters")
    };
    ensure!(motive_u != data_u, "duplicate recursor universe parameter");

    if *indices == 2 {
        // A, a, B, b ⊢ HEq A a B b. Refl fixes both indices to A, a.
        ensure!(
            bind(&[Sort(*u), Var(0), Sort(*u), Var(0)], Prop, Pi).matches(env, ty.ty),
            "invalid heterogeneous equality family type"
        );
        let refl_ty = Const(*family, *v).apply([Var(1), Var(0), Var(1), Var(0)]);
        ensure!(
            bind(&[Sort(*v), Var(0)], refl_ty, Pi).matches(env, intro.ty),
            "invalid heterogeneous equality constructor"
        );
        let major = |offset: u64| {
            Const(*family, *data_u).apply([Var(offset + 3), Var(offset + 2), Var(1), Var(0)])
        };
        let motive = bind(&[Sort(*data_u), Var(0), major(0)], Sort(*motive_u), Pi);
        let refl = Const(*ctor, *data_u).apply([Var(2), Var(1)]);
        let minor = Var(0).apply([Var(2), Var(1), refl]);
        let params = [
            Sort(*data_u),
            Var(0),
            motive,
            minor,
            Sort(*data_u),
            Var(0),
            major(2),
        ];
        let rec_ty = bind(&params, Var(4).apply([Var(2), Var(1), Var(0)]), Pi);
        ensure!(
            rec_ty.matches(env, elim.ty),
            "invalid heterogeneous equality recursor"
        );
        ensure!(
            bind(&params[..4], Var(0), Lam).matches(env, rule.rhs),
            "invalid heterogeneous equality computation rule"
        );
        return Ok(true);
    }

    // (A : Sort u) → A → A → Prop
    let family_ty = bind(&[Sort(*u), Var(0), Var(1)], Prop, Pi);
    ensure!(
        family_ty.matches(env, ty.ty),
        "invalid equality family type"
    );
    // (A : Sort v) → (a : A) → Eq A a a
    let intro_ty = bind(
        &[Sort(*v), Var(0)],
        Const(*family, *v).apply([Var(1), Var(0), Var(0)]),
        Pi,
    );
    ensure!(
        intro_ty.matches(env, intro.ty),
        "invalid equality constructor result"
    );

    // A, a, motive : (b : A) → Eq A a b → Sort m,
    // minor : motive a (refl A a), b, h : Eq A a b ⊢ motive b h
    let eq = Const(*family, *data_u);
    let motive = bind(
        &[Var(1), eq.clone().apply([Var(2), Var(1), Var(0)])],
        Sort(*motive_u),
        Pi,
    );
    let refl = Const(*ctor, *data_u).apply([Var(2), Var(1)]);
    let minor = Var(0).apply([Var(1), refl]);
    let params = [
        Sort(*data_u),
        Var(0),
        motive,
        minor,
        Var(3),
        eq.apply([Var(4), Var(3), Var(0)]),
    ];
    let rec_ty = bind(&params, Var(3).apply([Var(1), Var(0)]), Pi);
    ensure!(
        rec_ty.matches(env, elim.ty),
        "invalid equality recursor type"
    );
    let rhs = bind(&params[..4], Var(0), Lam);
    ensure!(
        rhs.matches(env, rule.rhs),
        "invalid equality computation rule"
    );
    Ok(false)
}
