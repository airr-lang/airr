//! Check P : N → Prop with a closed base and a step at a fixed offset.
//! The index type must itself pass the unary schema, even for an export
//! that asks only for the predicate declaration.
use super::{
    Expr, ExprId, Kind, Pending, Result, bail, ensure,
    shape::{Shape, bind},
    unary,
};
use crate::Group;
use anyhow::Context;

// Count applications iteratively. The schema below checks the head of
// each application and the final argument, under the right binders.
fn offset(env: &Pending, mut ty: ExprId, fields: u64) -> Result<usize> {
    for _ in 0..fields {
        let Expr::Forall(b) = env.expr(ty) else {
            bail!("missing predicate field")
        };
        ty = b.body;
    }
    let Expr::App(_, mut index) = *env.expr(ty) else {
        bail!("missing predicate index")
    };
    let mut count = 0;
    while let Expr::App(_, arg) = *env.expr(index) {
        count += 1;
        ensure!(count < super::TERM_LIMIT, "proof term limit exceeded");
        index = arg;
    }
    Ok(count)
}

pub(super) fn check(env: &Pending, g: &Group) -> Result<()> {
    use Shape::*;
    let ([family], [_, _], [rec]) = (g.types.as_slice(), g.ctors.as_slice(), g.recs.as_slice())
    else {
        bail!("unsupported predicate group")
    };
    let d = &env.declarations[family];
    let Kind::Inductive {
        num_params: 0,
        num_indices: 1,
        num_nested: 0,
        is_rec: true,
        is_reflexive: false,
        is_unsafe: false,
        all,
        ctors,
    } = &d.kind
    else {
        bail!("invalid predicate family")
    };
    let Expr::Forall(n) = env.expr(d.ty) else {
        bail!("missing predicate domain")
    };
    let Expr::Const(nat, _) = env.expr(n.domain) else {
        bail!("invalid predicate domain")
    };
    ensure!(
        all == &g.types
            && ctors == &g.ctors
            && d.level_params.is_empty()
            && bind(&[Data(*nat)], Prop, Pi).matches(env, d.ty),
        "invalid predicate family type"
    );
    let numbers = env
        .groups()
        .iter()
        .find(|group| group.types == [*nat])
        .context("missing predicate index family")?;
    let (zero, succ) = unary::check(env, numbers)?;

    let elim = &env.declarations[rec];
    let Kind::Recursor {
        num_params: 0,
        num_indices: 1,
        num_motives: 1,
        num_minors: 2,
        k: false,
        is_unsafe: false,
        all,
        rules,
    } = &elim.kind
    else {
        bail!("invalid predicate recursor")
    };
    ensure!(
        all == &g.types && rules.len() == 2 && elim.level_params.is_empty(),
        "invalid predicate recursor parameters"
    );
    let premise = Data(*family).apply([Var(0)]);
    let fields = [Data(*nat), premise];
    // Multiple proofs may inhabit P n. Elimination must stay in Prop.
    let mut params = vec![bind(&fields, Prop, Pi)];
    let mut arities = vec![];
    for (i, &ctor) in g.ctors.iter().enumerate() {
        let d = &env.declarations[&ctor];
        let Kind::Constructor {
            induct,
            index,
            num_params: 0,
            num_fields,
            is_unsafe: false,
        } = d.kind
        else {
            bail!("invalid predicate constructor")
        };
        let i = i as u64;
        ensure!(
            induct == *family
                && index == i
                && d.level_params.is_empty()
                && matches!(num_fields, 0 | 2)
                && !arities.contains(&num_fields),
            "invalid predicate constructor metadata"
        );
        arities.push(num_fields);
        let count = offset(env, d.ty, num_fields)?;
        let advance = |base| Successors(succ, count, Box::new(base));
        let minor = if num_fields == 0 {
            let start = advance(Data(zero));
            ensure!(
                Data(*family).apply([start.clone()]).matches(env, d.ty),
                "invalid predicate base index"
            );
            Var(i).apply([start, Data(ctor)])
        } else {
            let result = Data(*family).apply([advance(Var(1))]);
            ensure!(
                bind(&fields, result, Pi).matches(env, d.ty),
                "expected a strictly positive proof field and the same index parameter"
            );
            // k, h : P k, ih : motive k h ⊢ motive (k + c) (step k h)
            let ih = Var(i + 2).apply([Var(1), Var(0)]);
            let proof = Data(ctor).apply([Var(2), Var(1)]);
            let result = Var(i + 3).apply([advance(Var(2)), proof]);
            bind(&fields, bind(&[ih], result, Pi), Pi)
        };
        params.push(minor);
    }
    params.extend(fields);
    ensure!(
        bind(&params, Var(4).apply([Var(1), Var(0)]), Pi).matches(env, elim.ty),
        "invalid predicate recursor type"
    );
    for (i, rule) in rules.iter().enumerate() {
        ensure!(
            rule.ctor == g.ctors[i] && rule.num_fields == arities[i],
            "invalid predicate recursor rule"
        );
        let rhs = if arities[i] == 0 {
            bind(&params[..3], Var(1 - i as u64), Lam)
        } else {
            // Only recurse on h at its own index k.
            let ih = Data(*rec).apply([Var(4), Var(3), Var(2), Var(1), Var(0)]);
            bind(&params, Var(3 - i as u64).apply([Var(1), Var(0), ih]), Lam)
        };
        ensure!(
            rhs.matches(env, rule.rhs),
            "invalid predicate computation rule"
        );
    }
    Ok(())
}

/// R : N → N → Prop with a fixed lower parameter, reflexivity and a
/// single step on the upper index. Only the proof argument recurses.
pub(super) fn check_from(env: &Pending, g: &Group) -> Result<()> {
    use Shape::*;
    let ([family], [refl, step], [rec]) =
        (g.types.as_slice(), g.ctors.as_slice(), g.recs.as_slice())
    else {
        bail!("unsupported relation group")
    };
    let ty = &env.declarations[family];
    let Kind::Inductive {
        num_params: 1,
        num_indices: 1,
        num_nested: 0,
        is_rec: true,
        is_reflexive: false,
        is_unsafe: false,
        all,
        ctors,
    } = &ty.kind
    else {
        bail!("invalid relation family")
    };
    let Expr::Forall(first) = env.expr(ty.ty) else {
        bail!("missing relation parameter")
    };
    let Expr::Const(nat, _) = env.expr(first.domain) else {
        bail!("invalid relation domain")
    };
    let n = Data(*nat);
    ensure!(
        all == &g.types
            && ctors == &g.ctors
            && ty.level_params.is_empty()
            && bind(&[n.clone(), n.clone()], Prop, Pi).matches(env, ty.ty),
        "invalid relation family type"
    );
    let numbers = env
        .group(*nat)
        .filter(|g| g.types == [*nat])
        .context("missing relation index family")?;
    let (_, succ) = unary::check(env, numbers)?;
    let rel = |lo, hi| Data(*family).apply([Var(lo), hi]);
    let next = |i| Data(succ).apply([Var(i)]);
    let base_ty = bind(std::slice::from_ref(&n), rel(0, Var(0)), Pi);
    let step_ty = bind(&[n.clone(), n.clone(), rel(1, Var(0))], rel(2, next(1)), Pi);
    for (i, (ctor, fields, expected)) in [(refl, 0, base_ty), (step, 2, step_ty)]
        .into_iter()
        .enumerate()
    {
        let d = &env.declarations[ctor];
        ensure!(
            matches!(d.kind,Kind::Constructor{induct,index,num_params:1,num_fields,is_unsafe:false}
            if induct==*family && index==i as u64 && num_fields==fields)
                && d.level_params.is_empty()
                && expected.matches(env, d.ty),
            "invalid relation constructor"
        );
    }
    let elim = &env.declarations[rec];
    let Kind::Recursor {
        num_params: 1,
        num_indices: 1,
        num_motives: 1,
        num_minors: 2,
        k: false,
        is_unsafe: false,
        all,
        rules,
    } = &elim.kind
    else {
        bail!("invalid relation recursor")
    };
    let [base_rule, step_rule] = rules.as_slice() else {
        bail!("invalid relation rule count")
    };
    ensure!(
        elim.level_params.is_empty()
            && all == &g.types
            && base_rule.ctor == *refl
            && base_rule.num_fields == 0
            && step_rule.ctor == *step
            && step_rule.num_fields == 2,
        "invalid relation rules"
    );
    let motive = bind(&[n.clone(), rel(1, Var(0))], Prop, Pi);
    let base = Var(0).apply([Var(1), Data(*refl).apply([Var(1)])]);
    let ih = Var(3).apply([Var(1), Var(0)]);
    let proof = Data(*step).apply([Var(5), Var(2), Var(1)]);
    let advance = bind(
        &[n.clone(), rel(3, Var(0)), ih],
        Var(4).apply([next(2), proof]),
        Pi,
    );
    let params = [n.clone(), motive, base, advance, n, rel(4, Var(0))];
    ensure!(
        bind(&params, Var(4).apply([Var(1), Var(0)]), Pi).matches(env, elim.ty),
        "invalid relation recursor type"
    );
    let call = Data(*rec).apply([Var(5), Var(4), Var(3), Var(2), Var(1), Var(0)]);
    ensure!(
        bind(&params[..4], Var(1), Lam).matches(env, base_rule.rhs)
            && bind(&params, Var(2).apply([Var(1), Var(0), call]), Lam).matches(env, step_rule.rhs),
        "invalid relation computation rule"
    );
    Ok(())
}
