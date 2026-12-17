//! A single fixed type parameter, one empty constructor and one head/tail
//! constructor. Validate all binders and both rules before any reduction.
use super::{
    Expr, Kind, Pending, Result, bail, ensure,
    shape::{Shape, bind},
};
use crate::Group;

pub(super) fn check(env: &Pending, g: &Group, indexed: bool) -> Result<()> {
    use Shape::*;
    let ([family], [_, _], [rec]) = (g.types.as_slice(), g.ctors.as_slice(), g.recs.as_slice())
    else {
        bail!("unsupported list group")
    };
    let ty = &env.declarations[family];
    let Kind::Inductive {
        num_params: 1,
        num_indices,
        num_nested: 0,
        is_rec: true,
        is_reflexive: false,
        is_unsafe: false,
        all,
        ctors,
    } = &ty.kind
    else {
        bail!("invalid list family")
    };
    let [u] = ty.level_params.as_slice() else {
        bail!("invalid list universe")
    };
    ensure!(
        *num_indices == u64::from(indexed),
        "invalid family index count"
    );
    // The index must be a checked unary type. Use its actual constructors
    // when checking the result indices, motives and recursive calls below.
    let mut domains = vec![TypeAt(*u)];
    let number = if indexed {
        let Expr::Forall(a) = env.expr(ty.ty) else {
            bail!("missing element type")
        };
        let Expr::Forall(n) = env.expr(a.body) else {
            bail!("missing family length index")
        };
        let Expr::Const(nat, _) = env.expr(n.domain) else {
            bail!("invalid length index")
        };
        let Some(numbers) = env.groups().iter().find(|g| g.types == [*nat]) else {
            bail!("missing length index family")
        };
        let (zero, succ) = super::unary::check(env, numbers)?;
        domains.push(Data(*nat));
        Some((*nat, zero, succ))
    } else {
        None
    };
    ensure!(
        all == &g.types && ctors == &g.ctors && bind(&domains, TypeAt(*u), Pi).matches(env, ty.ty),
        "invalid list family type"
    );

    let elim = &env.declarations[rec];
    let Kind::Recursor {
        num_params: 1,
        num_indices,
        num_motives: 1,
        num_minors: 2,
        k: false,
        is_unsafe: false,
        all,
        rules,
    } = &elim.kind
    else {
        bail!("invalid list recursor")
    };
    let [v, u] = elim.level_params.as_slice() else {
        bail!("invalid list recursor universes")
    };
    ensure!(
        *num_indices == u64::from(indexed) && v != u && all == &g.types && rules.len() == 2,
        "invalid list recursor parameters"
    );

    // In the recursor, u is the element universe and v the motive universe.
    // The constructor declarations bind their own universe names.
    let list = |index| Const(*family, *u).apply([Var(index)]);
    let major = |depth| match number {
        Some((nat, _, _)) => vec![Data(nat), list(depth + 1).apply([Var(0)])],
        None => vec![list(depth)],
    };
    let motive = bind(&major(0), Sort(*v), Pi);
    let mut params = vec![TypeAt(*u), motive];
    let mut fields = vec![];
    for (i, &ctor) in g.ctors.iter().enumerate() {
        let d = &env.declarations[&ctor];
        let Kind::Constructor {
            induct,
            index,
            num_params: 1,
            num_fields,
            is_unsafe: false,
        } = d.kind
        else {
            bail!("invalid list constructor")
        };
        let [w] = d.level_params.as_slice() else {
            bail!("invalid list constructor universe")
        };
        let i = i as u64;

        ensure!(
            induct == *family
                && index == i
                && (num_fields == 0 || num_fields == 2 + u64::from(indexed))
                && !fields.contains(&num_fields),
            "invalid list constructor metadata"
        );
        fields.push(num_fields);
        let result = |i| Const(*family, *w).apply([Var(i)]);
        let intro = Const(ctor, *u);
        let minor = if let Some((nat, zero, succ)) = number {
            if num_fields == 0 {
                ensure!(
                    bind(&[TypeAt(*w)], result(0).apply([Data(zero)]), Pi).matches(env, d.ty),
                    "invalid empty vector index"
                );
                Var(i).apply([Data(zero), intro.apply([Var(i + 1)])])
            } else {
                let args = [TypeAt(*w), Data(nat), Var(1), result(2).apply([Var(1)])];
                let out = result(3).apply([Data(succ).apply([Var(2)])]);
                ensure!(
                    bind(&args, out, Pi).matches(env, d.ty),
                    "invalid vector tail or successor index"
                );
                let cons = intro.apply([Var(i + 5), Var(3), Var(2), Var(1)]);
                let ih = Var(i + 3).apply([Var(2), Var(0)]);
                bind(
                    &[Data(nat), Var(i + 2), list(i + 3).apply([Var(1)]), ih],
                    Var(i + 4).apply([Data(succ).apply([Var(3)]), cons]),
                    Pi,
                )
            }
        } else if num_fields == 0 {
            ensure!(
                bind(&[TypeAt(*w)], result(0), Pi).matches(env, d.ty),
                "invalid empty list constructor"
            );
            Var(i).apply([intro.apply([Var(i + 1)])])
        } else {
            // (A : Type w) → A → D A → D A. Both occurrences must keep A.
            ensure!(
                bind(&[TypeAt(*w), Var(0), result(1)], result(2), Pi).matches(env, d.ty),
                "expected a head of type A and a strictly positive tail of type D A"
            );
            // head, tail, ih : motive tail ⊢ motive (cons A head tail)
            let cons = intro.apply([Var(i + 4), Var(2), Var(1)]);
            bind(
                &[Var(i + 1), list(i + 2), Var(i + 2).apply([Var(0)])],
                Var(i + 3).apply([cons]),
                Pi,
            )
        };
        params.push(minor);
    }
    params.extend(major(3));
    let out = if indexed {
        Var(4).apply([Var(1), Var(0)])
    } else {
        Var(3).apply([Var(0)])
    };
    ensure!(
        bind(&params, out, Pi).matches(env, elim.ty),
        "invalid list recursor type"
    );

    for (i, rule) in rules.iter().enumerate() {
        ensure!(
            rule.ctor == g.ctors[i] && rule.num_fields == fields[i],
            "invalid list recursor rule"
        );
        let rhs = if fields[i] == 0 {
            bind(&params[..4], Var(1 - i as u64), Lam)
        } else if let Some((nat, _, _)) = number {
            // The recursive call consumes the predecessor and the tail.
            let ih = Rec(*rec, *v, *u).apply([Var(6), Var(5), Var(4), Var(3), Var(2), Var(0)]);
            let body = Var(4 - i as u64).apply([Var(2), Var(1), Var(0), ih]);
            let minor = bind(&[Data(nat), Var(4), list(5).apply([Var(1)])], body, Lam);
            bind(&params[..4], minor, Lam)
        } else {
            // A, motive, minor0, minor1, head, tail. Recurse on the tail
            // alone, preserving the element type, motive and both minors.
            let ih = Rec(*rec, *v, *u).apply([Var(5), Var(4), Var(3), Var(2), Var(0)]);
            let body = Var(3 - i as u64).apply([Var(1), Var(0), ih]);
            let minor = bind(&[Var(3), list(4)], body, Lam);
            bind(&params[..4], minor, Lam)
        };
        ensure!(rhs.matches(env, rule.rhs), "invalid list computation rule");
    }
    Ok(())
}
