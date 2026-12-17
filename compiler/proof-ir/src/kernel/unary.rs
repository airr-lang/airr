//! A type in Sort 1 with a base and a positive unary step.
//! Check the full declaration, even if the caller only mentions the type.
use super::{
    Kind, Pending, Result, bail, ensure,
    shape::{Shape, bind},
};
use crate::{Group, NameId};

/// Return the checked base and successor in semantic order.
pub(super) fn check(env: &Pending, g: &Group) -> Result<(NameId, NameId)> {
    use Shape::*;
    let ([family], [_, _], [rec]) = (g.types.as_slice(), g.ctors.as_slice(), g.recs.as_slice())
    else {
        bail!("unsupported inductive group")
    };
    let ty = &env.declarations[family];
    let Kind::Inductive {
        num_params: 0,
        num_indices: 0,
        num_nested: 0,
        is_rec,
        is_reflexive: false,
        is_unsafe: false,
        all,
        ctors,
    } = &ty.kind
    else {
        bail!("invalid unary family")
    };
    ensure!(
        *is_rec
            && all == &g.types
            && ctors == &g.ctors
            && ty.level_params.is_empty()
            && Type.matches(env, ty.ty),
        "invalid unary family"
    );

    let elim = &env.declarations[rec];
    let Kind::Recursor {
        num_params: 0,
        num_indices: 0,
        num_motives: 1,
        num_minors: 2,
        k: false,
        is_unsafe: false,
        all,
        rules,
    } = &elim.kind
    else {
        bail!("invalid unary recursor")
    };
    let [u] = elim.level_params.as_slice() else {
        bail!("invalid unary recursor universe")
    };
    ensure!(
        all == &g.types && rules.len() == 2,
        "invalid unary recursor rules"
    );

    let data = Data(*family);
    let mut params = vec![bind(std::slice::from_ref(&data), Sort(*u), Pi)];
    let mut fields = vec![];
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
            bail!("invalid unary constructor")
        };
        let i = i as u64;
        ensure!(
            induct == *family
                && index == i
                && d.level_params.is_empty()
                && num_fields <= 1
                && !fields.contains(&num_fields),
            "invalid unary constructor metadata"
        );
        fields.push(num_fields);
        let minor = if num_fields == 0 {
            ensure!(data.matches(env, d.ty), "invalid base constructor result");
            Var(i).apply([Data(ctor)])
        } else {
            // Only a direct field of the family itself may introduce recursion.
            ensure!(
                bind(std::slice::from_ref(&data), data.clone(), Pi).matches(env, d.ty),
                "expected a strictly positive recursive field and the same result family"
            );
            // (k : D) → motive k → motive (step k)
            bind(
                &[data.clone(), Var(i + 1).apply([Var(0)])],
                Var(i + 2).apply([Data(ctor).apply([Var(1)])]),
                Pi,
            )
        };
        params.push(minor);
    }
    params.push(data);
    ensure!(
        bind(&params, Var(3).apply([Var(0)]), Pi).matches(env, elim.ty),
        "invalid unary recursor type"
    );
    for (i, rule) in rules.iter().enumerate() {
        ensure!(
            rule.ctor == g.ctors[i] && rule.num_fields == fields[i],
            "invalid unary recursor rule"
        );
        // The recursive call must keep the original motive and both minor
        // premises and recurse exactly on the freshly bound predecessor.
        let rhs = if fields[i] == 0 {
            bind(&params[..3], Var(1 - i as u64), Lam)
        } else {
            let ih = Const(*rec, *u).apply([Var(3), Var(2), Var(1), Var(0)]);
            bind(&params, Var(2 - i as u64).apply([Var(0), ih]), Lam)
        };
        ensure!(rhs.matches(env, rule.rhs), "invalid unary computation rule");
    }
    let base = fields[0] as usize;
    Ok((g.ctors[base], g.ctors[1 - base]))
}
