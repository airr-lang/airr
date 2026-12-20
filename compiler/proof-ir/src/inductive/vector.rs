use super::*;

/// D (α : Type u) : Nat → Type u, with a fixed element type and a
/// predecessor carried explicitly by the nonempty constructor.
pub fn emit_vector(path: &str, variants: [ListConstructor<'_>; 2]) -> Result<String> {
    emit(path, variants, None, BinderInfo::Default)
}

pub fn emit_vector_head(
    path: &str,
    variants: [ListConstructor<'_>; 2],
    name: &str,
) -> Result<String> {
    emit(path, variants, Some(name), BinderInfo::Default)
}

pub fn emit_vector_head_implicit(
    path: &str,
    variants: [ListConstructor<'_>; 2],
    name: &str,
) -> Result<String> {
    emit(path, variants, Some(name), BinderInfo::Implicit)
}

fn emit(
    path: &str,
    variants: [ListConstructor<'_>; 2],
    definition: Option<&str>,
    length_info: BinderInfo,
) -> Result<String> {
    use BinderInfo::{Default, Implicit};
    use ListConstructor::*;
    let (nil, cons) = match variants {
        [Nil(_), Cons(_)] => (0, 1),
        [Cons(_), Nil(_)] => (1, 0),
        _ => anyhow::bail!("expected an empty and a nonempty constructor"),
    };
    let mut b = Builder::new();
    let nat = unary(&mut b, "Nat", NAT_CONSTRUCTORS, [])?;
    let family = b.path(path)?;
    let labels = variants.map(|v| match v {
        Nil(s) | Cons(s) => s,
    });
    let ctors = b.constructors(family, labels)?;
    let rec = b.name(family, "rec");
    let [u, m, alpha, n, k, head, tail, ih, motive, t] = [
        "u", "u_1", "α", "n", "k", "head", "tail", "tail_ih", "motive", "t",
    ]
    .map(|s| b.name(NameId(0), s));
    let names = labels.map(|s| b.name(NameId(0), s));
    let level = b.level(Level::Param(u));
    let universe = b.level(Level::Succ(level));
    let result_level = b.level(Level::Param(m));
    let v = [0, 1, 2, 3, 4, 5, 6].map(|i| b.node(Expr::BVar(i)));
    let sort = b.node(Expr::Sort(universe));
    let indexed = b.pi(n, nat.data, sort);
    let ty = b.pi(alpha, sort, indexed);
    let data = b.node(Expr::Const(family, Box::new([level])));
    let intro = ctors.map(|c| b.node(Expr::Const(c, Box::new([level]))));
    let empty = b.apply(data, &[v[0], nat.zero]);
    let mut ctor_types = [b.binder(alpha, sort, empty, Implicit, false); 2];
    let tail_ty = b.apply(data, &[v[2], v[1]]);
    let next = b.apply(nat.succ, &[v[2]]);
    let result = b.apply(data, &[v[3], next]);
    let result = b.pi(tail, tail_ty, result);
    let result = b.pi(head, v[1], result);
    let result = b.pi(k, nat.data, result);
    ctor_types[cons] = b.binder(alpha, sort, result, Implicit, false);

    // motive : (n : Nat) → D α n → Sort m
    let output = b.node(Expr::Sort(result_level));
    let major = b.apply(data, &[v[1], v[0]]);
    let motive_ty = b.pi(t, major, output);
    let motive_ty = b.pi(n, nat.data, motive_ty);
    let mut minors = [ty; 2];
    let empty = b.apply(intro[nil], &[v[nil + 1]]);
    minors[nil] = b.apply(v[nil], &[nat.zero, empty]);
    // k, head, tail, ih : motive k tail ⊢ motive (succ k) (cons α k head tail)
    let hyp = b.apply(v[cons + 3], &[v[2], v[0]]);
    let cell = b.apply(intro[cons], &[v[cons + 5], v[3], v[2], v[1]]);
    let next = b.apply(nat.succ, &[v[3]]);
    let result = b.apply(v[cons + 4], &[next, cell]);
    let result = b.pi(ih, hyp, result);
    let tail_ty = b.apply(data, &[v[cons + 3], v[1]]);
    let result = b.pi(tail, tail_ty, result);
    let result = b.pi(head, v[cons + 2], result);
    minors[cons] = b.pi(k, nat.data, result);
    let result = b.apply(v[4], &[v[1], v[0]]);
    let major = b.apply(data, &[v[4], v[0]]);
    let result = b.pi(t, major, result);
    let mut rec_ty = b.binder(n, nat.data, result, Implicit, false);
    for i in [1, 0] {
        rec_ty = b.pi(names[i], minors[i], rec_ty);
    }
    rec_ty = b.binder(motive, motive_ty, rec_ty, Implicit, false);
    rec_ty = b.binder(alpha, sort, rec_ty, Implicit, false);

    let recurse = b.node(Expr::Const(rec, Box::new([result_level, level])));
    let call = b.apply(recurse, &[v[6], v[5], v[4], v[3], v[2], v[0]]);
    let body = b.apply(v[4 - cons], &[v[2], v[1], v[0], call]);
    let tail_ty = b.apply(data, &[v[5], v[1]]);
    let body = b.binder(tail, tail_ty, body, Default, true);
    let body = b.binder(head, v[4], body, Default, true);
    let mut rhs = [v[1 - nil]; 2];
    rhs[cons] = b.binder(k, nat.data, body, Default, true);
    let rules: [_; 2] = std::array::from_fn(|i| {
        let mut body = rhs[i];
        for j in [1, 0] {
            body = b.binder(names[j], minors[j], body, Default, true);
        }
        body = b.binder(motive, motive_ty, body, Default, true);
        body = b.binder(alpha, sort, body, Default, true);
        Rule {
            ctor: ctors[i],
            num_fields: if i == cons { 3 } else { 0 },
            rhs: body,
        }
    });
    b.group(Signature {
        family,
        rec,
        universes: vec![u],
        num_params: 1,
        num_indices: 1,
        is_rec: true,
        k: false,
        ty,
        ctor_types,
        motive_universe: Some(m),
        rec_ty,
        rules,
    })?;
    if let Some(name) = definition {
        // Eliminate into C k, where C 0 = D α 0 and C (succ _) = α.
        // Thus nil can return itself. The result at succ n reduces to α,
        // without postulating an inhabitant of an arbitrary element type.
        let nat_rec = b.path("Nat.rec")?;
        let higher = b.level(Level::Succ(universe));
        let nat_rec = b.node(Expr::Const(nat_rec, Box::new([higher])));
        let constant = b.binder(k, nat.data, sort, Default, true);
        let target = |b: &mut Builder, depth: usize, index: usize| {
            let empty = b.apply(data, &[v[depth], nat.zero]);
            let ty = b.node(Expr::BVar((depth + 2) as u64));
            let step = b.binder(ih, sort, ty, Default, true);
            let step = b.binder(k, nat.data, step, Default, true);
            b.apply(nat_rec, &[constant, empty, step, v[index]])
        };
        // Parameters in scope: α, n, xs : D α (succ n).
        let result = target(&mut b, 4, 1);
        let major = b.apply(data, &[v[3], v[0]]);
        let motive = b.binder(t, major, result, Default, true);
        let motive = b.binder(k, nat.data, motive, Default, true);
        let mut cases = [b.apply(intro[nil], &[v[2]]); 2];
        let hyp = target(&mut b, 5, 2);
        let step = b.binder(ih, hyp, v[2], Default, true);
        let tail_ty = b.apply(data, &[v[4], v[1]]);
        let step = b.binder(tail, tail_ty, step, Default, true);
        let step = b.binder(head, v[3], step, Default, true);
        cases[cons] = b.binder(k, nat.data, step, Default, true);
        let elim = b.node(Expr::Const(rec, Box::new([universe, level])));
        let length = b.apply(nat.succ, &[v[1]]);
        let mut value = b.apply(elim, &[v[2], motive, cases[0], cases[1], length, v[0]]);
        let length = b.apply(nat.succ, &[v[0]]);
        let input = b.apply(data, &[v[1], length]);
        let mut ty = v[2];
        for (label, domain, info) in [
            (t, input, Default),
            (n, nat.data, length_info),
            (alpha, sort, Implicit),
        ] {
            ty = b.binder(label, domain, ty, info, false);
            value = b.binder(label, domain, value, info, true);
        }
        let name = b.path(name)?;
        b.declare(
            name,
            vec![u],
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )?;
    }
    b.finish(path, definition)
}
