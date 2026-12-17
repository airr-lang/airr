use super::*;

#[derive(Clone, Copy)]
pub enum ListConstructor<'a> {
    Nil(&'a str),
    Cons(&'a str),
}

/// Generate D.{u} : Type u → Type u. The source name and variant order
/// are preserved. The sole fixed parameter is bound canonically as α.
pub fn emit_list(path: &str, variants: [ListConstructor<'_>; 2]) -> Result<String> {
    let mut b = Builder::new();
    list(&mut b, path, variants)?;
    b.finish(path, None)
}

pub(super) fn list(b: &mut Builder, path: &str, variants: [ListConstructor<'_>; 2]) -> Result<()> {
    use ListConstructor::*;
    let (nil, cons) = match variants {
        [Nil(_), Cons(_)] => (0, 1),
        [Cons(_), Nil(_)] => (1, 0),
        _ => anyhow::bail!("expected an empty constructor and a head/tail constructor"),
    };
    let root = NameId(0);
    let family = b.path(path)?;
    let labels = variants.map(|v| match v {
        Nil(s) | Cons(s) => s,
    });
    let ctors = b.constructors(family, labels)?;
    let rec = b.name(family, "rec");
    let u = b.name(root, "u");
    let motive_universe = b.name(root, "u_1");
    let level = b.level(Level::Param(u));
    let universe = b.level(Level::Succ(level));
    let result_level = b.level(Level::Param(motive_universe));
    let alpha = b.name(root, "α");
    let head = b.name(root, "head");
    let tail = b.name(root, "tail");
    let ih = b.name(root, "tail_ih");
    let motive = b.name(root, "motive");
    let t = b.name(root, "t");
    let minor_names = labels.map(|s| b.name(root, s));
    let v = [0, 1, 2, 3, 4, 5].map(|i| b.node(Expr::BVar(i)));
    let sort = b.node(Expr::Sort(universe));
    let ty = b.pi(alpha, sort, sort);
    let data = b.node(Expr::Const(family, Box::new([level])));
    let intro = ctors.map(|n| b.node(Expr::Const(n, Box::new([level]))));
    // lists[i] refers to the same D α under i more binders.
    let lists = [0, 1, 2, 3, 4].map(|i| b.apply(data, &[v[i]]));
    let mut ctor_types = [b.binder(alpha, sort, lists[0], BinderInfo::Implicit, false); 2];
    let with_tail = b.pi(tail, lists[1], lists[2]);
    let with_head = b.pi(head, v[0], with_tail);
    ctor_types[cons] = b.binder(alpha, sort, with_head, BinderInfo::Implicit, false);

    // Minor premises are in declaration order. The second premise sees
    // both the motive and the first premise in its context.
    let output = b.node(Expr::Sort(result_level));
    let motive_ty = b.pi(t, lists[0], output);
    let mut minors = [ty; 2];
    let empty = b.apply(intro[nil], &[v[nil + 1]]);
    minors[nil] = b.apply(v[nil], &[empty]);
    let hypothesis = b.apply(v[cons + 2], &[v[0]]);
    let cell = b.apply(intro[cons], &[v[cons + 4], v[2], v[1]]);
    let result = b.apply(v[cons + 3], &[cell]);
    let with_ih = b.pi(ih, hypothesis, result);
    let with_tail = b.pi(tail, lists[cons + 2], with_ih);
    minors[cons] = b.pi(head, v[cons + 1], with_tail);
    let result = b.apply(v[3], &[v[0]]);
    let mut rec_ty = b.pi(t, lists[3], result);
    for i in [1, 0] {
        rec_ty = b.pi(minor_names[i], minors[i], rec_ty);
    }
    rec_ty = b.binder(motive, motive_ty, rec_ty, BinderInfo::Implicit, false);
    rec_ty = b.binder(alpha, sort, rec_ty, BinderInfo::Implicit, false);

    // The recursive call consumes the original four arguments and the
    // tail. Only the cons branch receives the head and the recursive result.
    let recurse = b.node(Expr::Const(rec, Box::new([result_level, level])));
    let call = b.apply(recurse, &[v[5], v[4], v[3], v[2], v[0]]);
    let body = b.apply(v[3 - cons], &[v[1], v[0], call]);
    let with_tail = b.binder(tail, lists[4], body, BinderInfo::Default, true);
    let mut rhs = [v[1 - nil]; 2];
    rhs[cons] = b.binder(head, v[3], with_tail, BinderInfo::Default, true);
    let rules = std::array::from_fn(|i| {
        let mut body = rhs[i];
        for j in [1, 0] {
            body = b.binder(minor_names[j], minors[j], body, BinderInfo::Default, true);
        }
        body = b.binder(motive, motive_ty, body, BinderInfo::Default, true);
        body = b.binder(alpha, sort, body, BinderInfo::Default, true);
        Rule {
            ctor: ctors[i],
            num_fields: if i == cons { 2 } else { 0 },
            rhs: body,
        }
    });
    b.group(Signature {
        family,
        rec,
        universes: vec![u],
        num_params: 1,
        num_indices: 0,
        is_rec: true,
        k: false,
        ty,
        ctor_types,
        motive_universe: Some(motive_universe),
        rec_ty,
        rules,
    })
}
