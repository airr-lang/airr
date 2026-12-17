//! Strictly positive nesting through lists, optionally a one-field list
//! wrapper and a sum of products. Rebuild the motives and the minor premises
//! in nesting order, independently of recursor names and export order.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Containers {
    params: u64,
    element: LevelId,
    wrapper: Option<NameId>,
    list: NameId,
    payload: Option<NameId>,
}

impl Containers {
    fn list_index(self) -> usize {
        1 + usize::from(self.wrapper.is_some())
    }

    fn count(self) -> usize {
        self.list_index() + 1 + usize::from(self.payload.is_some())
    }

    fn element_index(self) -> usize {
        if self.payload.is_some() {
            self.list_index() + 1
        } else {
            0
        }
    }

    fn head(self, d: &Declaration, w: &[NameId], owner: usize, name: NameId, offset: u64) -> Shape {
        let params = || vars(self.params, offset);
        if owner == 0 {
            return Family(name, w.to_vec()).apply(params());
        }
        let payload = owner == self.element_index();
        let rename = d
            .level_params
            .iter()
            .copied()
            .zip(w.iter().copied())
            .collect();
        let head = Container(
            name,
            if payload { w.to_vec() } else { vec![] },
            self.element,
            rename,
        );
        if payload {
            head.apply(params())
                .apply([Family(d.name, w.to_vec()).apply(params())])
        } else {
            head.apply([self.major(d, w, self.element_index(), offset)])
        }
    }

    fn major(self, d: &Declaration, w: &[NameId], owner: usize, offset: u64) -> Shape {
        let family = if owner == 0 {
            d.name
        } else if owner == self.list_index() {
            self.list
        } else if owner == self.element_index() {
            self.payload.unwrap()
        } else {
            self.wrapper.unwrap()
        };
        self.head(d, w, owner, family, offset)
    }

    pub(super) fn target(
        self,
        env: &Pending,
        d: &Declaration,
        w: &[NameId],
        domain: ExprId,
        offset: u64,
    ) -> Option<usize> {
        (0..self.count()).find(|&owner| self.major(d, w, owner, offset).matches(env, domain))
    }
}

impl Session<'_, '_> {
    // All auxiliary motives use the same element universe. The actual
    // universe arguments and parameter count belong to the container,
    // not to the recursive family or the eliminator's result sort.
    pub(in crate::kernel) fn nested_arguments(
        &mut self,
        family: NameId,
        ctor: NameId,
        args: &[i64],
    ) -> Result<(u64, Vec<i64>)> {
        let c = self
            .records
            .get(&family)
            .and_then(|s| s.containers)
            .context("missing nested schema")?;
        let d = &self.env.declarations[&family];
        let Kind::Constructor {
            induct, num_params, ..
        } = self.env.declarations[&ctor].kind
        else {
            bail!("invalid auxiliary constructor")
        };
        let locals = d
            .level_params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        let level = self.level(self.env, &locals, &mut HashMap::new(), c.element)?;
        let mut us = if Some(induct) == c.payload {
            args.to_vec()
        } else {
            vec![]
        };
        us.push(level);
        Ok((num_params, us))
    }
}

enum Fields {
    Original(Vec<ExprId>),
    // A validated auxiliary field is either a motive's major type or
    // a fixed family parameter. No arbitrary type receives an IH.
    Auxiliary(Vec<Slot>),
}

enum Slot {
    Target(usize),
    Parameter(u64),
}

struct Branch {
    owner: usize,
    ctor: NameId,
    fields: Fields,
    children: Vec<(u64, usize)>,
}

impl Branch {
    fn auxiliary(owner: usize, ctor: NameId, slots: Vec<Slot>) -> Self {
        let children = slots
            .iter()
            .enumerate()
            .filter_map(|(i, slot)| match slot {
                Slot::Target(t) => Some((i as u64, *t)),
                Slot::Parameter(_) => None,
            })
            .collect();
        Self {
            owner,
            ctor,
            fields: Fields::Auxiliary(slots),
            children,
        }
    }

    fn domains(
        &self,
        env: &Pending,
        c: Containers,
        d: &Declaration,
        w: &[NameId],
        extra: u64,
    ) -> Vec<Shape> {
        match &self.fields {
            Fields::Original(fields) => templates(
                fields,
                &env.declarations[&self.ctor].level_params,
                w,
                extra,
                true,
            ),
            Fields::Auxiliary(slots) => slots
                .iter()
                .enumerate()
                .map(|(i, slot)| {
                    let offset = extra + i as u64;
                    match slot {
                        Slot::Target(t) => c.major(d, w, *t, offset),
                        Slot::Parameter(index) => Var(offset + index),
                    }
                })
                .collect(),
        }
    }
}

fn auxiliary_branches(env: &Pending, c: Containers, branches: &mut Vec<Branch>) -> Result<()> {
    use Slot::*;
    let list = c.list;
    let lg = env.group(list).context("missing nested list")?;
    list::check(env, lg, false)?;
    let [nil, cons] = lg.ctors[..] else {
        bail!("invalid nested list")
    };
    ensure!(
        matches!(
            env.declarations[&nil].kind,
            Kind::Constructor { num_fields: 0, .. }
        ),
        "invalid nested list order"
    );
    if let Some(array) = c.wrapper {
        let ag = env.group(array).context("missing nested wrapper")?;
        let [mk] = ag.ctors[..] else {
            bail!("unsupported nested wrapper")
        };
        let wrapper = &env.declarations[&array];
        let intro = &env.declarations[&mk];
        let [u] = levels(wrapper, 1)? else {
            unreachable!()
        };
        let [v] = levels(intro, 1)? else {
            unreachable!()
        };
        // Exact type and sole constructor force strict positivity. The ordinary
        // family checker additionally validates the wrapper's eliminator.
        ensure!(
            matches!(
                wrapper.kind,
                Kind::Inductive {
                    num_nested: 0,
                    num_params: 1,
                    num_indices: 0,
                    is_rec: false,
                    ..
                }
            ) && ag.recs.len() == 1
                && bind(&[TypeAt(*u)], TypeAt(*u), Pi).matches(env, wrapper.ty)
                && bind(
                    &[TypeAt(*v), Const(list, *v).apply([Var(0)])],
                    Const(array, *v).apply([Var(1)]),
                    Pi
                )
                .matches(env, intro.ty),
            "invalid strictly positive nested wrapper"
        );
        super::check(env, ag)?;
        branches.push(Branch::auxiliary(1, mk, vec![Target(c.list_index())]));
    }
    let i = c.list_index();
    branches.push(Branch::auxiliary(i, nil, vec![]));
    branches.push(Branch::auxiliary(
        i,
        cons,
        vec![Target(c.element_index()), Target(i)],
    ));
    if let Some(payload) = c.payload {
        // For a sum of products, the last type parameter occurs only as
        // a complete field, never in a function domain or an index.
        let group = env.group(payload).context("missing nested payload")?;
        let ty = &env.declarations[&payload];
        let n = c.params + 1;
        ensure!(
            group.recs.len() == 1
                && group.types == [payload]
                && matches!(ty.kind, Kind::Inductive { num_params, num_indices:0, num_nested:0, is_rec:false, .. } if num_params == n),
            "invalid nested payload family"
        );
        super::check(env, group)?;
        let u = levels(ty, n as usize)?;
        let (params, _) = split(env, ty.ty, n)?;
        ensure!(
            params
                .iter()
                .zip(u)
                .all(|(&id, &level)| TypeAt(level).matches(env, id)),
            "invalid nested payload parameters"
        );
        let mut recursive = false;
        for &ctor in &group.ctors {
            let decl = &env.declarations[&ctor];
            let Kind::Constructor { num_fields, .. } = decl.kind else {
                unreachable!()
            };
            let (_, tail) = split(env, decl.ty, n)?;
            let (fields, _) = split(env, tail, num_fields)?;
            let mut slots = vec![];
            for (j, &field) in fields.iter().enumerate() {
                let Expr::BVar(index) = *env.expr(field) else {
                    bail!("unsupported nested payload field")
                };
                let k = index
                    .checked_sub(j as u64)
                    .filter(|&k| k < n)
                    .context("invalid nested payload field")?;
                slots.push(if k == 0 {
                    recursive = true;
                    Target(0)
                } else {
                    Parameter(k - 1)
                });
            }
            branches.push(Branch::auxiliary(c.element_index(), ctor, slots));
        }
        ensure!(recursive, "missing recursive payload field");
    }
    Ok(())
}

pub(super) fn check(env: &Pending, g: &Group) -> Result<Structure> {
    let [family] = g.types.as_slice() else {
        bail!("unsupported nested inductive group")
    };
    let d = &env.declarations[family];
    let Kind::Inductive {
        num_params: p,
        num_indices: 0,
        num_nested,
        is_rec: true,
        is_reflexive: false,
        is_unsafe: false,
        ref all,
        ref ctors,
    } = d.kind
    else {
        bail!("unsupported nested inductive family")
    };
    let arity = d.level_params.len();
    ensure!(
        all == &g.types
            && ctors == &g.ctors
            && (1..=MAX_CONSTRUCTORS).contains(&ctors.len())
            && arity <= 8
            && (1..=3).contains(&num_nested)
            && g.recs.len() == num_nested as usize + 1,
        "unsupported nested inductive family"
    );
    let u = levels(d, arity)?;
    let (params, tail) = split(env, d.ty, p)?;
    let Expr::Sort(l) = *env.expr(tail) else {
        bail!("invalid nested family type")
    };
    let Level::Succ(element) = *env.level(l) else {
        bail!("unsupported nested family universe")
    };
    let mut owners = HashMap::new();
    let (mut list, mut wrapper, mut payload) = (None, None, None);
    for &name in &g.recs {
        let rec = &env.declarations[&name];
        let Kind::Recursor {
            num_indices: 0,
            k: false,
            is_unsafe: false,
            rules,
            ..
        } = &rec.kind
        else {
            bail!("invalid nested recursor")
        };
        let first = rules.first().context("missing nested rule")?.ctor;
        let Kind::Constructor {
            induct, num_params, ..
        } = env
            .declarations
            .get(&first)
            .context("missing nested constructor")?
            .kind
        else {
            bail!("invalid nested constructor")
        };
        ensure!(
            owners.insert(induct, name).is_none(),
            "invalid nested recursor partition"
        );
        if induct != *family {
            let slot = if num_params != 1 {
                &mut payload
            } else if rules.len() == 1 {
                &mut wrapper
            } else {
                &mut list
            };
            ensure!(
                slot.replace(induct).is_none(),
                "invalid nested recursor partition"
            );
        }
    }
    let list = list.context("missing nested list")?;
    let c = Containers {
        params: p,
        element,
        wrapper,
        list,
        payload,
    };
    let recs = std::iter::once(*family)
        .chain(wrapper)
        .chain([list])
        .chain(payload)
        .map(|name| {
            owners
                .get(&name)
                .copied()
                .context("missing nested recursor")
        })
        .collect::<Result<Vec<_>>>()?;
    let m = recs.len() as u64;
    ensure!(
        m == num_nested + 1 && (payload.is_none() || arity == p as usize),
        "invalid nested recursor partition"
    );

    let mut branches = vec![];
    let mut nested = false;
    for (i, &ctor) in ctors.iter().enumerate() {
        let decl = &env.declarations[&ctor];
        let Kind::Constructor {
            induct,
            index,
            num_params,
            num_fields,
            is_unsafe: false,
        } = decl.kind
        else {
            bail!("invalid nested constructor")
        };
        let v = levels(decl, arity)?;
        let (header, tail) = split(env, decl.ty, p)?;
        let (fields, result) = split(env, tail, num_fields)?;
        ensure!(
            induct == *family
                && index == i as u64
                && num_params == p
                && templates(&params, u, v, 0, false)
                    .iter()
                    .zip(header)
                    .all(|(expected, id)| expected.matches(env, id))
                && c.major(d, v, 0, num_fields).matches(env, result),
            "invalid nested constructor type"
        );
        let mut children = vec![];
        for (j, &domain) in fields.iter().enumerate() {
            if let Some(target) = c.target(env, d, v, domain, j as u64) {
                children.push((j as u64, target));
                nested |= target == 1;
            }
        }
        branches.push(Branch {
            owner: 0,
            ctor,
            fields: Fields::Original(fields),
            children,
        });
    }
    ensure!(nested, "missing strictly positive nested field");
    auxiliary_branches(env, c, &mut branches)?;
    let count = branches.len() as u64;
    for (owner, &rec) in recs.iter().enumerate() {
        let elim = &env.declarations[&rec];
        let Kind::Recursor {
            num_params,
            num_motives,
            num_minors,
            rules,
            all,
            ..
        } = &elim.kind
        else {
            unreachable!()
        };
        ensure!(
            *num_params == p && *num_motives == m && *num_minors == count && all == &g.types,
            "invalid nested recursor partition"
        );
        let us = levels(elim, arity + 1)?;
        let w = &us[1..];
        let mut prefix = templates(&params, u, w, 0, true);
        for j in 0..m {
            prefix.push(bind(&[c.major(d, w, j as usize, j)], Sort(us[0]), Pi));
        }
        // Parameters slide under all motives, preceding minors, fields and
        // induction hypotheses. Each hypothesis applies to its own field.
        for (i, b) in branches.iter().enumerate() {
            let extra = m + i as u64;
            let mut args = b.domains(env, c, d, w, extra);
            let n = args.len() as u64;
            for &(j, target) in &b.children {
                let depth = args.len() as u64;
                args.push(Var(extra - 1 - target as u64 + depth).apply([Var(depth - 1 - j)]));
            }
            let offset = extra + args.len() as u64;
            let head = c.head(d, w, b.owner, b.ctor, offset);
            let value = head.apply(vars(n, b.children.len() as u64));
            let result = Var(offset - 1 - b.owner as u64).apply([value]);
            prefix.push(bind(&args, result, Pi));
        }
        let major = bind(
            &[c.major(d, w, owner, m + count)],
            Var(m + count - owner as u64).apply([Var(0)]),
            Pi,
        );
        ensure!(
            matches_prefix(env, elim.ty, &prefix, false, &major),
            "invalid nested recursor type"
        );
        let mut rules = rules.iter();
        for (i, b) in branches
            .iter()
            .enumerate()
            .filter(|(_, b)| b.owner == owner)
        {
            let rule = rules.next().context("missing nested computation rule")?;
            let fields = b.domains(env, c, d, w, m + count);
            let n = fields.len() as u64;
            let calls = b.children.iter().map(|&(j, target)| {
                Family(recs[target], us.to_vec())
                    .apply(vars(p + m + count, n))
                    .apply([Var(n - 1 - j)])
            });
            let result = Var(count - 1 - i as u64 + n).apply(vars(n, 0)).apply(calls);
            let rhs = bind(&fields, result, Lam);
            ensure!(
                rule.ctor == b.ctor
                    && rule.num_fields == n
                    && matches_prefix(env, rule.rhs, &prefix, true, &rhs),
                "invalid nested computation rule"
            );
        }
        ensure!(rules.next().is_none(), "extra nested computation rule");
    }
    Ok(Structure {
        bound: Some(l),
        recovered: 0,
        projection: None,
        index_motive: None,
        containers: Some(c),
    })
}
