//! Direct mutual recursion. Every family uses the same fixed parameters
//! and sort. Each has its own indices, motive, constructors and eliminator.
//! No projection, K rule or large elimination from Prop is inferred here.
use super::*;

struct Member<'a> {
    decl: &'a Declaration,
    indices: Vec<ExprId>,
    sort: LevelId,
    constructors: &'a [NameId],
    rec: NameId,
}

struct Child {
    position: u64,
    owner: usize,
    indices: Vec<ExprId>,
}

struct Branch<'a> {
    owner: usize,
    ctor: &'a Declaration,
    fields: Vec<ExprId>,
    result: Vec<ExprId>,
    children: Vec<Child>,
}

fn occurrence(
    env: &Pending,
    g: &Group,
    domain: ExprId,
    v: &[NameId],
    p: u64,
    previous: u64,
) -> Option<(usize, Vec<ExprId>)> {
    g.types.iter().enumerate().find_map(|(i, &family)| {
        let Kind::Inductive { num_indices, .. } = env.declarations[&family].kind else {
            return None;
        };
        let head = Family(family, v.to_vec()).apply(vars(p, previous));
        indices(env, domain, head, num_indices).map(|indices| (i, indices))
    })
}

// A recursor is identified by its rules, not by its exported position.
// Validate all memberships before inspecting any field occurrences.
fn members<'a>(
    env: &'a Pending,
    g: &'a Group,
    params: &[ExprId],
    u: &[NameId],
) -> Result<Vec<Member<'a>>> {
    let mut by_family = HashMap::new();
    for &name in &g.recs {
        let Kind::Recursor {
            ref rules,
            k: false,
            is_unsafe: false,
            ..
        } = env.declarations[&name].kind
        else {
            bail!("invalid mutual recursor")
        };
        let first = rules.first().context("missing mutual computation rule")?;
        let Kind::Constructor { induct, .. } = env
            .declarations
            .get(&first.ctor)
            .context("missing mutual constructor")?
            .kind
        else {
            bail!("invalid mutual rule owner")
        };
        ensure!(
            by_family.insert(induct, name).is_none(),
            "duplicate mutual recursor"
        );
    }
    let mut result: Vec<Member<'_>> = Vec::new();
    let mut constructors = Vec::new();
    for &name in &g.types {
        let d = &env.declarations[&name];
        let Kind::Inductive {
            num_params,
            num_indices,
            num_nested: 0,
            is_rec: true,
            is_reflexive: false,
            is_unsafe: false,
            ref all,
            ref ctors,
        } = d.kind
        else {
            bail!("unsupported mutual inductive group")
        };
        ensure!(
            num_params == params.len() as u64
                && num_indices <= 8
                && all == &g.types
                && !ctors.is_empty(),
            "invalid mutual family parameters or members"
        );
        let v = levels(d, u.len())?;
        let (header, tail) = split(env, d.ty, num_params)?;
        ensure!(
            templates(params, u, v, 0, false)
                .iter()
                .zip(header)
                .all(|(expected, id)| expected.matches(env, id)),
            "inconsistent mutual parameters"
        );
        let (indices, tail) = split(env, tail, num_indices)?;
        let Expr::Sort(sort) = *env.expr(tail) else {
            bail!("invalid mutual family sort")
        };
        if let Some(first) = result.first() {
            let rename = u.iter().copied().zip(v.iter().copied()).collect::<Vec<_>>();
            ensure!(
                FieldTemplate::levels_match(env, env, vec![(first.sort, sort)], &rename, 0),
                "inconsistent mutual family sort"
            );
        }
        let rec = by_family.remove(&name).context("missing mutual recursor")?;
        constructors.extend_from_slice(ctors);
        result.push(Member {
            decl: d,
            indices,
            sort,
            constructors: ctors,
            rec,
        });
    }
    ensure!(
        constructors == g.ctors,
        "invalid mutual constructor membership"
    );
    Ok(result)
}

pub(in crate::kernel) fn check(env: &Pending, g: &Group) -> Result<()> {
    ensure!(
        (2..=8).contains(&g.types.len())
            && g.recs.len() == g.types.len()
            && g.ctors.len() <= MAX_CONSTRUCTORS,
        "unsupported mutual inductive group"
    );
    let d = &env.declarations[&g.types[0]];
    let Kind::Inductive { num_params: p, .. } = d.kind else {
        bail!("invalid mutual family")
    };
    ensure!(
        d.level_params.len() <= 8,
        "unsupported mutual universe count"
    );
    let u = levels(d, d.level_params.len())?;
    let (params, _) = split(env, d.ty, p)?;
    let families = members(env, g, &params, u)?;
    let prop = matches!(env.level(families[0].sort), Level::Zero);
    ensure!(
        prop || positive(env, families[0].sort)?,
        "unsupported mutual elimination sort"
    );
    let mut branches = vec![];
    for (owner, family) in families.iter().enumerate() {
        for (i, &name) in family.constructors.iter().enumerate() {
            let ctor = &env.declarations[&name];
            let Kind::Constructor {
                induct,
                index,
                num_params,
                num_fields: n,
                is_unsafe: false,
            } = ctor.kind
            else {
                bail!("invalid mutual constructor")
            };
            let v = levels(ctor, u.len())?;
            let (header, tail) = split(env, ctor.ty, p)?;
            ensure!(
                induct == family.decl.name
                    && index == i as u64
                    && num_params == p
                    && templates(&params, u, v, 0, false)
                        .iter()
                        .zip(header)
                        .all(|(expected, id)| expected.matches(env, id)),
                "invalid mutual constructor parameters or owner"
            );
            let (fields, target) = split(env, tail, n)?;
            let head = Family(induct, v.to_vec()).apply(vars(p, n));
            let result = indices(env, target, head, family.indices.len() as u64)
                .context("invalid mutual constructor result")?;
            let mut children = vec![];
            for (j, &field) in fields.iter().enumerate() {
                let position = j as u64;
                if let Some((owner, indices)) = occurrence(env, g, field, v, p, position) {
                    children.push(Child {
                        position,
                        owner,
                        indices,
                    });
                }
            }
            branches.push(Branch {
                owner,
                ctor,
                fields,
                result,
                children,
            });
        }
    }
    for (i, family) in families.iter().enumerate() {
        let elim = &env.declarations[&family.rec];
        let Kind::Recursor {
            num_params,
            num_indices,
            num_motives,
            num_minors,
            ref rules,
            ref all,
            ..
        } = elim.kind
        else {
            unreachable!()
        };
        ensure!(
            num_params == p
                && num_indices == family.indices.len() as u64
                && num_motives == families.len() as u64
                && num_minors == branches.len() as u64
                && all == &g.types
                && rules.len() == family.constructors.len(),
            "invalid mutual recursor partition"
        );
        let us = levels(elim, u.len() + usize::from(!prop))?;
        let w = &us[us.len() - u.len()..];
        let mut prefix = templates(&params, u, w, 0, true);
        let major = |member: &Member<'_>, extra| {
            let mut binders = templates(&member.indices, &member.decl.level_params, w, extra, true);
            let r = member.indices.len() as u64;
            binders.push(
                Family(member.decl.name, w.to_vec())
                    .apply(vars(p, extra + r))
                    .apply(vars(r, 0)),
            );
            binders
        };
        for (j, member) in families.iter().enumerate() {
            prefix.push(bind(
                &major(member, j as u64),
                if prop { Prop } else { Sort(us[0]) },
                Pi,
            ));
        }
        let total = num_motives + num_minors;
        let mut computation = vec![];
        for (j, b) in branches.iter().enumerate() {
            let extra = num_motives + j as u64;
            let n = b.fields.len() as u64;
            let v = &b.ctor.level_params;
            let mut args = templates(&b.fields, v, w, extra, true);
            let mut calls = vec![];
            for child in &b.children {
                let k = child.position;
                let depth = args.len() as u64;
                let ih = Var(extra - 1 - child.owner as u64 + depth)
                    .apply(shifted(&child.indices, v, w, k, extra, depth - k))
                    .apply([Var(depth - 1 - k)]);
                args.push(ih);
                if b.owner == i {
                    calls.push(
                        Family(families[child.owner].rec, us.to_vec())
                            .apply(vars(p + total, n))
                            .apply(shifted(&child.indices, v, w, k, total, n - k))
                            .apply([Var(n - 1 - k)]),
                    );
                }
            }
            let h = b.children.len() as u64;
            let built = Family(b.ctor.name, w.to_vec())
                .apply(vars(p, extra + n + h))
                .apply(vars(n, h));
            let result = Var(extra - 1 - b.owner as u64 + n + h)
                .apply(shifted(&b.result, v, w, n, extra, h))
                .apply([built]);
            prefix.push(bind(&args, result, Pi));
            if b.owner == i {
                let rhs = Var(num_minors - 1 - j as u64 + n)
                    .apply(vars(n, 0))
                    .apply(calls);
                computation.push((
                    b.ctor.name,
                    n,
                    bind(&templates(&b.fields, v, w, total, true), rhs, Lam),
                ));
            }
        }
        let result = Var(total - i as u64 + num_indices).apply(vars(num_indices + 1, 0));
        let body = bind(&major(family, total), result, Pi);
        ensure!(
            matches_prefix(env, elim.ty, &prefix, false, &body),
            "invalid mutual recursor type or induction hypotheses"
        );
        for ((ctor, n, body), rule) in computation.into_iter().zip(rules) {
            ensure!(
                rule.ctor == ctor
                    && rule.num_fields == n
                    && matches_prefix(env, rule.rhs, &prefix, true, &body),
                "invalid mutual computation rule"
            );
        }
    }
    Ok(())
}

impl Session<'_, '_> {
    // Construct each head once. During these checks even the first head
    // remains inaccessible through ordinary constant lookup.
    pub(in crate::kernel) fn mutual_type(
        &mut self,
        g: &Group,
        name: NameId,
        args: &[i64],
    ) -> Result<i64> {
        let mut heads = vec![];
        let mut bounds = vec![];
        for &n in &g.types {
            let (head, bound) = self.with_owner(n, |s| s.mutual_head(n, args))?;
            heads.push(head);
            bounds.push(bound);
        }
        let mut result = None;
        for (i, &n) in g.types.iter().enumerate() {
            self.with_owner(n, |s| s.mutual_fields(g, i, args, &heads, bounds[i]))?;
            if n == name {
                result = Some(heads[i]);
            }
        }
        let head = result.context("missing mutual family")?;
        for (&n, slot) in g.types.iter().zip(heads) {
            if n != name {
                self.publish_peer(n, args, slot)?;
            }
        }
        Ok(head)
    }

    fn mutual_head(&mut self, n: NameId, args: &[i64]) -> Result<(i64, i64)> {
        let d = &self.env.declarations[&n];
        self.check_identity(d)?;
        let Kind::Inductive {
            num_params: p,
            num_indices: r,
            ..
        } = d.kind
        else {
            unreachable!()
        };
        let (_, body) = split(self.env, d.ty, p)?;
        let (_, tail) = split(self.env, body, r)?;
        let Expr::Sort(sort) = *self.env.expr(tail) else {
            unreachable!()
        };
        let locals = d
            .level_params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .collect();
        let level = if matches!(self.env.level(sort), Level::Zero) {
            -1 // restricted elimination from Prop
        } else {
            self.level(self.env, &locals, &mut HashMap::new(), sort)?
        };
        let ty = self.lower(self.env, d, args, d.ty)?;
        self.validate_telescope(ty, (p + r) as i64, -1, 0)?;
        Ok((self.add(cpu::global(ty, -1))?, level))
    }

    fn mutual_fields(
        &mut self,
        g: &Group,
        i: usize,
        args: &[i64],
        heads: &[i64],
        bound: i64,
    ) -> Result<()> {
        let n = g.types[i];
        let Kind::Inductive {
            num_params: p,
            ref ctors,
            ..
        } = self.env.declarations[&n].kind
        else {
            unreachable!()
        };
        for ctor in ctors {
            let d = &self.env.declarations[ctor];
            let Kind::Constructor { num_fields, .. } = d.kind else {
                unreachable!()
            };
            let (params, tail) = split(self.env, d.ty, p)?;
            let (fields, result) = split(self.env, tail, num_fields)?;
            let mut domains = vec![];
            for id in params {
                domains.push(self.lower(self.env, d, args, id)?);
            }
            // A direct, fully applied family is the only permitted
            // recursive occurrence. Ordinary lowering forbids the
            // whole group in all other fields and inside the indices.
            for (j, id) in fields.into_iter().chain([result]).enumerate() {
                let j = j as u64;
                let term = if let Some((owner, indices)) =
                    occurrence(self.env, g, id, &d.level_params, p, j)
                {
                    if owner != i {
                        self.dependency(g.types[owner])?;
                    }
                    let mut head = heads[owner];
                    for k in (j..j + p).rev() {
                        let arg = self.add(cpu::bound(k as i64))?;
                        head = self.add(cpu::app(head, arg))?;
                    }
                    for index in indices {
                        let arg = self.lower(self.env, d, args, index)?;
                        head = self.add(cpu::app(head, arg))?;
                    }
                    head
                } else {
                    self.lower(self.env, d, args, id)?
                };
                domains.push(term);
            }
            let label = self.labels.len() as i64;
            self.labels.push(self.env.display_name(d.name));
            let mut telescope = self.add(cpu::sort(0))?;
            for domain in domains.into_iter().rev() {
                telescope = self.add(cpu::binder(false, domain, telescope, label))?;
            }
            self.validate_telescope(telescope, p as i64, bound, 0)?;
        }
        Ok(())
    }
}
