//! Derive the eliminator for a first-order inductive from its constructor
//! telescopes. A matched schema is provisional until the session checks
//! every domain and its universe, even when only the family is requested.
use super::{
    shape::{Shape, bind},
    *,
};
use crate::Group;
use Shape::*;
mod field;
pub(super) mod mutual;
mod nested;
pub(super) use field::Field as FieldTemplate;

#[derive(Clone, Copy)]
pub(super) struct Structure {
    pub projection: Option<Projection>,
    bound: Option<LevelId>,
    // Bit j means that field j is itself an index of the result.
    recovered: u32,
    index_motive: Option<ExprId>,
    containers: Option<nested::Containers>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Projection {
    Record,
    // The constructor admits eta. There is no field to project and
    // the recursor keeps its ordinary constructor computation rule.
    Fieldless,
    // Restricted Prop elimination. Only a fully checked instance with
    // exclusively proof fields can receive projection metadata.
    ProofFields,
    Recursive,
}

// The schema is a small tree. Arbitrary domains and universe DAGs are
// traversed iteratively and never copied into this tree.
const MAX_BINDERS: u64 = 32;
const MAX_CONSTRUCTORS: usize = 32;

// Recursor types and every rule have the same parameter, motive and
// minor-premise domains. Walk those binders directly to avoid cloning a
// full schema per constructor. Check every domain at its own position.
fn matches_prefix(
    env: &Pending,
    mut id: ExprId,
    prefix: &[Shape],
    lambda: bool,
    body: &Shape,
) -> bool {
    for domain in prefix {
        let binder = match (lambda, env.expr(id)) {
            (true, Expr::Lam(b)) | (false, Expr::Forall(b)) => b,
            _ => return false,
        };
        if !domain.matches(env, binder.domain) {
            return false;
        }
        id = binder.body;
    }
    body.matches(env, id)
}

fn vars(n: u64, offset: u64) -> impl Iterator<Item = Shape> {
    (offset..offset + n).rev().map(Var)
}

fn split(env: &Pending, mut id: ExprId, n: u64) -> Result<(Vec<ExprId>, ExprId)> {
    ensure!(n <= MAX_BINDERS, "unsupported telescope length");
    let mut domains = vec![];
    for _ in 0..n {
        let Expr::Forall(b) = env.expr(id) else {
            bail!("missing constructor fields or parameters")
        };
        domains.push(b.domain);
        id = b.body;
    }
    Ok((domains, id))
}

fn levels(d: &Declaration, n: usize) -> Result<&[NameId]> {
    let us = d.level_params.as_slice();
    ensure!(
        us.len() == n && us.iter().collect::<HashSet<_>>().len() == n,
        "invalid or duplicate family universes"
    );
    Ok(us)
}

fn templates(
    domains: &[ExprId],
    from: &[NameId],
    to: &[NameId],
    extra: u64,
    erase_marker: bool,
) -> Vec<Shape> {
    domains
        .iter()
        .enumerate()
        .map(|(i, &domain)| {
            Field(FieldTemplate {
                domain,
                previous: i as u64,
                locals: 0,
                lift: 0,
                extra,
                erase_marker,
                rename: from.iter().copied().zip(to.iter().copied()).collect(),
            })
        })
        .collect()
}

// Recursive occurrences must have unchanged parameters.
// All indices are checked as ordinary terms under the actual field binders.
fn indices(env: &Pending, mut id: ExprId, expected: Shape, count: u64) -> Option<Vec<ExprId>> {
    let mut args = vec![];
    for _ in 0..count {
        let Expr::App(f, x) = *env.expr(id) else {
            return None;
        };
        args.push(x);
        id = f;
    }
    args.reverse();
    expected.matches(env, id).then_some(args)
}

fn shifted(
    ids: &[ExprId],
    from: &[NameId],
    to: &[NameId],
    previous: u64,
    extra: u64,
    lift: u64,
) -> Vec<Shape> {
    ids.iter()
        .map(|&domain| {
            Field(FieldTemplate {
                domain,
                previous,
                locals: 0,
                extra,
                lift,
                erase_marker: false,
                rename: from.iter().copied().zip(to.iter().copied()).collect(),
            })
        })
        .collect()
}

// Only skip Pi binders on the way to a recursive result. The domains
// and the index expressions are checked without access to the recursive
// placeholder, so any negative or hidden occurrence is rejected.
fn recursive_result(
    env: &Pending,
    mut id: ExprId,
    family: NameId,
    levels: &[NameId],
    params: u64,
    previous: u64,
    count: u64,
) -> Option<(Vec<ExprId>, Vec<ExprId>)> {
    let mut domains = vec![];
    while let Expr::Forall(binder) = env.expr(id) {
        if domains.len() as u64 == MAX_BINDERS {
            return None;
        }
        domains.push(binder.domain);
        id = binder.body;
    }
    let head = Family(family, levels.to_vec()).apply(vars(params, previous + domains.len() as u64));
    Some((domains, indices(env, id, head, count)?))
}

fn positive(env: &Pending, level: LevelId) -> Result<bool> {
    let mut todo = vec![level];
    let mut seen = HashSet::new();
    while let Some(id) = todo.pop() {
        if !seen.insert(id) {
            continue;
        }
        ensure!(seen.len() <= TERM_LIMIT, "universe node limit exceeded");
        match env.level(id) {
            Level::Succ(_) => return Ok(true),
            Level::Max(a, b) => todo.extend([*a, *b]),
            Level::IMax(_, b) => todo.push(*b),
            _ => (),
        }
    }
    Ok(false)
}

pub(super) fn check(env: &Pending, g: &Group) -> Result<Structure> {
    if g.recs.len() > 1 {
        return nested::check(env, g);
    }
    let ([family], [rec]) = (g.types.as_slice(), g.recs.as_slice()) else {
        bail!("unsupported inductive group")
    };
    let ty = &env.declarations[family];
    let elim = &env.declarations[rec];
    let Kind::Inductive {
        num_params: p,
        num_indices: r,
        num_nested: 0,
        is_rec,
        is_reflexive,
        is_unsafe: false,
        all,
        ctors,
    } = &ty.kind
    else {
        bail!("unsupported recursive or indexed family")
    };
    let (p, r) = (*p, *r);
    ensure!(r <= 8, "unsupported index count");
    ensure!(
        all == &g.types && ctors == &g.ctors,
        "invalid structure members"
    );
    let branches = ctors.len() as u64;
    ensure!(
        ctors.len() <= MAX_CONSTRUCTORS,
        "unsupported constructor count"
    );
    let (params, tail) = split(env, ty.ty, p)?;
    let arity = ty.level_params.len();
    ensure!(arity <= 8, "unsupported family universe count");
    let u = levels(ty, arity)?;
    // A predicate may end in an application of a relation definition.
    // Use the motive only as a candidate for the missing binders. Before
    // admitting the family, compare the entire type with this telescope.
    let (index_types, result, index_motive) = if r > 0
        && matches!(env.expr(tail), Expr::App(..) | Expr::Const(..))
        && elim.level_params.len() == arity
    {
        let (_, motive) = split(env, elim.ty, p)?;
        let Expr::Forall(b) = env.expr(motive) else {
            bail!("missing relation motive")
        };
        let (domains, _) = split(env, b.domain, r)?;
        (domains, LevelId(0), Some(b.domain))
    } else {
        let (domains, tail) = split(env, tail, r)?;
        let Expr::Sort(result) = *env.expr(tail) else {
            bail!("invalid structure family type")
        };
        (domains, result, None)
    };
    let prop = matches!(env.level(result), Level::Zero);
    let restricted = prop && elim.level_params.len() == arity;
    let us = levels(elim, arity + usize::from(!restricted))?;
    let (motive_sort, w) = if restricted {
        (Prop, us)
    } else {
        (Sort(us[0]), &us[1..])
    };
    let Kind::Recursor {
        num_params,
        num_indices,
        num_motives: 1,
        num_minors,
        k,
        is_unsafe: false,
        all,
        rules,
    } = &elim.kind
    else {
        bail!("invalid structure recursor")
    };
    ensure!(
        *num_params == p
            && *num_indices == r
            && *num_minors == branches
            && all == &g.types
            && rules.len() == ctors.len(),
        "invalid structure recursor rule"
    );
    let family_at = |extra| Family(*family, w.to_vec()).apply(vars(p, extra));
    let mut prefix = templates(&params, u, w, 0, true);
    let index_binders = |extra| {
        let source = if index_motive.is_some() { w } else { u };
        let mut binders = templates(&index_types, source, w, extra, true);
        binders.push(family_at(extra + r).apply(vars(r, 0)));
        binders
    };
    prefix.push(bind(&index_binders(0), motive_sort, Pi));
    let mut rhs_fields = vec![];
    let mut has_recursive_field = false;
    let mut has_recursive_function = false;
    let mut recovered = 0u32;
    for (i, (&name, rule)) in ctors.iter().zip(rules).enumerate() {
        let ctor = &env.declarations[&name];
        let Kind::Constructor {
            induct,
            index,
            num_params,
            num_fields: n,
            is_unsafe: false,
        } = ctor.kind
        else {
            bail!("invalid structure constructor")
        };
        ensure!(
            induct == *family && index == i as u64 && num_params == p,
            "invalid structure constructor metadata"
        );
        ensure!(
            rule.ctor == name && rule.num_fields == n,
            "invalid structure recursor rule"
        );
        let v = levels(ctor, arity)?;
        let (header, tail) = split(env, ctor.ty, p)?;
        ensure!(
            templates(&params, u, v, 0, false)
                .iter()
                .zip(header)
                .all(|(expected, id)| expected.matches(env, id)),
            "invalid structure family type or constructor parameters"
        );
        let (fields, target) = split(env, tail, n)?;
        let occurrence = |domain, j| {
            indices(
                env,
                domain,
                Family(*family, v.to_vec()).apply(vars(p, j)),
                r,
            )
        };
        let target =
            occurrence(target, n).context("invalid structure fields or constructor result")?;
        // For singleton elimination from Prop the data fields must be
        // recovered literally from the indices. Every other field is
        // checked at Sort 0 below. A function of an index is insufficient.
        if prop && !restricted && branches == 1 {
            for &index in &target {
                if let Expr::BVar(k) = *env.expr(index)
                    && k < n
                {
                    recovered |= 1 << (n - 1 - k);
                }
            }
        }
        let extra = i as u64 + 1;
        let direct = fields
            .iter()
            .enumerate()
            .filter_map(|(j, &domain)| {
                let j = j as u64;
                recursive_result(env, domain, *family, v, p, j, r)
                    .map(|(domains, indices)| (j, domains, indices))
            })
            .collect::<Vec<_>>();
        has_recursive_field |= !direct.is_empty();
        let mut args = templates(&fields, v, w, extra, true);
        let mut calls = vec![];
        for (h, (j, domains, indices)) in direct.iter().enumerate() {
            let arity = domains.len() as u64;
            has_recursive_function |= arity != 0;
            // The IH quantifies over the arguments of the field. Its
            // computation rule abstracts those arguments in the same order.
            let abstract_call =
                |head: Shape,
                 offset: u64,
                 extra: u64,
                 binder: fn(Box<Shape>, Box<Shape>) -> Shape| {
                    let copy = |domain, locals| {
                        Field(FieldTemplate {
                            domain,
                            previous: *j,
                            locals,
                            extra,
                            lift: offset - j,
                            erase_marker: false,
                            rename: v.iter().copied().zip(w.iter().copied()).collect(),
                        })
                    };
                    let telescope = domains
                        .iter()
                        .enumerate()
                        .map(|(k, &x)| copy(x, k as u64))
                        .collect::<Vec<_>>();
                    let value = Var(offset + arity - 1 - j).apply(vars(arity, 0));
                    let body = head
                        .apply(indices.iter().map(|&x| copy(x, arity)))
                        .apply([value]);
                    bind(&telescope, body, binder)
                };
            let offset = n + h as u64;
            args.push(abstract_call(
                Var(offset + arity + i as u64),
                offset,
                extra,
                Pi,
            ));
            let recursor = Family(*rec, us.to_vec()).apply(vars(p + 1 + branches, n + arity));
            calls.push(abstract_call(recursor, n, branches + 1, Lam));
        }
        let ih = direct.len() as u64;
        let constructed = Family(name, w.to_vec())
            .apply(vars(p, n + ih + extra))
            .apply(vars(n, ih));
        let result = Var(n + ih + i as u64)
            .apply(shifted(&target, v, w, n, extra, ih))
            .apply([constructed]);
        prefix.push(bind(&args, result, Pi));
        rhs_fields.push((templates(&fields, v, w, branches + 1, true), calls));
    }
    ensure!(
        *is_rec == has_recursive_field && *is_reflexive == has_recursive_function,
        "invalid family recursion flag or unsupported recursive field"
    );
    let empty = branches == 1 && rhs_fields[0].0.is_empty();
    // Singleton elimination from Prop is valid only for proof fields.
    // The session checks this with level bound zero. An unconstrained
    // Sort u may fall into Prop, so only the empty singleton is allowed.
    ensure!(
        prop || empty || branches == 0 || positive(env, result)?,
        "unsupported structure family type or elimination sort"
    );
    // Lean also marks indexed predicates with a single fieldless
    // constructor. The metadata never grants reduction on a neutral
    // major: only the separately checked equality schema has that rule.
    ensure!(*k == (prop && empty), "invalid structure recursor rule");
    ensure!(
        !prop || restricted || branches <= 1,
        "invalid structure elimination sort"
    );
    let major = bind(
        &index_binders(branches + 1),
        Var(branches + 1 + r).apply(vars(r + 1, 0)),
        Pi,
    );
    ensure!(
        matches_prefix(env, elim.ty, &prefix, false, &major),
        "invalid structure recursor type, fields or elimination sort"
    );
    for (i, ((fields, calls), rule)) in rhs_fields.into_iter().zip(rules).enumerate() {
        let n = rule.num_fields;
        let minor = Var(n + branches - 1 - i as u64)
            .apply(vars(n, 0))
            .apply(calls);
        let rhs = bind(&fields, minor, Lam);
        ensure!(
            matches_prefix(env, rule.rhs, &prefix, true, &rhs),
            "invalid structure computation rule"
        );
    }
    Ok(Structure {
        projection: if r != 0 || branches != 1 {
            None
        } else if restricted {
            (!*is_rec && !empty).then_some(Projection::ProofFields)
        } else if empty {
            Some(Projection::Fieldless)
        } else if *is_rec {
            (!prop).then_some(Projection::Recursive)
        } else {
            Some(Projection::Record)
        },
        bound: (!restricted).then_some(result),
        recovered,
        index_motive,
        containers: None,
    })
}

impl Session<'_, '_> {
    pub(super) fn projection(&self, family: NameId) -> Option<Projection> {
        self.records.get(&family)?.projection
    }

    pub(super) fn check_constructors(
        &mut self,
        d: &Declaration,
        args: &[i64],
        schema: Structure,
        ty: i64,
    ) -> Result<Option<i64>> {
        let Kind::Inductive {
            num_params,
            num_indices,
            ctors,
            is_rec,
            ..
        } = &d.kind
        else {
            unreachable!()
        };
        let level = if let Some(result) = schema.bound {
            let locals = d
                .level_params
                .iter()
                .copied()
                .zip(args.iter().copied())
                .collect();
            self.level(self.env, &locals, &mut HashMap::new(), result)?
        } else {
            -1
        };
        if let Some(motive) = schema.index_motive {
            let group = self.env.group(d.name).context("missing relation group")?;
            let elim = &self.env.declarations[&group.recs[0]];
            let (params, _) = split(self.env, d.ty, *num_params)?;
            let (indices, _) = split(self.env, motive, *num_indices)?;
            let mut expected = self.add(cpu::sort(0))?;
            for (decl, domains) in [(elim, indices), (d, params)] {
                for id in domains.into_iter().rev() {
                    let domain = self.lower(self.env, decl, args, id)?;
                    let label = self.labels.len() as i64;
                    self.labels.push(self.env.display_name(decl.name));
                    expected = self.add(cpu::binder(false, domain, expected, label))?;
                }
            }
            // Both sides must type check. This includes the actual arguments
            // of the transparent definition, even when its body ignores one.
            ensure!(
                self.run_cpu(cpu::Request::Compare(ty, expected))?,
                "relation indices or result sort do not match the family"
            );
            self.check_limits()?;
        } else if *num_indices > 0 {
            self.validate_telescope(ty, (*num_params + *num_indices) as i64, -1, 0)?;
        }
        let placeholder = self.add(cpu::global(ty, -1))?;
        let mut record = None;
        for name in ctors {
            let ctor = &self.env.declarations[name];
            let mut domains = vec![];
            let mut body = ctor.ty;
            loop {
                let binder = if let Expr::Forall(b) = self.env.expr(body) {
                    Some(b)
                } else {
                    None
                };
                if binder.is_none() && *num_indices == 0 {
                    break;
                }
                let i = domains.len() as u64;
                let domain = binder.map_or(body, |b| b.domain);
                let label = self.labels.len() as i64;
                self.labels
                    .push(self.env.display_name(binder.map_or(ctor.name, |b| b.name)));
                let term = if let Some(containers) = schema.containers
                    && i >= *num_params
                    && containers
                        .target(self.env, d, &ctor.level_params, domain, i - *num_params)
                        .is_some()
                {
                    // The entire domain matches a positive shape with the
                    // original parameters. Other fields get no placeholder.
                    self.lower_term(self.env, ctor, args, domain, Some(&[(d.name, placeholder)]))?
                } else if schema.containers.is_none()
                    && (*is_rec || binder.is_none())
                    && i >= *num_params
                    && let Some((domains, indices)) = recursive_result(
                        self.env,
                        domain,
                        d.name,
                        &ctor.level_params,
                        *num_params,
                        i - *num_params,
                        *num_indices,
                    )
                {
                    let mut head = placeholder;
                    let arity = domains.len() as i64;
                    for j in (i - *num_params..i).rev() {
                        let arg = self.add(cpu::bound(j as i64 + arity))?;
                        head = self.add(cpu::app(head, arg))?;
                    }
                    for id in indices {
                        let arg = self.lower(self.env, ctor, args, id)?;
                        head = self.add(cpu::app(head, arg))?;
                    }
                    for domain in domains.into_iter().rev() {
                        let arg = self.lower(self.env, ctor, args, domain)?;
                        head = self.add(cpu::binder(false, arg, head, label))?;
                    }
                    head
                } else {
                    self.lower(self.env, ctor, args, domain)?
                };
                domains.push((term, label));
                let Some(b) = binder else { break };
                body = b.body;
            }
            let mut fields = self.add(cpu::sort(0))?;
            for (domain, label) in domains.into_iter().rev() {
                fields = self.add(cpu::binder(false, domain, fields, label))?;
            }
            let proofs =
                self.validate_telescope(fields, *num_params as i64, level, schema.recovered)?;
            if schema.projection.is_some()
                && (schema.projection != Some(Projection::ProofFields) || proofs)
            {
                // Recursive field types already refer to this opaque head.
                // Publish its telescope only after checking every domain.
                self.terms[placeholder as usize] =
                    cpu::record_type(ty, fields, d.name.0 as i64 + 1);
                record = Some(placeholder);
            }
        }
        Ok(record)
    }

    // A data field disallows projection from a restricted Prop. It does
    // not invalidate the declaration. Check the entire remaining telescope
    // even after finding data. All typing and budget failures return Err.
    fn validate_telescope(
        &mut self,
        fields: i64,
        params: i64,
        level: i64,
        recovered: u32,
    ) -> Result<bool> {
        let proofs = self.run_cpu(cpu::Request::Fields(
            fields,
            params,
            level,
            recovered.into(),
        ))?;
        self.check_limits()?;
        Ok(proofs)
    }
}
