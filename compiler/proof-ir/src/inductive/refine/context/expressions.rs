//! Expression queries and checked constructors for writable strategies.
//! An open body never crosses the API. Open a binder with a typed term or
//! abstract an existing local, keeping its identity across nested binders.
use super::*;

impl Refinement {
    pub fn local_count(&self) -> usize {
        self.slots.len()
    }

    /// Unlike hypotheses(), this includes data and type parameters.
    pub fn local_decls(&mut self) -> Result<Vec<(Id, Id)>> {
        let visible = self
            .locals
            .iter()
            .filter_map(|(name, &i)| (!shadowed_name(name)).then_some(i))
            .collect::<Vec<_>>();
        self.local_decls_at(&visible)
    }

    /// Instance slots refer to the original telescope, before shadowed
    /// proofs are filtered out of the list visible to a tactic.
    pub fn local_decls_at(&mut self, indices: &[usize]) -> Result<Vec<(Id, Id)>> {
        self.with_attempt(|a, slots| {
            indices
                .iter()
                .map(|&i| {
                    let &slot = slots.get(i).context("missing local declaration")?;
                    let ty = a.read(a.telescope[i].1, &slots[..i], 0)?;
                    Ok((ty, slot))
                })
                .collect()
        })
    }

    /// The caller resolves the argument in the strategy or call site's
    /// module. Never interpret a runtime string as a declaration path.
    pub fn resolve_expr(
        &mut self,
        terms: &[ProofPath],
        declaration: bool,
    ) -> Result<Result<Id, String>> {
        self.trial(|a, slots| {
            let Some(head) = terms.first() else {
                bail!(Mismatch("expected a proof argument".into()));
            };
            if !declaration {
                if head.arity == 0
                    && let Some(&i) = a.locals.get(&head.text)
                {
                    return Ok(slots[i]);
                }
                if head.arity != 0 || head.text.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                    let term = a.push(Part::Hole(None))?;
                    let ty = a.push(Part::Hole(None))?;
                    let mut rest = terms;
                    a.fill(term, ty, &mut rest, 0, false, 0, slots)?;
                    ensure!(rest.is_empty(), "unexpected proof argument");
                    return a.root(term);
                }
            }
            a.constant_at(&head.text, &[], slots)
        })
    }

    /// Universe witnesses are types in this scope. They select only the
    /// levels of the constant, leaving its term arguments unapplied.
    pub fn mk_const(&mut self, path: &str, types: &[Id]) -> Result<Result<Id, String>> {
        for &ty in types {
            self.check(ty)?;
        }
        self.trial(|a, slots| a.constant_at(path, types, slots))
    }

    pub fn mk_refl_expr(&mut self, term: Id) -> Result<Result<Id, String>> {
        self.check(term)?;
        self.trial(|a, slots| {
            let carrier = a.infer(term, slots, &mut vec![], 0)?;
            let refl = a.constant_at("Eq.refl", &[carrier], slots)?;
            a.applications(refl, &[carrier, term])
        })
    }

    pub fn mk_nat(&mut self, n: i64) -> Result<Result<Id, String>> {
        if n < 0 {
            return Ok(Err("expected a nonnegative natural literal".into()));
        }
        Ok(Ok(self.mk_nat_literal(&n.to_string())?))
    }

    /// Construct a canonical natural without narrowing it to a machine word.
    pub fn mk_nat_literal(&mut self, digits: &str) -> Result<Id> {
        self.with_attempt(|a, _| {
            let id = a.b.nat_literal(digits)?;
            a.push(Part::Leaf(id))
        })
    }

    pub fn const_name(&mut self, term: Id) -> Result<Option<String>> {
        self.check(term)?;
        self.with_attempt(|a, _| {
            let term = a.root(term)?;
            let Part::Leaf(id) = a.parts[term] else {
                return Ok(None);
            };
            let Expr::Const(mut name, _) = a.b.exprs[id.0] else {
                return Ok(None);
            };
            // Diagnostic labels truncate deep module paths. A strategy
            // inspecting a constant must get the entire qualified name.
            let mut path = vec![];
            loop {
                a.tick()?;
                let (parent, component) = match &a.b.names[name.0] {
                    Name::Anonymous => break,
                    Name::Str(parent, s) => (*parent, s.to_string()),
                    Name::Num(parent, i) => (*parent, i.to_string()),
                };
                path.push(component);
                name = parent;
            }
            path.reverse();
            Ok(Some(path.join("::")))
        })
    }

    pub fn as_app(&mut self, term: Id) -> Result<Option<(Id, Id)>> {
        self.check(term)?;
        self.with_attempt(|a, _| a.application(term))
    }

    pub fn infer_type(&mut self, term: Id) -> Result<Result<Id, String>> {
        self.check(term)?;
        self.trial(|a, slots| a.infer(term, slots, &mut vec![], 0))
    }

    pub fn binder_domain(&mut self, term: Id, exists: bool) -> Result<Result<Id, String>> {
        self.check(term)?;
        self.trial(|a, _| Ok(a.binder_parts(term, exists)?.0))
    }

    /// mk_app consumes exactly one binder, including implicit arguments.
    /// Opening a quantifier checks the same domain but returns its body.
    pub fn mk_app(&mut self, f: Id, arg: Id) -> Result<Result<Id, String>> {
        self.checked_application(f, arg, None)
    }

    pub fn instantiate_binder(
        &mut self,
        binder: Id,
        arg: Id,
        exists: bool,
    ) -> Result<Result<Id, String>> {
        let kind = if exists {
            Quantifier::Exists
        } else {
            Quantifier::Forall
        };
        self.checked_application(binder, arg, Some(kind))
    }

    fn checked_application(
        &mut self,
        f: Id,
        arg: Id,
        binder: Option<Quantifier>,
    ) -> Result<Result<Id, String>> {
        self.check(f)?;
        self.check(arg)?;
        // Type inference and read-only conversion only append scratch
        // terms. An application keeps just its two original operands.
        // Discard the reconstructed telescope even after success, so a
        // chain of mk_app calls does not retain every intermediate type.
        let start = self.parts.len();
        self.transaction(|ctx| {
            let (domain, body, actual) = ctx.with_attempt(|a, slots| {
                let ty = if binder.is_some() {
                    f
                } else {
                    a.infer(f, slots, &mut vec![], 0)?
                };
                let (domain, body) =
                    a.binder_parts(ty, binder.is_some_and(Quantifier::is_exists))?;
                let actual = a.infer(arg, slots, &mut vec![], 0)?;
                Ok((domain, body, actual))
            })?;
            if !ctx.is_def_eq_readonly(domain, actual)? {
                bail!(Mismatch("application argument type mismatch".into()));
            }
            ctx.with_attempt(|a, _| {
                if binder.is_some() {
                    a.instantiate(body, arg, 0, 0)
                } else {
                    a.parts.truncate(start);
                    a.push(Part::App(f, arg))
                }
            })
        })
    }

    pub fn abstract_local(
        &mut self,
        local: Id,
        body: Id,
        lambda: bool,
    ) -> Result<Result<Id, String>> {
        self.check(local)?;
        self.check(body)?;
        self.trial(|a, slots| {
            let local = a.root(local)?;
            let Part::Local(i) = a.parts[local] else {
                bail!(Mismatch("expected a local binder".into()));
            };
            let domain = a.read(a.telescope[i].1, &slots[..i], 0)?;
            let var = a.push(Part::Bound(0))?;
            let (_, abstracted) = a.replace(body, local, local, var, 0)?;
            let binder = if lambda {
                Part::Lambda(domain, abstracted)
            } else {
                Part::Quantified(Quantifier::Forall, a.telescope[i].0, domain, abstracted)
            };
            let term = a.push(binder)?;
            // Recheck the body with a fresh bound variable. A later
            // hypothesis about the original local cannot change its type.
            a.infer(term, slots, &mut vec![], 0)?;
            Ok(term)
        })
    }

    pub fn instantiate_mvars(&mut self, term: Id) -> Result<Id> {
        self.check(term)?;
        self.with_attempt(|a, _| a.resolved(term, 0))
    }

    /// Accept a constructed term only at its inferred type. The original
    /// statement and all dependencies are still replayed by the kernel.
    pub fn close_expr(&mut self, term: Id) -> Result<Result<(), String>> {
        if self.hypotheses.iter().any(|&(_, slot)| slot == term) {
            return self.close_local(term);
        }
        self.check(term)?;
        let want = self.target().context("no remaining proof goal")?;
        self.transaction(|ctx| {
            let ty = ctx.with_attempt(|a, slots| a.infer(term, slots, &mut vec![], 0))?;
            if !ctx.is_def_eq(want, ty)? {
                bail!(Mismatch(
                    "expected a local proof or a term of the goal type".into()
                ));
            }
            ctx.with_attempt(|a, _| {
                let (slot, _) = a.goals.pop().context("no remaining proof goal")?;
                a.assign(slot, term)
            })
        })
    }
}

impl Attempt<'_> {
    fn constant_at(&mut self, path: &str, types: &[Id], slots: &[Id]) -> Result<Id> {
        let name = self.global(&path.replace("::", "."))?;
        let count = self
            .b
            .declarations
            .get(&name)
            .context("missing proof declaration")?
            .level_params
            .len();
        if types.len() != count {
            bail!(Mismatch(format!(
                "expected {count} universe witnesses for {path}"
            )));
        }
        let mut levels = Vec::with_capacity(count);
        let decl = &self.b.declarations[&name];
        let first = decl.ty;
        let params = decl.level_params.clone();
        for (&ty, &param) in types.iter().zip(&params) {
            let sort = self.infer(ty, slots, &mut vec![], 0)?;
            let mut u = self.sort_of(sort)?;
            // A declaration over α : Type u (e.g. Set.Mem) takes the
            // predecessor of the sort level of its carrier witness.
            if let Expr::Forall(binder) = &self.b.exprs[first.0]
                && let Expr::Sort(domain) = self.b.exprs[binder.domain.0]
                && self.b.level_parameter(domain) == Some((param, true))
            {
                let Level::Succ(base) = self.b.levels[u.0] else {
                    bail!(Mismatch("expected a Type universe witness".into()))
                };
                u = base;
            }
            levels.push(u);
        }
        self.leaf(Expr::Const(name, levels.into_boxed_slice()))
    }

    fn binder_parts(&mut self, term: Id, exists: bool) -> Result<(Id, Id)> {
        let term = self.root(term)?;
        match self.parts[term] {
            Part::Arrow(domain, body) if !exists => Ok((domain, body)),
            Part::Quantified(k, _, domain, body) if k.is_exists() == exists => Ok((domain, body)),
            _ if exists => bail!(Mismatch("expected an existential binder".into())),
            _ => bail!(Mismatch("expected a function or universal binder".into())),
        }
    }

    fn resolved(&mut self, term: Id, depth: usize) -> Result<Id> {
        ensure!(depth < 96, "proof term depth limit exceeded");
        self.tick()?;
        let term = self.root(term)?;
        let part = self.parts[term];
        let (left, right) = match part {
            Part::App(l, r)
            | Part::Arrow(l, r)
            | Part::Quantified(_, _, l, r)
            | Part::Lambda(l, r) => (l, r),
            _ => return Ok(term),
        };
        let l = self.resolved(left, depth + 1)?;
        let r = self.resolved(right, depth + 1)?;
        if l == left && r == right {
            return Ok(term);
        }
        self.push(match part {
            Part::App(..) => Part::App(l, r),
            Part::Arrow(..) => Part::Arrow(l, r),
            Part::Quantified(k, n, ..) => Part::Quantified(k, n, l, r),
            Part::Lambda(..) => Part::Lambda(l, r),
            _ => unreachable!(),
        })
    }
}

// Infer only first-order terms in the current telescope. The bound stack
// contains domains in their original scopes, before their own binder.
impl Attempt<'_> {
    pub(in crate::inductive::refine) fn infer(
        &mut self,
        term: Id,
        slots: &[Id],
        bound: &mut Vec<Id>,
        depth: usize,
    ) -> Result<Id> {
        ensure!(depth < 64, "proof type inference depth limit exceeded");
        self.tick()?;
        let term = self.root(term)?;
        match self.parts[term] {
            Part::Local(i) => self.read(self.telescope[i].1, &slots[..i], depth),
            Part::Bound(i) => {
                let mut ty = *bound
                    .iter()
                    .rev()
                    .nth(i)
                    .context("out-of-scope bound variable")?;
                for _ in 0..=i {
                    ty = self.under_binder(ty, 0)?;
                }
                Ok(ty)
            }
            Part::Leaf(id) => match &self.b.exprs[id.0] {
                Expr::Nat(_) => self.push(Part::Leaf(self.nat)),
                Expr::Sort(u) => {
                    let level = self.b.level(Level::Succ(*u));
                    self.leaf(Expr::Sort(level))
                }
                Expr::Const(name, levels) => {
                    let decl = self
                        .b
                        .declarations
                        .get(name)
                        .context("unknown expression constant")?;
                    let (ty, params) = (decl.ty, decl.level_params.clone());
                    let levels = levels.clone();
                    ensure!(
                        levels.len() == params.len(),
                        "invalid constant universe arguments"
                    );
                    let start = self.parts.len();
                    let ty = self.read(ty, &[], depth)?;
                    if !params.is_empty() {
                        self.specialize_levels(start, &params, &levels)?;
                    }
                    Ok(ty)
                }
                _ => bail!(Mismatch("cannot infer this expression type".into())),
            },
            Part::App(f, arg) => {
                let ty = self.infer(f, slots, bound, depth + 1)?;
                let (domain, body) = self.binder_parts(ty, false)?;
                // Abstraction can change the type of a subterm. In this
                // case also check each edge under the new binder.
                if !bound.is_empty() {
                    let actual = self.infer(arg, slots, bound, depth + 1)?;
                    if !self.identical(domain, actual)? {
                        bail!(Mismatch("application type mismatch under binder".into()));
                    }
                }
                self.instantiate(body, arg, 0, depth)
            }
            Part::Quantified(_, _, domain, body)
            | Part::Arrow(domain, body)
            | Part::Lambda(domain, body) => {
                let domain_ty = self.infer(domain, slots, bound, depth + 1)?;
                let u = self.sort_of(domain_ty)?;
                bound.push(domain);
                let body_ty = self.infer(body, slots, bound, depth + 1)?;
                bound.pop();
                if matches!(self.parts[term], Part::Lambda(..)) {
                    return self.push(Part::Arrow(domain, body_ty));
                }
                let v = self.sort_of(body_ty)?;
                let level = if matches!(self.parts[term], Part::Quantified(k, ..) if k.is_exists())
                {
                    if v != LevelId(0) {
                        bail!(Mismatch("expected a proposition under Exists".into()));
                    }
                    LevelId(0)
                } else if v == LevelId(0) || u == LevelId(0) || self.same_level(u, v) {
                    v
                } else {
                    self.b.level(Level::IMax(u, v))
                };
                self.leaf(Expr::Sort(level))
            }
            Part::Hole(_) => {
                // A reference constructed by mk_mvar carries the type of its
                // local goal. Ordinary inference holes have no such guarantee.
                for i in (0..self.goals.len()).rev() {
                    self.tick()?;
                    let (goal, ty) = self.goals[i];
                    if goal == term {
                        return Ok(ty);
                    }
                }
                bail!(Mismatch(
                    "cannot infer type of an unresolved argument".into()
                ))
            }
            _ => bail!(Mismatch("cannot infer this proof term's type".into())),
        }
    }

    pub(in crate::inductive::refine) fn sort_of(&mut self, term: Id) -> Result<LevelId> {
        let term = self.root(term)?;
        if let Part::Leaf(id) = self.parts[term]
            && let Expr::Sort(level) = self.b.exprs[id.0]
        {
            return Ok(level);
        }
        bail!(Mismatch("expected a type or proposition".into()))
    }

    // Only the fresh universe references of a closed declaration type need universe
    // substitution. In particular never change the declaration itself.
    fn specialize_levels(
        &mut self,
        start: usize,
        params: &[NameId],
        levels: &[LevelId],
    ) -> Result<()> {
        for i in start..self.parts.len() {
            self.tick()?;
            if let Part::Quantified(Quantifier::ExistsAt(u), n, d, b) = self.parts[i] {
                let u = self.substitute_level(u, params, levels, 0)?;
                self.parts[i] = Part::Quantified(Quantifier::ExistsAt(u), n, d, b);
            }
            let Part::Leaf(id) = self.parts[i] else {
                continue;
            };
            let mut expr = self.b.exprs[id.0].clone();
            let us = match &mut expr {
                Expr::Sort(u) => std::slice::from_mut(u),
                Expr::Const(_, us) => us.as_mut(),
                _ => continue,
            };
            for u in us {
                *u = self.substitute_level(*u, params, levels, 0)?;
            }
            self.parts[i] = Part::Leaf(self.b.node(expr));
        }
        Ok(())
    }

    pub(in crate::inductive::refine) fn substitute_level(
        &mut self,
        level: LevelId,
        params: &[NameId],
        levels: &[LevelId],
        depth: usize,
    ) -> Result<LevelId> {
        ensure!(depth < 64, "universe substitution depth limit exceeded");
        self.tick()?;
        let previous = self.b.levels[level.0].clone();
        let mut subst = |u| self.substitute_level(u, params, levels, depth + 1);
        let value = match previous {
            Level::Param(p) => {
                let i = params
                    .iter()
                    .position(|&x| x == p)
                    .context("unbound constant universe")?;
                return Ok(levels[i]);
            }
            Level::Zero => return Ok(level),
            Level::Succ(u) => Level::Succ(subst(u)?),
            Level::Max(u, v) => Level::Max(subst(u)?, subst(v)?),
            Level::IMax(u, v) => Level::IMax(subst(u)?, subst(v)?),
        };
        // For ordinary functions these compound levels reduce to Type.
        if let Level::Max(u, v) | Level::IMax(u, v) = value
            && self.b.levels[u.0] == self.b.levels[v.0]
        {
            return Ok(u);
        }
        Ok(if value == self.b.levels[level.0] {
            level
        } else {
            self.b.level(value)
        })
    }
}
