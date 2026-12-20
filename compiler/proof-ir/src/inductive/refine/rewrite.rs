//! Equality rewriting constructs applications of Eq.rec. The kernel checks
//! both the motive and the continuation against the original statement.
use super::*;

pub(super) enum Rewrite<'a> {
    Simplify,
    Rule(&'a [ProofPath]),
    Conditional(&'a [ProofPath]),
    ConditionalExpr(Id),
    Local { proof: Id, ty: Id },
}

struct Equality {
    predicate: Id, // Eq A
    carrier: Id,
    level: LevelId,
    lhs: Id,
    rhs: Id,
}

impl Attempt<'_> {
    pub(super) fn leaf(&mut self, expr: Expr) -> Result<Id> {
        let id = self.b.node(expr);
        self.push(Part::Leaf(id))
    }

    pub(super) fn applications(&mut self, mut f: Id, args: &[Id]) -> Result<Id> {
        for &arg in args {
            f = self.push(Part::App(f, arg))?;
        }
        Ok(f)
    }

    pub(super) fn application(&mut self, x: Id) -> Result<Option<(Id, Id)>> {
        let x = self.root(x)?;
        Ok(match self.parts[x] {
            Part::App(f, arg) => Some((f, arg)),
            _ => None,
        })
    }

    pub(super) fn is_equality(&mut self, ty: Id) -> Result<bool> {
        Ok(self.equality(ty)?.is_some())
    }

    pub(super) fn sides(&mut self, ty: Id) -> Result<Option<[Id; 2]>> {
        Ok(self.equality(ty)?.map(|eq| [eq.lhs, eq.rhs]))
    }

    pub(super) fn equality_parts(&mut self, ty: Id) -> Result<Option<(Id, Id, Id)>> {
        Ok(self.equality(ty)?.map(|eq| (eq.carrier, eq.lhs, eq.rhs)))
    }

    pub(super) fn close_refl(&mut self, slot: Id, want: Id, value: Id) -> Result<()> {
        let Some(mut eq) = self.equality(want)? else {
            bail!(Mismatch("Eq::refl requires an equality goal".into()));
        };
        // The context has checked both sides against the requested argument.
        eq.lhs = value;
        self.reflexivity(slot, eq)
    }

    fn equality(&mut self, ty: Id) -> Result<Option<Equality>> {
        let Some((f, rhs)) = self.application(ty)? else {
            return Ok(None);
        };
        let Some((predicate, lhs)) = self.application(f)? else {
            return Ok(None);
        };
        let Some((eq, carrier)) = self.application(predicate)? else {
            return Ok(None);
        };
        let eq = self.root(eq)?;
        if let Part::Leaf(id) = self.parts[eq]
            && let Expr::Const(name, levels) = &self.b.exprs[id.0]
            && *name == self.global("Eq")?
            && let [level] = levels.as_ref()
        {
            return Ok(Some(Equality {
                predicate,
                carrier,
                level: *level,
                lhs,
                rhs,
            }));
        }
        Ok(None)
    }

    fn reflexivity(&mut self, slot: Id, eq: Equality) -> Result<()> {
        let refl = self.leaf(Expr::Const(self.global("Eq.refl")?, Box::new([eq.level])))?;
        let result = self.applications(refl, &[eq.carrier, eq.lhs])?;
        self.assign(slot, result)
    }

    // Undo partial assignments before asking the kernel to compare the
    // two terms in the current telescope.
    fn unify_refl(&mut self, lhs: Id, rhs: Id, script: Option<&Script<'_, '_>>) -> Result<()> {
        if let Err(error) = self.try_unify(lhs, rhs) {
            if error.is::<Mismatch>()
                && let Some(script) = script
                && self.convertible(
                    lhs,
                    rhs,
                    script.path,
                    script.statement,
                    script.select.options,
                )?
            {
                return Ok(());
            }
            return Err(error);
        }
        Ok(())
    }

    // Iff.rfl is Iff.intro with the identity proof in both directions.
    // Emit the constructor so the kernel checks both implications without
    // needing a declaration of Iff.rfl in the source environment.
    pub(super) fn fill_iff_rfl(
        &mut self,
        slot: Id,
        want: Id,
        script: Option<&Script<'_, '_>>,
    ) -> Result<()> {
        let iff = self.leaf(Expr::Const(self.global("Iff")?, Box::new([])))?;
        let p = self.push(Part::Hole(None))?;
        let q = self.push(Part::Hole(None))?;
        let actual = self.applications(iff, &[p, q])?;
        self.unify(want, actual)?;
        self.unify_refl(p, q, script)?;
        self.iff_reflexivity(slot, p)
    }

    fn iff_reflexivity(&mut self, slot: Id, p: Id) -> Result<()> {
        let intro = self.leaf(Expr::Const(self.global("Iff.intro")?, Box::new([])))?;
        let h = self.push(Part::Bound(0))?;
        let identity = self.push(Part::Lambda(p, h))?;
        let proof = self.applications(intro, &[p, p, identity, identity])?;
        self.assign(slot, proof)
    }

    pub(super) fn fill_refl(
        &mut self,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        depth: usize,
        locals: &[Id],
        script: Option<&Script<'_, '_>>,
    ) -> Result<()> {
        let Some(eq) = self.equality(want)? else {
            bail!(Mismatch("Eq::refl requires an equality goal".into()));
        };
        let value = self.push(Part::Hole(None))?;
        self.fill(value, eq.carrier, terms, 0, false, depth + 1, locals)?;
        for side in [eq.lhs, eq.rhs] {
            self.unify_refl(side, value, script)?;
        }
        self.reflexivity(slot, Equality { lhs: value, ..eq })
    }

    // Matching must never instantiate a metavariable in a sibling goal.
    pub(super) fn identical(&mut self, a: Id, b: Id) -> Result<bool> {
        self.same_term(a, b, false)
    }

    fn same_term(&mut self, a: Id, b: Id, match_successors: bool) -> Result<bool> {
        let mut work = vec![(a, b)];
        while let Some((a, b)) = work.pop() {
            self.tick()?;
            let (a, b) = (self.root(a)?, self.root(b)?);
            if a == b {
                continue;
            }
            match (self.parts[a], self.parts[b]) {
                (Part::Leaf(a), Part::Leaf(b)) if self.same_leaf(a, b) => (),
                // A rule such as Nat.pow_succ a 1 can rewrite a ^ 2. Keep
                // structural identity for detecting simplifier progress.
                (Part::Leaf(lit), Part::App(f, x)) | (Part::App(f, x), Part::Leaf(lit))
                    if match_successors && self.matches_successor(lit, f, x)? =>
                {
                    continue;
                }
                (Part::Local(i), Part::Local(j)) if i == j => (),
                (Part::Bound(i), Part::Bound(j)) if i == j => (),
                (Part::Quantified(k, _, t, x), Part::Quantified(l, _, u, y)) if k.same_kind(l) => {
                    work.extend([(x, y), (t, u)])
                }
                (Part::App(f, x), Part::App(g, y)) => {
                    if match_successors && let Some(pair) = self.successor_pair(f, x, g, y)? {
                        work.push(pair);
                    } else {
                        work.extend([(f, g), (x, y)]);
                    }
                }
                (Part::Arrow(f, x), Part::Arrow(g, y))
                | (Part::Lambda(f, x), Part::Lambda(g, y)) => work.extend([(f, g), (x, y)]),
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    // Compute G[to] and G[z] together so the motive abstracts exactly the
    // occurrences changed in the goal. The motive variable moves one
    // index further out for each binder, telescope locals stay fixed.
    pub(super) fn replace(
        &mut self,
        x: Id,
        from: Id,
        to: Id,
        z: Id,
        depth: usize,
    ) -> Result<(Id, Id)> {
        ensure!(depth < 64, "proof rewrite depth limit exceeded");
        if self.same_term(x, from, true)? {
            return Ok((to, z));
        }
        let root = self.root(x)?;
        let part = self.parts[root];
        let (f, arg) = match part {
            Part::App(f, arg)
            | Part::Arrow(f, arg)
            | Part::Lambda(f, arg)
            | Part::Quantified(_, _, f, arg) => (f, arg),
            _ => return Ok((x, x)),
        };
        let (g, m) = self.replace(f, from, to, z, depth + 1)?;
        let z = if !matches!(part, Part::App(..))
            && let Part::Bound(i) = self.parts[z]
        {
            self.push(Part::Bound(i + 1))?
        } else {
            z
        };
        let (y, n) = self.replace(arg, from, to, z, depth + 1)?;
        if m == f && n == arg {
            return Ok((x, x));
        }
        let rebuild = |f, arg| match part {
            Part::Arrow(..) => Part::Arrow(f, arg),
            Part::Lambda(..) => Part::Lambda(f, arg),
            Part::Quantified(kind, name, ..) => Part::Quantified(kind, name, f, arg),
            _ => Part::App(f, arg),
        };
        let goal = if matches!(part, Part::App(..)) {
            self.data_app(g, y, depth)?
        } else {
            self.push(rebuild(g, y))?
        };
        Ok((goal, self.push(rebuild(m, n))?))
    }

    fn transport(
        &mut self,
        want: Id,
        h: Id,
        eq: Equality,
        reverse: bool,
    ) -> Result<Option<(Id, Id, Id)>> {
        let (from, to) = if reverse {
            (eq.rhs, eq.lhs)
        } else {
            (eq.lhs, eq.rhs)
        };
        let z = self.push(Part::Bound(1))?;
        let (changed, context) = self.replace(want, from, to, z, 0)?;
        if context == want {
            return Ok(None);
        }
        let next = self.push(Part::Hole(None))?;
        let var = self.leaf(Expr::BVar(0))?;
        let evidence = self.applications(eq.predicate, &[eq.lhs, var])?;
        // Given h : a = b, transport G[a] to G[b] directly for a reverse
        // rewrite. For a forward rewrite transport id : G[a] → G[a]
        // to a function G[b] → G[a], then apply it to the new proof.
        let (body, minor) = if reverse {
            (context, next)
        } else {
            let arrow = self.push(Part::Arrow(context, want))?;
            let id = self.push(Part::Lambda(want, var))?;
            (arrow, id)
        };
        let inner = self.push(Part::Lambda(evidence, body))?;
        let motive = self.push(Part::Lambda(eq.carrier, inner))?;
        let rec = self.leaf(Expr::Const(
            self.global("Eq.rec")?,
            Box::new([LevelId(0), eq.level]),
        ))?;
        let mut result = self.applications(rec, &[eq.carrier, eq.lhs, motive, minor, eq.rhs, h])?;
        if !reverse {
            result = self.push(Part::App(result, next))?;
        }
        Ok(Some((result, next, changed)))
    }

    fn small_integer(&mut self, x: Id) -> Result<Option<i128>> {
        let Some((ctor, value)) = self.application(x)? else {
            return Ok(None);
        };
        let ctor = self.root(ctor)?;
        let Part::Leaf(id) = self.parts[ctor] else {
            return Ok(None);
        };
        let Expr::Const(name, _) = self.b.exprs[id.0] else {
            return Ok(None);
        };
        let Some(n) = self.small_literal(value)?.map(i128::from) else {
            return Ok(None);
        };
        Ok(if self.global("Int.ofNat").ok() == Some(name) {
            Some(n)
        } else if self.global("Int.negOfNat").ok() == Some(name) {
            Some(-n)
        } else if self.global("Int.negSucc").ok() == Some(name) {
            Some(-n - 1)
        } else {
            None
        })
    }

    // Keep the normal form in the same range as Nat literal folding. The
    // kernel checks conversion to the original unbounded integer calculation.
    fn integer_literal(&mut self, n: i128) -> Result<Id> {
        let (ctor, k) = if n < 0 {
            ("Int.negSucc", -(n + 1))
        } else {
            ("Int.ofNat", n)
        };
        let ctor = self.leaf(Expr::Const(self.global(ctor)?, Box::new([])))?;
        let value = self.leaf(Expr::Nat(k.to_string().into()))?;
        self.push(Part::App(ctor, value))
    }

    pub(super) fn zero(&mut self, x: Id) -> Result<bool> {
        let x = self.root(x)?;
        let Part::Leaf(id) = self.parts[x] else {
            return Ok(false);
        };
        Ok(match &self.b.exprs[id.0] {
            Expr::Nat(n) => n.as_ref() == "0",
            Expr::Const(name, _) => *name == self.global("Nat.zero")?,
            _ => false,
        })
    }

    pub(super) fn is_succ(&mut self, f: Id) -> Result<bool> {
        let f = self.root(f)?;
        Ok(
            matches!(self.parts[f], Part::Leaf(id) if matches!(self.b.exprs[id.0], Expr::Const(n,_) if n == self.global("Nat.succ")?)),
        )
    }

    // Nat.add recurses on its right argument. Expose n + 1 as succ n
    // during matching so that an implicit predecessor can be inferred.
    pub(super) fn successor_pair(
        &mut self,
        f: Id,
        x: Id,
        g: Id,
        y: Id,
    ) -> Result<Option<(Id, Id)>> {
        let (f, g) = (self.root(f)?, self.root(g)?);
        let (succ, add, one, pair) = match (self.parts[f], self.parts[g]) {
            (Part::Leaf(_), Part::App(add, n)) => (f, add, y, (x, n)),
            (Part::App(add, n), Part::Leaf(_)) => (g, add, x, (n, y)),
            _ => return Ok(None),
        };
        let add = self.root(add)?;
        if self.is_succ(succ)?
            && self.small_literal(one)? == Some(1)
            && let Part::Leaf(id) = self.parts[add]
            && matches!(self.b.exprs[id.0], Expr::Const(name, _) if name == self.global("Nat.add")?)
        {
            return Ok(Some(pair));
        }
        Ok(None)
    }

    pub(super) fn matches_successor(&mut self, lit: ExprId, f: Id, x: Id) -> Result<bool> {
        let Expr::Nat(n) = &self.b.exprs[lit.0] else {
            return Ok(false);
        };
        let Ok(n) = n.parse::<u64>() else {
            return Ok(false);
        };
        Ok(self.successor_literal(f, x)? == Some(n))
    }

    fn successor_literal(&mut self, f: Id, x: Id) -> Result<Option<u64>> {
        if !self.is_succ(f)? {
            return Ok(None);
        }
        Ok(self.small_literal(x)?.and_then(|n| n.checked_add(1)))
    }

    // Reduce only visible constructor pairs. The kernel checks these
    // definitional equalities against the declarations in the environment.
    fn int_constructor(&mut self, value: Id) -> Result<Option<(bool, Id)>> {
        let Some((ctor, n)) = self.application(value)? else {
            return Ok(None);
        };
        if self.named_leaf(ctor, "Int.ofNat")? {
            Ok(Some((false, n)))
        } else if self.named_leaf(ctor, "Int.negSucc")? {
            Ok(Some((true, n)))
        } else {
            Ok(None)
        }
    }

    fn reduce_int(&mut self, name: NameId, x: Id, y: Id) -> Result<Option<Id>> {
        let add = self.global("Int.add").ok() == Some(name);
        let mul = self.global("Int.mul").ok() == Some(name);
        if !add && !mul {
            return Ok(None);
        }
        let (Some((neg_x, a)), Some((neg_y, b))) =
            (self.int_constructor(x)?, self.int_constructor(y)?)
        else {
            return Ok(None);
        };
        let mut app = |path: &str, args: &[Id]| {
            let f = self.leaf(Expr::Const(self.global(path)?, Box::new([])))?;
            self.applications(f, args)
        };
        let term = if mul {
            let x = if neg_x { app("Nat.succ", &[a])? } else { a };
            let y = if neg_y { app("Nat.succ", &[b])? } else { b };
            let product = app("Nat.mul", &[x, y])?;
            app(
                if neg_x == neg_y {
                    "Int.ofNat"
                } else {
                    "Int.negOfNat"
                },
                &[product],
            )?
        } else if neg_x != neg_y {
            let (m, n) = if neg_x { (b, a) } else { (a, b) };
            let n = app("Nat.succ", &[n])?;
            app("Int.subNatNat", &[m, n])?
        } else {
            let sum = app("Nat.add", &[a, b])?;
            if neg_x {
                let n = app("Nat.succ", &[sum])?;
                app("Int.negSucc", &[n])?
            } else {
                app("Int.ofNat", &[sum])?
            }
        };
        Ok(Some(term))
    }

    fn simplify(&mut self, x: Id, depth: usize, add_succ_only: bool) -> Result<Id> {
        ensure!(depth < 64, "proof simplification depth limit exceeded");
        self.tick()?;
        let root = self.root(x)?;
        if !add_succ_only && let Part::Arrow(p, q) = self.parts[root] {
            let lhs = self.simplify(p, depth + 1, false)?;
            let rhs = self.simplify(q, depth + 1, false)?;
            return if lhs == p && rhs == q {
                Ok(x)
            } else {
                self.push(Part::Arrow(lhs, rhs))
            };
        }
        let Some((f, arg)) = self.application(x)? else {
            return Ok(x);
        };
        let g = self.simplify(f, depth + 1, add_succ_only)?;
        let y = self.simplify(arg, depth + 1, add_succ_only)?;
        let head = self.root(g)?;
        if !add_succ_only
            && let Part::Leaf(id) = self.parts[head]
            && let Expr::Const(name, _) = self.b.exprs[id.0]
            && self.global("Int.negOfNat").ok() == Some(name)
            && let Some(n) = self.small_literal(y)?
        {
            return self.integer_literal(-i128::from(n));
        }
        if !add_succ_only && let Some(value) = self.successor_literal(g, y)? {
            return self.leaf(Expr::Nat(value.to_string().into()));
        }
        if let Some((op, lhs)) = self.application(g)? {
            let op = self.root(op)?;
            if let Part::Leaf(id) = self.parts[op]
                && let Expr::Const(name, _) = self.b.exprs[id.0]
            {
                if !add_succ_only
                    && let Some(a) = self.small_integer(lhs)?
                    && let Some(b) = self.small_integer(y)?
                {
                    let result = if self.global("Int.add").ok() == Some(name) {
                        a.checked_add(b)
                    } else if self.global("Int.mul").ok() == Some(name) {
                        a.checked_mul(b)
                    } else {
                        None
                    };
                    if let Some(n) = result
                        && n.unsigned_abs() <= u128::from(u64::MAX)
                    {
                        return self.integer_literal(n);
                    }
                }
                if !add_succ_only && let Some(term) = self.reduce_int(name, lhs, y)? {
                    return Ok(term);
                }
                if !add_succ_only
                    && let Some(a) = self.small_literal(lhs)?
                    && let Some(b) = self.small_literal(y)?
                {
                    let result = if name == self.global("Nat.add")? {
                        a.checked_add(b)
                    } else if self.global("Nat.sub").ok() == Some(name) {
                        Some(a.saturating_sub(b))
                    } else if name == self.global("Nat.mul")? {
                        a.checked_mul(b)
                    } else if self.global("Nat.div").ok() == Some(name) {
                        // Nat division is total, including at a zero divisor.
                        Some(a.checked_div(b).unwrap_or(0))
                    } else if self.global("Nat.mod").ok() == Some(name) {
                        Some(a.checked_rem(b).unwrap_or(a))
                    } else if self.global("Nat.pow").ok() == Some(name) {
                        u32::try_from(b).ok().and_then(|exp| a.checked_pow(exp))
                    } else {
                        None
                    };
                    if let Some(value) = result {
                        return self.leaf(Expr::Nat(value.to_string().into()));
                    }
                }
                if name == self.global("Nat.add")?
                    && let Some((succ, k)) = self.application(y)?
                    && self.is_succ(succ)?
                {
                    // Addition computes on its second argument. Keep the
                    // inner sum visible so a later rule can use the IH.
                    let sum = self.push(Part::App(g, k))?;
                    return self.push(Part::App(succ, sum));
                }
                if !add_succ_only && self.zero(y)? {
                    if name == self.global("Nat.add")? || self.global("Nat.sub").ok() == Some(name)
                    {
                        return Ok(lhs);
                    }
                    if name == self.global("Nat.mul")? {
                        return Ok(y);
                    }
                }
            }
        }
        if g == f && y == arg {
            Ok(x)
        } else {
            self.push(Part::App(g, y))
        }
    }

    // Both rw and user tactics infer the equality before looking for occurrences.
    fn rewrite_argument(
        &mut self,
        want: Id,
        args: &mut &[ProofPath],
        slots: &[Id],
    ) -> Result<Option<(Id, Id, Id)>> {
        let reverse = args.first().is_some_and(|t| t.text == ".symm");
        if reverse {
            *args = &args[1..];
        }
        let proof = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        self.fill(proof, ty, args, 0, false, 0, slots)?;
        self.rewrite_equality(want, proof, ty, reverse)
    }

    fn rewrite_equality(
        &mut self,
        want: Id,
        proof: Id,
        ty: Id,
        reverse: bool,
    ) -> Result<Option<(Id, Id, Id)>> {
        let Some(eq) = self.equality(ty)? else {
            bail!(Mismatch(format!(
                "expected equality, got {}",
                self.describe(ty)
            )));
        };
        self.transport(want, proof, eq, reverse)
    }

    fn close_identical(&mut self, slot: Id, want: Id) -> Result<bool> {
        if let Some(eq) = self.equality(want)?
            && self.identical(eq.lhs, eq.rhs)?
        {
            self.reflexivity(slot, eq)?;
            return Ok(true);
        }
        // As with equality, this automatic step must not instantiate
        // metavariables shared with another goal.
        if let Some((partial, rhs)) = self.application(want)?
            && let Some((iff, lhs)) = self.application(partial)?
            && self.named_leaf(iff, "Iff")?
            && self.identical(lhs, rhs)?
        {
            self.iff_reflexivity(slot, lhs)?;
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn reflexive_goal(
        &mut self,
        slot: Id,
        want: Id,
        script: &Script<'_, '_>,
    ) -> Result<()> {
        let simplified = self.simplify(want, 0, false)?;
        if self.close_identical(slot, simplified)? {
            return Ok(());
        }
        // After cases, a recursor can compute on the new constructor.
        // Compare the original sides in this branch's telescope without
        // assigning any metavariables shared with the other branches.
        if let Some(eq) = self.equality(want)?
            && self.convertible(
                eq.lhs,
                eq.rhs,
                script.path,
                script.statement,
                script.select.options,
            )?
        {
            return self.reflexivity(slot, eq);
        }
        bail!(Mismatch("rfl requires a reflexive equality".into()))
    }

    // A nonmatching rule is ordinary control flow for a simplifier. A malformed
    // rule is still an error. The caller rolls back unsuccessful probes.
    pub(super) fn rewrite_main(&mut self, rule: Rewrite<'_>, slots: &[Id]) -> Result<bool> {
        let (slot, want) = self.goals.pop().context("no remaining proof goal")?;
        let siblings = self.goals.len();
        let result = match rule {
            Rewrite::Simplify => return self.simplify_main(slot, want, false),
            Rewrite::Rule([p]) | Rewrite::Conditional([p])
                if p.text == "Nat::add_succ" && p.arity == 0 =>
            {
                return self.simplify_main(slot, want, true);
            }
            Rewrite::Conditional(_) | Rewrite::ConditionalExpr(_) => {
                self.conditional_rewrite(want, rule, slots)?
            }
            Rewrite::Rule(mut args) => {
                let result = self.rewrite_argument(want, &mut args, slots)?;
                ensure!(args.is_empty(), "unexpected rewrite argument");
                result
            }
            Rewrite::Local { proof, ty } => self.rewrite_equality(want, proof, ty, false)?,
        };
        let Some((proof, next, changed)) = result else {
            return Ok(false);
        };
        self.assign(slot, proof)?;
        let mut premises = self.goals.split_off(siblings);
        let progress = self.finish_rewrite(next, want, changed)?;
        // Arguments inferred from the matched subterm are assigned already.
        // All remaining conditions must be proved before the continuation.
        premises.retain(|&(g, _)| matches!(self.parts[g], Part::Hole(None)));
        self.goals.extend(premises);
        Ok(progress)
    }

    // Elaborate the rule as an application, then infer data arguments from
    // the first matching occurrence. No assumption is made about its guards.
    fn conditional_rewrite(
        &mut self,
        want: Id,
        rule: Rewrite<'_>,
        slots: &[Id],
    ) -> Result<Option<(Id, Id, Id)>> {
        let first = self.goals.len();
        let proof = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        let mut reverse = false;
        match rule {
            Rewrite::Conditional(mut args) => {
                reverse = args.first().is_some_and(|p| p.text == ".symm");
                if reverse {
                    args = &args[1..];
                }
                self.fill(proof, ty, &mut args, 0, true, 0, slots)?;
                ensure!(args.is_empty(), "unexpected rewrite argument");
            }
            Rewrite::ConditionalExpr(term) => {
                let actual = self.infer(term, slots, &mut vec![], 0)?;
                let site = ApplicationSite {
                    text: "simp",
                    slot: proof,
                    want: ty,
                    arity: 0,
                    apply: true,
                    depth: 0,
                    locals: slots,
                };
                self.finish_application(site, term, actual, &mut &[][..])?;
            }
            _ => unreachable!(),
        }
        let Some(eq) = self.equality(ty)? else {
            bail!(Mismatch("expected a rule concluding in equality".into()))
        };
        let pattern = if reverse { eq.rhs } else { eq.lhs };
        let mut open = false;
        self.visit_proof(pattern, |_, part| {
            open |= matches!(part, Part::Hole(None));
            Ok(())
        })?;
        if open {
            // A rule with a bare metavariable on the left has no usable
            // pattern. Do not instantiate it with an arbitrary proposition.
            if self.is_hole(pattern)? {
                return Ok(None);
            }
            let mut work = vec![want];
            let mut seen = std::collections::HashSet::new();
            loop {
                let Some(t) = work.pop() else { return Ok(None) };
                self.tick()?;
                let t = self.root(t)?;
                if !seen.insert(t) {
                    continue;
                }
                // Never assign a sibling's hole or capture a bound variable.
                let mut closed = true;
                self.visit_proof(t, |_, part| {
                    closed &= !matches!(part, Part::Hole(None) | Part::Bound(_));
                    Ok(())
                })?;
                if closed {
                    match self.try_unify(pattern, t) {
                        Ok(()) => break,
                        Err(e) if e.is::<Mismatch>() => (),
                        Err(e) => return Err(e),
                    }
                }
                match self.parts[t] {
                    Part::App(f, x)
                    | Part::Arrow(f, x)
                    | Part::Lambda(f, x)
                    | Part::Quantified(_, _, f, x) => work.extend([x, f]),
                    _ => (),
                }
            }
            // In particular a higher-order pattern can match a partial
            // application of the wrong type. Check each inferred argument
            // before accepting a rewrite or discharging its guards.
            for i in first..self.goals.len() {
                let (arg, domain) = self.goals[i];
                if !self.is_hole(arg)? {
                    let actual = self.infer(arg, slots, &mut Vec::new(), 0)?;
                    self.unify(domain, actual)?;
                }
            }
        }
        self.transport(want, proof, eq, reverse)
    }

    fn simplify_main(&mut self, slot: Id, want: Id, add_succ_only: bool) -> Result<bool> {
        let changed = self.simplify(want, 0, add_succ_only)?;
        self.finish_rewrite(slot, want, changed)
    }

    fn finish_rewrite(&mut self, next: Id, want: Id, changed: Id) -> Result<bool> {
        if self.close_identical(next, changed)? {
            return Ok(true);
        }
        if self.identical(want, changed)? {
            return Ok(false);
        }
        self.goals.push((next, changed));
        Ok(true)
    }

    pub(super) fn rewrite(
        &mut self,
        mut slot: Id,
        mut want: Id,
        call: &ProofCall,
        slots: &[Id],
    ) -> Result<()> {
        let simp = matches!(call.action.text.as_str(), "simp" | "simp_only");
        ensure!(simp || call.action.arity > 0, "rw expects an equality");
        let mut args = call.arguments.as_slice();
        let initial = want;
        if simp && call.action.arity > 0 {
            want = self.simplify(want, 0, true)?;
        }
        for _ in 0..call.action.arity {
            if args
                .first()
                .is_some_and(|p| p.text == "Nat::add_succ" && p.arity == 0)
            {
                let changed = self.simplify(want, 0, true)?;
                if want == changed && !simp {
                    bail!(Mismatch(
                        "rewrite pattern not found for Nat::add_succ".into()
                    ));
                }
                want = changed;
                args = &args[1..];
                continue;
            }
            let Some((result, next, changed)) = self.rewrite_argument(want, &mut args, slots)?
            else {
                if simp {
                    continue;
                }
                bail!(Mismatch(format!(
                    "rewrite pattern not found in {}",
                    self.describe(want)
                )));
            };
            self.assign(slot, result)?;
            slot = next;
            want = changed;
            self.active = Some(want);
        }
        ensure!(args.is_empty(), "unexpected rewrite argument");
        if simp {
            want = self.simplify(want, 0, false)?;
        }
        if self.close_identical(slot, want)? {
            return Ok(());
        }
        if call.action.text == "simp" {
            for (i, &local) in slots.iter().enumerate() {
                let ty = self.read(self.telescope[i].1, &slots[..i], 0)?;
                if self.identical(want, ty)? {
                    return self.assign(slot, local);
                }
            }
        }
        if simp && want == initial {
            bail!(Mismatch(format!("{} made no progress", call.action.text)));
        }
        self.goals.push((slot, want));
        Ok(())
    }
}
