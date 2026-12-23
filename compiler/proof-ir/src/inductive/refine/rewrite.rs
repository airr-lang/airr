//! Equality rewriting uses Eq.rec. Equivalences use their two implications
//! directly, without turning an Iff into an equality of propositions.
use super::*;
mod iff;
mod permutation;

pub(super) enum Rewrite<'a> {
    Simplify,
    Rule(&'a [ProofPath]),
    Term { proof: Id, ty: Option<Id> },
}

#[derive(Clone, Copy, Default)]
struct Place {
    hypothesis: bool,
    occ: Option<usize>,
    simplify: bool,
}

pub(super) struct Target {
    term: Id,
    reverse: bool,
    place: Place,
    // Polymorphic rules can be matched before the constants' universe
    // arguments are known. Remember the selected node for transport.
    selected: std::cell::Cell<Option<usize>>,
}

// An unused simplification rule is allowed. A poorly typed rule still fails.
#[derive(Debug)]
struct Miss;
impl std::fmt::Display for Miss {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("rewrite pattern not found")
    }
}
impl std::error::Error for Miss {}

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
        self.template_equality(ty, &[])
    }

    fn template_equality(
        &mut self,
        ty: Id,
        constants: &[(Id, ExprId)],
    ) -> Result<Option<Equality>> {
        let Some((f, rhs)) = self.application(ty)? else {
            return Ok(None);
        };
        let Some((predicate, lhs)) = self.application(f)? else {
            return Ok(None);
        };
        let Some((eq, carrier)) = self.application(predicate)? else {
            return Ok(None);
        };
        if let Some(id) = self.template_leaf(eq, constants)?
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
        self.replace_at(x, from, to, z, depth, &mut None)
    }

    fn replace_at(
        &mut self,
        x: Id,
        from: Id,
        to: Id,
        z: Id,
        depth: usize,
        position: &mut Option<usize>,
    ) -> Result<(Id, Id)> {
        ensure!(depth < 64, "proof rewrite depth limit exceeded");
        let selected = match position {
            Some(0) => return Ok((x, x)),
            Some(n) => {
                *n -= 1;
                *n == 0
            }
            None => true,
        };
        if selected && self.same_term(x, from, true)? {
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
        let (g, m) = self.replace_at(f, from, to, z, depth + 1, position)?;
        let z = if !matches!(part, Part::App(..))
            && let Part::Bound(i) = self.parts[z]
        {
            self.push(Part::Bound(i + 1))?
        } else {
            z
        };
        let (y, n) = self.replace_at(arg, from, to, z, depth + 1, position)?;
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

    fn transport(&mut self, target: Target, h: Id, eq: Equality) -> Result<Option<(Id, Id, Id)>> {
        let want = target.term;
        let (from, to) = if target.reverse {
            (eq.rhs, eq.lhs)
        } else {
            (eq.lhs, eq.rhs)
        };
        let z = self.push(Part::Bound(1))?;
        let (changed, context) =
            self.replace_at(want, from, to, z, 0, &mut target.selected.get())?;
        if context == want {
            return Ok(None);
        }
        let next = self.push(Part::Hole(None))?;
        let var = self.leaf(Expr::BVar(0))?;
        let evidence = self.applications(eq.predicate, &[eq.lhs, var])?;
        // A goal needs a proof of the old proposition from the new one.
        // A hypothesis supplies the old proof and needs the opposite map.
        let direct = target.reverse != target.place.hypothesis;
        let (body, minor) = if direct {
            (context, next)
        } else {
            let base = if target.place.hypothesis {
                changed
            } else {
                want
            };
            let arrow = self.push(Part::Arrow(context, base))?;
            let id = self.push(Part::Lambda(base, var))?;
            (arrow, id)
        };
        let inner = self.push(Part::Lambda(evidence, body))?;
        let motive = self.push(Part::Lambda(eq.carrier, inner))?;
        let rec = self.leaf(Expr::Const(
            self.global("Eq.rec")?,
            Box::new([LevelId(0), eq.level]),
        ))?;
        let mut result = self.applications(rec, &[eq.carrier, eq.lhs, motive, minor, eq.rhs, h])?;
        if !direct {
            result = self.push(Part::App(result, next))?;
        }
        Ok(Some((result, next, changed)))
    }

    pub(super) fn small_integer(&mut self, x: Id) -> Result<Option<i128>> {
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

    // Both spellings occur in Mathlib rewrite rules. Only Nat.add with
    // the literal one on the recursive (right) side has this reduction.
    fn successor_input(&mut self, f: Id, x: Id) -> Result<Option<Id>> {
        if self.is_succ(f)? {
            return Ok(Some(x));
        }
        if let Some((op, n)) = self.application(f)?
            && self.named_leaf(op, "Nat.add")?
            && self.small_literal(x)? == Some(1)
        {
            return Ok(Some(n));
        }
        Ok(None)
    }

    pub(super) fn predecessor_pair(
        &mut self,
        lit: ExprId,
        f: Id,
        x: Id,
    ) -> Result<Option<(Id, Id)>> {
        let Expr::Nat(n) = &self.b.exprs[lit.0] else {
            return Ok(None);
        };
        let Some(n) = n.parse::<u64>().ok().and_then(|n| n.checked_sub(1)) else {
            return Ok(None);
        };
        let Some(arg) = self.successor_input(f, x)? else {
            return Ok(None);
        };
        Ok(Some((arg, self.leaf(Expr::Nat(n.to_string().into()))?)))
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
        let Some(x) = self.successor_input(f, x)? else {
            return Ok(None);
        };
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

    // Expose just one constructor. A recursive call on the unknown tail
    // stays visible, so the induction hypothesis can rewrite it. Every
    // reduction here is definitional and is rechecked by the kernel.
    fn list_step(&mut self, f: Id, arg: Id) -> Result<Option<Id>> {
        let Some((partial, last)) = self.application(f)? else {
            return Ok(None);
        };
        let append = if let Some((op, _)) = self.application(partial)? {
            self.named_leaf(op, "List.append")?
        } else {
            false
        };
        let xs = if append { last } else { arg };
        let Some((head, tail)) = self.application(xs)? else {
            return Ok(None);
        };
        let nil = self.named_leaf(head, "List.nil")?;
        let cons = if !nil
            && let Some((ctor, value)) = self.application(head)?
            && let Some((op, _)) = self.application(ctor)?
            && self.named_leaf(op, "List.cons")?
        {
            Some((ctor, value))
        } else {
            None
        };
        if !nil && cons.is_none() {
            return Ok(None);
        }
        if append {
            return Ok(Some(if let Some((ctor, value)) = cons {
                let rest = self.applications(partial, &[tail, arg])?;
                self.applications(ctor, &[value, rest])?
            } else {
                arg
            }));
        }
        if self.named_leaf(partial, "List.length")? {
            return Ok(Some(if nil {
                self.leaf(Expr::Nat("0".into()))?
            } else {
                let succ = self.leaf(Expr::Const(self.global("Nat.succ")?, Box::new([])))?;
                let len = self.push(Part::App(f, tail))?;
                self.push(Part::App(succ, len))?
            }));
        }
        if let Some((applied, out)) = self.application(partial)?
            && let Some((op, _)) = self.application(applied)?
            && self.named_leaf(op, "List.map")?
            && let Some(id) = self.template_leaf(op, &[])?
            && let Expr::Const(_, levels) = &self.b.exprs[id.0]
            && let [_, u] = levels.as_ref()
        {
            let path = if nil { "List.nil" } else { "List.cons" };
            let u = *u;
            let ctor = self.leaf(Expr::Const(self.global(path)?, Box::new([u])))?;
            return Ok(Some(if let Some((_, x)) = cons {
                let first = self.push(Part::App(last, x))?;
                let rest = self.push(Part::App(f, tail))?;
                self.applications(ctor, &[out, first, rest])?
            } else {
                self.push(Part::App(ctor, out))?
            }));
        }
        Ok(None)
    }

    fn simplify<const DATA: bool>(
        &mut self,
        x: Id,
        depth: usize,
        add_succ_only: bool,
    ) -> Result<Id> {
        ensure!(depth < 64, "proof simplification depth limit exceeded");
        self.tick()?;
        let root = self.root(x)?;
        if !add_succ_only && let Part::Arrow(p, q) = self.parts[root] {
            let lhs = self.simplify::<DATA>(p, depth + 1, false)?;
            let rhs = self.simplify::<DATA>(q, depth + 1, false)?;
            return if lhs == p && rhs == q {
                Ok(x)
            } else {
                self.push(Part::Arrow(lhs, rhs))
            };
        }
        let Some((f, arg)) = self.application(x)? else {
            return Ok(x);
        };
        let g = self.simplify::<DATA>(f, depth + 1, add_succ_only)?;
        let y = self.simplify::<DATA>(arg, depth + 1, add_succ_only)?;
        if DATA
            && !add_succ_only
            && let Some(value) = self.list_step(g, y)?
        {
            return Ok(value);
        }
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

    // A quantified premise or theorem is applied just far enough to expose
    // its relation. The caller retains the conditions that matching did not fill.
    fn rewrite_argument(
        &mut self,
        want: Id,
        rule: Rewrite<'_>,
        slots: &[Id],
        place: Place,
    ) -> Result<Option<(Id, Id, Id)>> {
        let first = self.goals.len();
        let parts = self.parts.len();
        let exprs = self.b.exprs.len();
        let names = self.b.names.len();
        let levels = self.b.levels.len();
        let target = Target {
            term: want,
            reverse: matches!(&rule, Rewrite::Rule([p, ..]) if p.text == ".symm"),
            place,
            selected: Default::default(),
        };
        match self.apply_rewrite(target, rule, slots, first) {
            Ok(Some(step)) => {
                let mut pending = self.goals.split_off(first);
                pending.retain(|&(g, _)| matches!(self.parts[g], Part::Hole(None)));
                self.goals.extend(pending);
                return Ok(Some(step));
            }
            Err(e) if !e.is::<Miss>() => return Err(e),
            _ => (),
        }
        // A skipped rule in a list must leave no arguments or obligations
        // for the next rule. Matching only assigns freshly created holes.
        self.goals.truncate(first);
        self.parts.truncate(parts);
        self.b.exprs.truncate(exprs);
        self.b.names.truncate(names);
        self.b.levels.truncate(levels);
        Ok(None)
    }

    fn apply_rewrite(
        &mut self,
        target: Target,
        rule: Rewrite<'_>,
        slots: &[Id],
        first: usize,
    ) -> Result<Option<(Id, Id, Id)>> {
        let proof = self.push(Part::Hole(None))?;
        let ty = self.push(Part::Hole(None))?;
        let site = ApplicationSite {
            text: "rewrite",
            slot: proof,
            want: ty,
            arity: 0,
            apply: true,
            rewrite: Some(&target),
            depth: 0,
            locals: slots,
        };
        match rule {
            Rewrite::Rule(mut args) => {
                if target.reverse {
                    args = &args[1..];
                }
                let head = args.first().context("missing rewrite argument")?;
                let site = ApplicationSite {
                    text: &head.text,
                    arity: head.arity,
                    ..site
                };
                self.fill_term(site, &mut args)?;
                ensure!(args.is_empty(), "unexpected rewrite argument");
            }
            Rewrite::Term { proof: term, ty } => {
                let actual = match ty {
                    Some(ty) => ty,
                    None => self.infer(term, slots, &mut vec![], 0)?,
                };
                self.finish_application(site, term, actual, &mut &[][..])?;
            }
            Rewrite::Simplify => unreachable!(),
        }
        let inputs = self.goals[first..].to_vec();
        self.match_rewrite(&target, ty, slots, &inputs, &[])?;
        if let Some(sides) = self.iff_sides(ty)? {
            return self.transport_iff(target, proof, sides);
        }
        let eq = self.equality(ty)?.context("missing rewrite equality")?;
        self.transport(target, proof, eq)
    }

    // Try occurrences from the outside in, left to right. Constants of a
    // polymorphic declaration have known names but may still lack levels.
    pub(super) fn match_rewrite(
        &mut self,
        target: &Target,
        ty: Id,
        slots: &[Id],
        inputs: &[(Id, Id)],
        constants: &[(Id, ExprId)],
    ) -> Result<()> {
        let iff = self.iff_sides(ty)?;
        let [lhs, rhs] = if let Some(sides) = iff {
            sides
        } else if let Some(eq) = self.template_equality(ty, constants)? {
            [eq.lhs, eq.rhs]
        } else {
            bail!(Mismatch(format!(
                "expected equality or equivalence, got {}",
                self.describe(ty)
            )));
        };
        let pattern = if target.reverse { rhs } else { lhs };
        let mut open = false;
        self.visit_proof(pattern, |_, part| {
            open |= matches!(part, Part::Hole(None));
            Ok(())
        })?;
        if target.selected.get().is_some() || (!open && target.place.occ.is_none()) {
            return Ok(());
        }
        // A bare variable would match even the enclosing proposition.
        if self.is_hole(pattern)? {
            bail!(Miss);
        }
        let swap = if target.place.simplify {
            self.swapped_arguments(pattern, if target.reverse { lhs } else { rhs }, constants)?
        } else {
            None
        };
        let mut work = vec![target.term];
        let mut seen = std::collections::HashSet::new();
        let mut remaining = target.place.occ.unwrap_or(1);
        let mut position = 0;
        while let Some(t) = work.pop() {
            self.tick()?;
            let t = self.root(t)?;
            // Count occurrences along paths, including shared subterms.
            if target.place.occ.is_none() && !seen.insert(t) {
                continue;
            }
            position += 1;
            // Never use a sibling goal's metavariable or let a local binder
            // escape into an equality proved outside its scope.
            let matched = if open {
                let mut closed = true;
                self.visit_proof(t, |_, part| {
                    closed &= !matches!(part, Part::Hole(None) | Part::Bound(_));
                    Ok(())
                })?;
                closed
                    && self.match_occurrence(
                        pattern,
                        t,
                        slots,
                        inputs,
                        constants,
                        swap,
                        remaining == 1,
                    )?
            } else {
                self.same_term(pattern, t, true)?
            };
            if matched {
                remaining -= 1;
                if remaining == 0 {
                    if target.place.occ.is_some() {
                        target.selected.set(Some(position));
                    }
                    return Ok(());
                }
            }
            if iff.is_some() {
                // Match exactly the contexts for which transport_iff builds
                // both implications. Arbitrary functions require propext.
                if let Some([l, r]) = self.logic_sides(t, "And")? {
                    work.extend([r, l]);
                } else if let Some(p) = self.negation_input(t)? {
                    work.push(p);
                } else if position == 1
                    && let Some([l, r]) = self.iff_sides(t)?
                {
                    work.extend([r, l]);
                }
                continue;
            }
            match self.parts[t] {
                Part::App(f, x)
                | Part::Arrow(f, x)
                | Part::Lambda(f, x)
                | Part::Quantified(_, _, f, x) => work.extend([x, f]),
                _ => (),
            }
        }
        bail!(Miss)
    }

    // Matching f(x) against a partial application can succeed structurally
    // but give f the wrong domain. Roll back both stages on such a miss.
    fn match_occurrence(
        &mut self,
        pattern: Id,
        t: Id,
        slots: &[Id],
        inputs: &[(Id, Id)],
        constants: &[(Id, ExprId)],
        swap: Option<(Id, Id)>,
        keep: bool,
    ) -> Result<bool> {
        let mut assigned = Vec::new();
        let result = (|| {
            self.unify_tracking(pattern, t, |i| assigned.push(i))?;
            if let Some((x, y)) = swap
                && !self.decreasing_swap(x, y)?
            {
                bail!(Miss);
            }
            for &(arg, domain) in inputs {
                if !self.is_hole(arg)? {
                    let actual = self.infer(arg, slots, &mut vec![], 0)?;
                    self.unify_tracking(domain, actual, |i| assigned.push(i))?;
                }
            }
            for &(hole, expected) in constants {
                let id = self.root(hole)?;
                if matches!(self.parts[id], Part::Hole(None)) {
                    continue;
                }
                if !matches!(self.parts[id], Part::Leaf(e)
                    if matches!((&self.b.exprs[expected.0], &self.b.exprs[e.0]),
                        (Expr::Const(a, _), Expr::Const(b, _)) if a == b))
                {
                    bail!(Miss);
                }
            }
            Ok(())
        })();
        if !keep || result.is_err() {
            for i in assigned {
                self.parts[i] = Part::Hole(None);
            }
        }
        if let Err(e) = result {
            if e.is::<Mismatch>() || e.is::<Miss>() {
                return Ok(false);
            }
            return Err(e);
        }
        Ok(true)
    }

    fn close_identical(&mut self, slot: Id, want: Id) -> Result<bool> {
        if let Some(eq) = self.equality(want)?
            && self.same_term(eq.lhs, eq.rhs, true)?
        {
            self.reflexivity(slot, eq)?;
            return Ok(true);
        }
        // As with equality, this automatic step must not instantiate
        // metavariables shared with another goal.
        if let Some([lhs, rhs]) = self.iff_sides(want)?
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
        let simplified = self.simplify::<false>(want, 0, false)?;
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
            Rewrite::Rule([p]) if p.text == "Nat::add_succ" && p.arity == 0 => {
                return self.simplify_main(slot, want, true);
            }
            _ => self.rewrite_argument(want, rule, slots, Place::default())?,
        };
        let Some((proof, next, changed)) = result else {
            return Ok(false);
        };
        self.assign(slot, proof)?;
        let premises = self.goals.split_off(siblings);
        let progress = self.finish_rewrite(next, want, changed)?;
        self.goals.extend(premises);
        Ok(progress)
    }

    fn simplify_main(&mut self, slot: Id, want: Id, add_succ_only: bool) -> Result<bool> {
        let changed = self.simplify::<true>(want, 0, add_succ_only)?;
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

    // One rw list uses one instantiation per rule. The simplifier can
    // revisit the same list with fresh arguments at other occurrences.
    fn rewrite_pass(
        &mut self,
        mut slot: Id,
        mut want: Id,
        call: &ProofCall,
        slots: &[Id],
        premises: &mut Vec<(Id, Id)>,
    ) -> Result<(Id, Id)> {
        let simp = call.action.text != "rw";
        let mut args = call.arguments.as_slice();
        let siblings = self.goals.len();
        let place = match &call.kind {
            StepKind::Rewrite { at, occ } => Place {
                hypothesis: at.is_some(),
                occ: *occ,
                simplify: simp,
            },
            _ => Place {
                simplify: simp,
                ..Place::default()
            },
        };
        for _ in 0..call.action.arity {
            let (rule, rest) = args.split_at(ProofPath::term_len(args)?);
            args = rest;
            if let [p] = rule
                && p.text == "Nat::add_succ"
                && place.occ.is_none()
            {
                let changed = self.simplify::<false>(want, 0, true)?;
                if want == changed && !simp {
                    bail!(Mismatch(
                        "rewrite pattern not found for Nat::add_succ".into()
                    ));
                }
                want = changed;
                continue;
            }
            let Some((result, next, changed)) =
                self.rewrite_argument(want, Rewrite::Rule(rule), slots, place)?
            else {
                if simp {
                    continue;
                }
                if let Some(n) = place.occ {
                    bail!(Mismatch(format!(
                        "rewrite occurrence {n} not found in {}",
                        self.describe(want)
                    )));
                }
                bail!(Mismatch(format!(
                    "rewrite pattern not found in {}",
                    self.describe(want)
                )));
            };
            if simp && self.identical(want, changed)? {
                self.goals.truncate(siblings);
                continue;
            }
            if place.hypothesis {
                self.assign(next, slot)?;
                slot = result;
            } else {
                self.assign(slot, result)?;
                slot = next;
            }
            premises.extend(self.goals.drain(siblings..).rev());
            want = changed;
            self.active = Some(want);
        }
        ensure!(args.is_empty(), "unexpected rewrite argument");
        if simp {
            want = self.simplify::<false>(want, 0, false)?;
        }
        Ok((slot, want))
    }

    // The continuation takes the new hypothesis. Its argument is produced
    // from the original proof by Eq.rec, even if the body never uses it.
    // Only open that binder after all conditions of the rewrite are proved.
    pub(super) fn rewrite_hypothesis(
        &mut self,
        name: &str,
        call: &ProofCall,
        slots: &[Id],
    ) -> Result<Id> {
        let &i = self
            .locals
            .get(name)
            .ok_or_else(|| Mismatch(format!("unknown hypothesis {name}")))?;
        let ty = self.read(self.telescope[i].1, &slots[..i], 0)?;
        let sort = self.infer(ty, slots, &mut vec![], 0)?;
        if self.sort_of(sort)? != LevelId(0) {
            bail!(Mismatch(format!(
                "rw expects a proof hypothesis, got {name}"
            )));
        }
        let (slot, want) = self.goals.pop().context("no remaining proof goal")?;
        self.active = Some(want);
        let mut premises = Vec::new();
        let (proof, changed) = self.rewrite_pass(slots[i], ty, call, slots, &mut premises)?;
        let continuation = self.push(Part::Hole(None))?;
        let result = self.push(Part::App(continuation, proof))?;
        self.assign(slot, result)?;
        let arrow = self.push(Part::Arrow(changed, want))?;
        self.goals.push((continuation, arrow));
        self.goals.extend(premises.into_iter().rev());
        self.active = None;
        Ok(continuation)
    }

    pub(super) fn rewrite(
        &mut self,
        mut slot: Id,
        mut want: Id,
        call: &ProofCall,
        slots: &[Id],
    ) -> Result<()> {
        let simp = call.action.text != "rw";
        ensure!(
            simp || call.action.arity > 0,
            "rw expects an equality or equivalence"
        );
        let initial = want;
        let mut premises = Vec::new();
        let mut history = Vec::new();
        if simp && call.action.arity > 0 {
            want = self.simplify::<false>(want, 0, true)?;
        }
        'passes: loop {
            let before = want;
            (slot, want) = self.rewrite_pass(slot, want, call, slots, &mut premises)?;
            if self.close_identical(slot, want)? {
                break;
            }
            if call.action.text == "simp" {
                for (i, &local) in slots.iter().enumerate() {
                    if self.shadowed(i) {
                        continue;
                    }
                    let ty = self.read(self.telescope[i].1, &slots[..i], 0)?;
                    if self.identical(want, ty)? {
                        self.assign(slot, local)?;
                        break 'passes;
                    }
                }
            }
            if !simp || call.action.arity == 0 || want == before {
                if simp && want == initial && !matches!(call.kind, StepKind::Simp(_)) {
                    bail!(Mismatch(format!("{} made no progress", call.action.text)));
                }
                self.goals.push((slot, want));
                break;
            }
            history.push(before);
            for &old in &history {
                if self.identical(old, want)? {
                    bail!(Mismatch(format!("{} rewrite cycle", call.action.text)));
                }
            }
            if history.len() >= 64 {
                bail!(Mismatch(format!(
                    "{} exhausted 64 passes",
                    call.action.text
                )));
            }
        }
        // Discharge the rules' conditions in source order before resuming
        // the rewritten goal. Siblings remain below the whole group.
        self.goals.extend(premises.into_iter().rev());
        Ok(())
    }
}
