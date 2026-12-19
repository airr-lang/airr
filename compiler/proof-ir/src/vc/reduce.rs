//! Deterministic sequent reduction shared by proof search and replay.
//! An open branch is a conjunction of signed facts. To close a fork the
//! proof must refute both successors, in order. No solver verdict or
//! user-supplied rewrite is part of these rules.
use super::{linear::Row, *};
mod division;

type Literal = (V, bool);
type Fork = (Vec<Literal>, Vec<Literal>);
#[derive(Clone, Default)]
pub(super) struct Branch {
    todo: Vec<Literal>,
    splits: Vec<Fork>,
    choices: Vec<Literal>,
    universal: Vec<(usize, V)>,
    read_instances: std::collections::BTreeSet<(usize, V)>,
    witnesses: Vec<V>,
    pairs: Vec<(usize, usize)>,
    negative: Option<(usize, V, V, Option<V>)>,
    finite: Option<(usize, V, i128, i128)>,
    denied: std::collections::BTreeSet<V>,
    needed: std::collections::BTreeSet<V>,
    known: std::collections::BTreeSet<V>,
    opposed: bool,
    nested: Vec<(usize, V)>,
    counterexample: Option<(V, V, V)>,
    bools: Vec<Literal>,
    congruence: std::collections::BTreeSet<(V, V)>,
    divisions: std::collections::BTreeSet<V>,
    block_cases: Vec<V>,
    next: usize,
    pub rows: Vec<Row>,
}
pub(super) struct Budget<'a> {
    bindings: &'a [Binding],
    remaining: usize,
}
impl<'a> Budget<'a> {
    pub fn new(vc: &'a Conditions) -> Self {
        Self {
            bindings: &vc.bindings,
            remaining: 200_000,
        }
    }
    fn step(&mut self, depth: usize) -> Result<()> {
        ensure!(
            depth < 96 && self.remaining > 0,
            "VC reduction limit exceeded"
        );
        self.remaining -= 1;
        Ok(())
    }
}

struct Reduce<'a, 'b> {
    budget: &'a mut Budget<'b>,
    choices: &'a [Literal],
    split: Option<V>,
}

// Keep equivalent integer offsets identical underneath reads. Otherwise
// a[i - 1 - 1] and a[i - 2] introduce unrelated atoms, and enclosing
// reads can trigger a quadratic set of unnecessary congruence forks.
fn offset(x: &V, delta: i128) -> Option<V> {
    let (base, n) = match x.node() {
        Add(base, d) | Sub(base, d) => match d.node() {
            Int(n) if matches!(x.node(), Sub(..)) => (base, delta.checked_sub(*n)?),
            Int(n) => (base, delta.checked_add(*n)?),
            _ => (x, delta),
        },
        _ => (x, delta),
    };
    Some(match n {
        0 => base.clone(),
        1.. => base.plus(n),
        _ => base.minus(n.checked_neg()?),
    })
}

impl Reduce<'_, '_> {
    fn choose(&mut self, c: V, a: V, b: V) -> V {
        if a == b {
            return a;
        }
        if let Bool(test) = c.node() {
            return if *test { a } else { b };
        }
        if let Some((_, yes)) = self.choices.iter().find(|(cond, _)| *cond == c) {
            return if *yes { a } else { b };
        }
        if self.split.is_none() {
            self.split = Some(c);
        }
        // This placeholder is discarded when a split is requested.
        a
    }

    fn select(&mut self, a: &V, i: &V, d: usize) -> Result<V> {
        self.budget.step(d)?;
        Ok(match a.node() {
            Write(base, j, v) => match Row::le(i, j, false).and_then(|r| r.difference()) {
                Some(0) => v.clone(),
                Some(_) => self.select(base, i, d + 1)?,
                None => {
                    let other = self.select(base, i, d + 1)?;
                    self.choose(i.eqv(j), v.clone(), other)
                }
            },
            Offset(base, start) => self.select(base, &i.plus(start), d + 1)?,
            Append(base, n, tail) => {
                let left = self.select(base, i, d + 1)?;
                let right = self.select(tail, &i.minus(n), d + 1)?;
                self.choose(i.lt(n), left, right)
            }
            Sum(x, y) => self.select(x, i, d + 1)?.plus(self.select(y, i, d + 1)?),
            Transfer(b, x, y) => {
                let old = self.select(b, i, d + 1)?;
                let dec = self.choose(i.eqv(x), 1.into(), 0.into());
                let inc = self.choose(i.eqv(y), 1.into(), 0.into());
                old.minus(dec).plus(inc)
            }
            _ => a.read(i),
        })
    }

    // Simultaneous substitution stops at binders and definitions. The
    // replacement itself is never rewritten by the other substitution.
    fn expr(&mut self, x: &V, subst: &[(usize, &V)], d: usize) -> Result<V> {
        self.budget.step(d)?;
        let mut sub = |v: &V| self.expr(v, subst, d + 1);
        Ok(match x.node() {
            Var(i, _) => {
                if let Some((_, y)) = subst.iter().rev().find(|(k, _)| k == i) {
                    (*y).clone()
                } else if let Some(Binding { value: Some(v), .. }) = self.budget.bindings.get(*i) {
                    self.expr(v, &[], d + 1)?
                } else {
                    x.clone()
                }
            }
            Int(_) | Bool(_) => x.clone(),
            All(_, _) if subst.is_empty() => x.clone(),
            All(..) => bail!("nested VC quantifier"),
            Not(a) => sub(a)?.not(),
            Add(a, b) | Sub(a, b) => {
                let add = matches!(x.node(), Add(..));
                let (x, y) = (sub(a)?, sub(b)?);
                match (x.node(), y.node()) {
                    (Sub(base, d), _) if add && *d == y => base.clone(),
                    (Add(base, d), _) if !add && *d == y => base.clone(),
                    (_, Int(d))
                        if let Some(delta) = if add { Some(*d) } else { d.checked_neg() }
                            && let Some(v) = offset(&x, delta) =>
                    {
                        v
                    }
                    _ if add => x.plus(y),
                    _ => x.minus(y),
                }
            }
            Mul(a, b) => division::product(sub(a)?, sub(b)?),
            DivPos(x, width) => V::new(DivPos(sub(x)?, *width)),
            Div(x, y) => V::new(Div(sub(x)?, sub(y)?)),
            Lt(a, b) => sub(a)?.lt(sub(b)?),
            Le(a, b) => sub(a)?.le(sub(b)?),
            Eq(a, b) => {
                let (x, y) = (sub(a)?, sub(b)?);
                if x == y || division::equal_residues(&x, &y) {
                    V::boolean(true)
                } else {
                    x.eqv(y)
                }
            }
            And(a, b) => sub(a)?.and(sub(b)?),
            Or(a, b) => sub(a)?.or(sub(b)?),
            Implies(a, b) => sub(a)?.implies(sub(b)?),
            If(c, a, b) => {
                // Decide the guard before visiting a branch. Splitting on
                // guards of both subtrees makes a bit scan exponential.
                let c = sub(c)?;
                let side = match c.node() {
                    Bool(value) => Some(*value),
                    _ if a == b => Some(true),
                    Lt(x, y)
                        if let Some(delta) = Row::le(x, y, false).and_then(|r| r.difference()) =>
                    {
                        Some(delta < 0)
                    }
                    _ => self
                        .choices
                        .iter()
                        .find(|(test, _)| *test == c)
                        .map(|p| p.1),
                };
                if let Some(yes) = side {
                    self.expr(if yes { a } else { b }, subst, d + 1)?
                } else {
                    self.split.get_or_insert(c);
                    // The caller discards this expression and retries the
                    // original sequent on both successors.
                    a.clone()
                }
            }
            Write(a, i, v) => sub(a)?.write(&sub(i)?, &sub(v)?),
            Read(a, i) => {
                let (a, i) = (sub(a)?, sub(i)?);
                self.select(&a, &i, d + 1)?
            }
            Counts(a, n) => sub(a)?.counts(sub(n)?),
            Offset(a, i) => sub(a)?.offset(sub(i)?),
            Append(a, n, b) => sub(a)?.append(&sub(n)?, &sub(b)?),
            Sum(a, b) => sub(a)?.sum(sub(b)?),
            Transfer(a, x, y) => {
                let (a, x, y) = (sub(a)?, sub(x)?, sub(y)?);
                // Removing and adding the same element cancel. For an
                // inverse pair, both indicator deltas cancel pointwise.
                if x == y {
                    a
                } else if let Transfer(b, u, v) = a.node()
                    && *u == y
                    && *v == x
                {
                    b.clone()
                } else {
                    a.transfer(&x, &y)
                }
            }
        })
    }
    // Open forall i, A(i) -> forall j, B(i,j). Keep outer guards
    // outside j's scope, even when both binders have the same number.
    fn open(&mut self, i: usize, p: &V, x: &V, y: Option<&V>) -> Result<V> {
        let Some(y) = y else {
            return self.expr(p, &[(i, x)], 0);
        };
        let mut guards = vec![];
        let mut body = p;
        while let Implies(guard, tail) = body.node() {
            guards.push(self.expr(guard, &[(i, x)], 0)?);
            body = tail;
        }
        let All(j, inner) = body.node() else {
            bail!("missing nested binder")
        };
        let mut result = self.expr(inner, &[(i, x), (*j, y)], 0)?;
        for guard in guards.into_iter().rev() {
            result = guard.implies(result);
        }
        Ok(result)
    }
}

fn consequent(mut x: &V) -> &V {
    while let Implies(_, body) = x.node() {
        x = body;
    }
    x
}

// Variable shifts lower to a tree of choices. For a small literal domain
// split on the index first, so every occurrence (including reads) sees the
// same constant. No model-specific word or lane size is assumed.
fn finite_selector(goal: &V) -> Option<(usize, V, i128, i128)> {
    fn uses(x: &V, i: usize) -> bool {
        match x.node() {
            Var(j, Sort::Int) => *j == i,
            Add(a, b) | Sub(a, b) | Mul(a, b) => uses(a, i) || uses(b, i),
            _ => false,
        }
    }
    fn selector(x: &V, i: usize) -> bool {
        match x.node() {
            If(test, _, _) => matches!(test.node(), Lt(lhs, _) if uses(lhs, i)),
            Add(a, b) | Sub(a, b) | Mul(a, b) | Eq(a, b) => selector(a, i) || selector(b, i),
            DivPos(x, _) => selector(x, i),
            _ => false,
        }
    }
    let All(i, p) = goal.node() else { return None };
    let Implies(range, body) = p.node() else {
        return None;
    };
    let And(a, b) = range.node() else { return None };
    let (Le(lo, x), Lt(y, hi)) = (a.node(), b.node()) else {
        return None;
    };
    let (Int(lo), Int(hi)) = (lo.node(), hi.node()) else {
        return None;
    };
    (x == y
        && matches!(x.node(), Var(j, Sort::Int) if i == j)
        && (1..=16).contains(&hi.checked_sub(*lo)?)
        && selector(body, *i))
    .then(|| (*i, p.clone(), *lo, *hi))
}

// A read after a write may refer to a different index. Match the read
// spine in the counterexample to suggest an instance. A match never
// establishes the proposition: the full guarded instance is reduced.
fn match_index(i: usize, pattern: &V, target: &V) -> Option<V> {
    match (pattern.node(), target.node()) {
        (Var(j, Sort::Int), _) if *j == i && target.ty() == Sort::Int => Some(target.clone()),
        (Read(_, x), Read(_, y)) => match_index(i, x, y),
        (Not(a), Not(x)) => match_index(i, a, x),
        (Le(a, b), Le(x, y)) | (Lt(a, b), Lt(x, y)) | (Eq(a, b), Eq(x, y)) => {
            match_index(i, a, x).or_else(|| match_index(i, b, y))
        }
        _ => None,
    }
}

impl Branch {
    pub fn start(vc: &Conditions, g: &Goal) -> Self {
        let mut b = Self {
            next: vc.bindings.len(),
            ..Default::default()
        };
        b.todo.extend(g.facts.iter().map(|x| (x.clone(), true)));
        b.finite = finite_selector(&g.conclusion);
        if b.finite.is_none() {
            b.todo.push((g.conclusion.clone(), false));
        }
        b
    }
    fn fresh(&mut self) -> V {
        let i = self.next;
        self.next += 1;
        V::new(Var(i, Sort::Int))
    }
    fn witness(&mut self) -> V {
        let k = self.fresh();
        for j in 0..self.universal.len() {
            self.pairs.push((j, self.witnesses.len()));
        }
        self.witnesses.push(k.clone());
        k
    }
    fn forall(&mut self, i: usize, p: V, sign: bool) {
        let nested = matches!(consequent(&p).node(), All(..));
        if sign {
            if nested {
                self.nested.push((i, p));
                return;
            }
            for j in 0..self.witnesses.len() {
                self.pairs.push((self.universal.len(), j));
            }
            self.universal.push((i, p));
        } else {
            // A negated universal has an arbitrary fresh counterexample.
            let k = self.witness();
            let inner = nested.then(|| self.witness());
            // The negative body is used once only, never as a universal fact.
            self.negative = Some((i, p, k, inner));
        }
    }

    fn row(&mut self, a: &V, b: &V, strict: bool) -> Result<()> {
        let make = |x: &V, y: &V, lt| {
            Row::le(x, y, lt)
                .and_then(Row::integral)
                .ok_or_else(|| anyhow::anyhow!("linear coefficient overflow"))
        };
        let row = make(a, b, strict)?;
        // Derive the defining inequalities from the term itself on search
        // AND replay. A certificate cannot supply its own quotient bounds.
        // For w > 0, q = floor(x / w) iff w*q <= x < w*q + w.
        let mut pending = row
            .quotients()
            .map(|(q, x, w)| (q.clone(), x.clone(), w))
            .collect::<std::collections::VecDeque<_>>();
        let mut seen = std::collections::BTreeSet::new();
        while let Some((q, x, w)) = pending.pop_front() {
            if !seen.insert(q.clone()) {
                continue;
            }
            ensure!(self.rows.len() < 512, "VC branch limit exceeded");
            let base = q.times(w);
            let lower = make(&base, &x, false)?;
            // A wide shift can involve several consecutive divisions.
            pending.extend(
                lower
                    .quotients()
                    .filter(|(p, _, _)| **p != q)
                    .map(|(p, y, d)| (p.clone(), y.clone(), d)),
            );
            self.rows.push(lower);
            self.rows.push(make(&x, &base.plus(w), true)?);
        }
        self.rows.push(row);
        Ok(())
    }

    fn consume(&mut self, x: V, sign: bool) -> Result<()> {
        if sign && !self.needed.is_empty() && matches!(x.node(), Lt(..) | Le(..) | Not(_)) {
            self.known.insert(x.clone());
        }
        match (x.node(), sign) {
            (Bool(b), s) => {
                if *b != s {
                    self.rows.push(Row::contradiction())
                }
            }
            (Var(_, Sort::Bool), s) => {
                if self.bools.contains(&(x.clone(), !s)) {
                    self.rows.push(Row::contradiction());
                }
                self.bools.push((x, s))
            }
            (Not(a), s) => self.todo.push((a.clone(), !s)),
            (And(a, b), true) | (Or(a, b), false) => {
                self.todo.extend([(a.clone(), sign), (b.clone(), sign)])
            }
            (Implies(a, b), false) => self.todo.extend([(a.clone(), true), (b.clone(), false)]),
            // Make the alternatives disjoint. In particular a guarded
            // universal must not force reads on the disabled path.
            (Implies(a, b), true) => self.splits.push((
                vec![(a.clone(), false)],
                vec![(b.clone(), true), (a.clone(), true)],
            )),
            (And(a, b), false) | (Or(a, b), true) => self
                .splits
                .push((vec![(a.clone(), sign)], vec![(b.clone(), sign)])),
            (All(i, p), s) => self.forall(*i, p.clone(), s),
            (Eq(a, b), s) if a.ty() == Sort::Array => {
                let k = self.fresh();
                let Var(i, _) = k.node() else { unreachable!() };
                self.forall(*i, a.read(&k).eqv(b.read(&k)), s);
            }
            (Eq(a, b), s) if a.ty() == Sort::Bool => {
                self.splits.push((
                    vec![(a.clone(), true), (b.clone(), s)],
                    vec![(a.clone(), false), (b.clone(), !s)],
                ));
            }
            (Eq(a, b), true) => {
                self.row(a, b, false)?;
                self.row(b, a, false)?;
            }
            (Eq(a, b), false) => self
                .splits
                .push((vec![(a.lt(b), true)], vec![(b.lt(a), true)])),
            (Le(a, b), true) | (Lt(b, a), false) => self.row(a, b, false)?,
            (Lt(a, b), true) | (Le(b, a), false) => self.row(a, b, true)?,
            _ => bail!("unsupported VC literal"),
        }
        Ok(())
    }

    fn other_index(&self, k: &V) -> Option<&V> {
        let reads = || self.rows.iter().flat_map(Row::reads);
        let (a, _) = reads().find(|(_, i)| *i == k)?;
        reads().find(|(b, i)| *b == a && *i != k).map(|(_, i)| i)
    }

    // a[i] < n <= a[j] entails i != j. Match the entire array term so
    // values before and after a write cannot justify each other's guards.
    fn distinct_reads(&self, i: &V, j: &V) -> bool {
        self.known.iter().any(|test| {
            let Lt(value, limit) = test.node() else {
                return false;
            };
            let Read(array, index) = value.node() else {
                return false;
            };
            let other = if index == i {
                j
            } else if index == j {
                i
            } else {
                return false;
            };
            self.known.contains(&limit.le(array.read(other)))
        })
    }

    fn guard_known(&self, guard: &V) -> bool {
        match guard.node() {
            And(a, b) => self.guard_known(a) && self.guard_known(b),
            Bool(b) => *b,
            Not(eq)
                if let Eq(i, j) = eq.node()
                    && self.distinct_reads(i, j) =>
            {
                true
            }
            _ => self.known.contains(guard),
        }
    }

    fn instance(&mut self, x: V, sign: bool) -> Result<()> {
        // Compare only complete instances at fresh witnesses. An equal
        // consequent with a different range or guard is insufficient.
        if sign {
            self.opposed |= self.denied.contains(&x);
            // A negated conjunction is impossible once every conjunct
            // follows from a fully guarded instance at this witness.
            if self.needed.contains(consequent(&x)) {
                let mut body = &x;
                while let Implies(guard, tail) = body.node() {
                    if !self.guard_known(guard) {
                        break;
                    }
                    body = tail;
                }
                if self.needed.remove(body) && self.needed.is_empty() {
                    self.opposed = true;
                }
            }
        } else {
            if let And(a, b) = consequent(&x).node() {
                self.needed.extend([a.clone(), b.clone()]);
            }
            self.denied.insert(x.clone());
        }
        self.consume(x, sign)
    }

    // Keep extra rows local to a leaf. Older proofs may still split the
    // branch and refer to the original row numbers in either child.
    pub fn linear_rows(&self) -> std::borrow::Cow<'_, [Row]> {
        // An opposed branch already closes. Keep its contradiction at the
        // original index so earlier certificates still replay.
        let mut rows = linear::quotient_bounds(&self.rows, !self.opposed);
        if self.opposed && rows.len() < 512 {
            rows.to_mut().push(Row::contradiction());
        }
        linear::product_bounds(&mut rows);
        rows
    }

    // A scalar goal about xs[j] has no quantified counterexample to
    // instantiate the element bounds with. Use j from a ground read. This
    // only selects an instance, never discards the original domain guard.
    fn read_instance(&self) -> Option<(usize, V)> {
        for (slot, (i, body)) in self.universal.iter().enumerate() {
            let test = consequent(body).node();
            // Polarity is irrelevant for finding candidate indices. Reduction
            // still opens the original quantified formula with every guard.
            let atom = match test {
                Not(eq) => eq.node(),
                _ => test,
            };
            let (data, index, other) = match atom {
                And(lower, upper)
                    if let (Le(_, x) | Lt(_, x), Le(y, _) | Lt(y, _)) =
                        (lower.node(), upper.node())
                        && x == y
                        && let Read(a, j) = x.node() =>
                {
                    (a, j, None)
                }
                // A push preserves all reads in the old prefix. A concrete
                // caller can need that equality at either version's index.
                Eq(x, y)
                    if let (Read(a, j), Read(b, k)) = (x.node(), y.node())
                        && j == k =>
                {
                    (a, j, Some(b))
                }
                // A count limit or a search exclusion may apply to only
                // one key. Match the count or key read against a scalar.
                // Do not chase equalities that introduce shifted reads.
                Lt(x, y) | Le(x, y) | Eq(x, y) => match (x.node(), y.node()) {
                    (Read(a, j), Var(..) | Int(_)) | (Var(..) | Int(_), Read(a, j)) => (a, j, None),
                    _ => continue,
                },
                _ => continue,
            };
            if !matches!(index.node(), Var(j, Sort::Int) if i == j) {
                continue;
            }
            for (array, at) in self.rows.iter().flat_map(Row::reads) {
                if (data == array || other == Some(array))
                    && !self.witnesses.contains(at)
                    && !self.read_instances.contains(&(slot, at.clone()))
                {
                    return Some((slot, at.clone()));
                }
            }
        }
        None
    }

    pub fn reduce(&mut self, budget: &mut Budget<'_>) -> Result<Option<V>> {
        if let Some((i, p, lo, hi)) = self.finite.take() {
            if hi - lo > 1 {
                self.finite = Some((i, p, lo, hi));
                return Ok(None);
            }
            self.negative = Some((i, p, V::from(lo), None));
        }
        loop {
            budget.step(0)?;
            ensure!(
                self.rows.len() <= 512 && self.pairs.len() < 1024,
                "VC branch limit exceeded"
            );
            let mut r = Reduce {
                budget,
                choices: &self.choices,
                split: None,
            };
            if let Some((i, p, k, inner)) = self.negative.take() {
                let x = r.open(i, &p, &k, inner.as_ref())?;
                if let Some(c) = r.split {
                    self.negative = Some((i, p, k, inner));
                    return Ok(Some(c));
                }
                if let Some(y) = inner {
                    self.counterexample = Some((k, y, consequent(&x).clone()));
                }
                self.instance(x, false)?;
            } else if let Some((v, s)) = self.todo.pop() {
                let x = r.expr(&v, &[], 0)?;
                if let Some(c) = r.split {
                    self.todo.push((v, s));
                    return Ok(Some(c));
                }
                self.consume(x, s)?;
            } else if let Some((x, y, target)) = &self.counterexample
                && let Some((i, p)) = self.nested.pop()
            {
                let All(j, q) = consequent(&p).node() else {
                    unreachable!()
                };
                let pattern = consequent(q);
                let outer = match_index(i, pattern, target);
                let inner = match_index(*j, pattern, target);
                let instance = r.open(
                    i,
                    &p,
                    outer.as_ref().unwrap_or(x),
                    Some(inner.as_ref().unwrap_or(y)),
                )?;
                if let Some(c) = r.split {
                    self.nested.push((i, p));
                    return Ok(Some(c));
                }
                self.instance(instance, true)?;
            } else if let Some((a, b)) = self.pairs.pop() {
                let (i, p) = &self.universal[a];
                let x = r.open(*i, p, &self.witnesses[b], None)?;
                if let Some(c) = r.split {
                    self.pairs.push((a, b));
                    return Ok(Some(c));
                }
                self.instance(x, true)?;
            } else if let Some((slot, index)) = self.read_instance() {
                let (i, body) = &self.universal[slot];
                let x = r.open(*i, body, &index, None)?;
                if let Some(c) = r.split {
                    return Ok(Some(c));
                }
                self.read_instances.insert((slot, index));
                self.consume(x, true)?;
            } else if self.splits.is_empty()
                && !self.nested.is_empty()
                && let [k] = self.witnesses.as_slice()
                && let Some(j) = self.other_index(k)
            {
                // A one-index conclusion can use a two-index premise, e.g.
                // compare a counterexample in a prefix to a pivot. Neither
                // ordering is assumed. Retain every guard in both instances.
                let (i, p) = self.nested.last().unwrap();
                let xy = r.open(*i, p, k, Some(j))?;
                let yx = r.open(*i, p, j, Some(k))?;
                if let Some(c) = r.split {
                    return Ok(Some(c));
                }
                self.nested.pop();
                self.consume(xy.and(yx), true)?;
            } else {
                return Ok(None);
            }
        }
    }

    pub(super) fn has_logical_split(&self) -> bool {
        self.finite.is_some() || !self.splits.is_empty()
    }

    pub fn split(mut self, choice: Option<V>) -> Option<(Self, Self)> {
        if let Some((i, p, lo, hi)) = self.finite.take() {
            let mid = lo + (hi - lo) / 2;
            let mut other = self.clone();
            self.finite = Some((i, p.clone(), lo, mid));
            other.finite = Some((i, p, mid, hi));
            return Some((self, other));
        }
        if let Some(c) = choice {
            let mut other = self.clone();
            for (s, b) in [(&mut self, true), (&mut other, false)] {
                s.choices.push((c.clone(), b));
                s.todo.push((c.clone(), b));
            }
            return Some((self, other));
        }
        // Establish all quotient bounds before trying exact small cases.
        // Sums of independent remainders only need the bounds.
        if self.splits.is_empty() {
            if let Some(outside) = self.guard_division() {
                return Some((self, outside));
            }
            if let Some(q) = self.block_cases.pop() {
                self.compare_blocks(q);
            }
        }
        if let Some((a, b)) = self.splits.pop() {
            let mut other = self.clone();
            self.todo.extend(a);
            other.todo.extend(b);
            return Some((self, other));
        }
        // Congruence of reads on a common array. No equality is assumed
        // without also discharging the unequal-index branch.
        // Order by first row and side. Specializing a lemma can turn an
        // offset into a variable and reverse a syntactic term ordering.
        let mut seen = std::collections::BTreeSet::new();
        let reads = self
            .rows
            .iter()
            .flat_map(Row::reads)
            .map(|(a, i)| ((a, None), i))
            // A product xs[i] * ys[i] is one atom. Only match the same
            // two array snapshots, and keep ordinary reads first for replay.
            .chain(
                self.rows
                    .iter()
                    .flat_map(Row::read_products)
                    .map(|(a, b, i)| ((a, Some(b)), i)),
            )
            .filter(|pair| seen.insert(*pair))
            .collect::<Vec<_>>();
        let mut fork = None;
        'outer: for (n, &(a, i)) in reads.iter().enumerate() {
            for &(b, j) in &reads[n + 1..] {
                if a != b {
                    continue;
                }
                let at = |k: &V| match a {
                    (xs, None) => xs.read(k),
                    (xs, Some(ys)) => xs.read(k).times(ys.read(k)),
                };
                let pair = (at(i), at(j));
                if !self.congruence.insert(pair.clone()) {
                    continue;
                }
                fork = Some((i.eqv(j), pair.0.eqv(pair.1)));
                break 'outer;
            }
        }
        let (eq, same) = fork?;
        let mut other = self.clone();
        self.todo.push((eq.clone(), false));
        other.todo.extend([(eq, true), (same, true)]);
        Some((self, other))
    }
}
