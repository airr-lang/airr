//! An integer row denotes sum(coefficients * atoms) + constant <= 0.
//! Strict inequalities add 1. Treat unsupported terms as independent atoms.
//! Elimination is untrusted. Replay reconstructs quotient and product
//! bounds before checking an exact positive linear combination.
use super::*;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

pub(super) mod cuts;
pub(super) mod hints;
pub(super) mod polynomial;

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Row {
    terms: BTreeMap<V, i128>,
    constant: i128,
}

fn add<K: Ord + Clone>(terms: &mut BTreeMap<K, i128>, key: &K, n: i128) -> Option<()> {
    let c = terms.get(key).copied().unwrap_or_default().checked_add(n)?;
    if c == 0 {
        terms.remove(key);
    } else {
        terms.insert(key.clone(), c);
    }
    Some(())
}
impl Row {
    pub fn contradiction() -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: 1,
        }
    }
    pub fn le(a: &V, b: &V, strict: bool) -> Option<Self> {
        let mut row = Self {
            constant: i128::from(strict),
            ..Default::default()
        };
        row.term(a, 1)?;
        row.term(b, -1)?;
        Some(row)
    }
    // For integral atoms, d*t + c <= 0 iff t + ceil(c/d) <= 0 for
    // positive d. Only tighten inequalities, never index differences.
    pub fn integral(mut self) -> Option<Self> {
        let mut d = 0;
        for coefficient in self.terms.values() {
            let mut k = coefficient.checked_abs()?;
            while k != 0 {
                (d, k) = (k, d % k);
            }
            if d == 1 {
                break;
            }
        }
        if d > 1 {
            for k in self.terms.values_mut() {
                *k /= d;
            }
            let c = self.constant;
            self.constant = c
                .div_euclid(d)
                .checked_add(i128::from(c.rem_euclid(d) != 0))?;
        }
        Some(self)
    }
    fn term(&mut self, x: &V, k: i128) -> Option<()> {
        match x.node() {
            Int(n) => self.constant = self.constant.checked_add(k.checked_mul(*n)?)?,
            Add(a, b) => {
                self.term(a, k)?;
                self.term(b, k)?;
            }
            Sub(a, b) => {
                self.term(a, k)?;
                self.term(b, k.checked_neg()?)?;
            }
            // A literal product may exceed i128. Keep it as a mathematical
            // atom so product_bounds can still recover a one-sided bound.
            Mul(a, b)
                if matches!((a.node(), b.node()),
                (Int(u), Int(v)) if u.checked_mul(*v).is_none()) =>
            {
                add(&mut self.terms, x, k)?;
            }
            Mul(a, b) if matches!(a.node(), Int(_)) || matches!(b.node(), Int(_)) => {
                let (n, t) = match (a.node(), b.node()) {
                    (Int(n), _) => (n, b),
                    (_, Int(n)) => (n, a),
                    _ => unreachable!(),
                };
                self.term(t, k.checked_mul(*n)?)?;
            }
            _ => add(&mut self.terms, x, k)?,
        }
        Some(())
    }
    fn accumulate(&mut self, row: &Row, k: i128) -> Option<()> {
        self.constant = self.constant.checked_add(row.constant.checked_mul(k)?)?;
        for (x, v) in &row.terms {
            add(&mut self.terms, x, v.checked_mul(k)?)?;
        }
        Some(())
    }
    fn absurd(&self) -> bool {
        self.terms.is_empty() && self.constant > 0
    }
    pub fn difference(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.constant)
    }
    pub fn quotients(&self) -> impl Iterator<Item = (&V, &V, i64)> {
        self.terms.keys().filter_map(|q| match q.node() {
            DivPos(x, width) => Some((q, x, i64::from(width.get()))),
            _ => None,
        })
    }
    // A remainder is x - (x / d) * d. A nonconstant product is one
    // linear atom, so its quotient may occur only under multiplication.
    pub fn divisions(&self) -> impl Iterator<Item = &V> {
        self.terms.keys().filter_map(|v| match v.node() {
            Div(..) => Some(v),
            Mul(q, d) if matches!(q.node(), Div(_, y) if y == d) => Some(q),
            _ => None,
        })
    }
    // Select comparison points only. The branch checker still splits on
    // each comparison, so coefficients here need not be quotient bounds.
    pub fn multiples<'a>(&'a self, x: &'a V, d: &'a V) -> impl Iterator<Item = (V, V)> + 'a {
        self.terms
            .iter()
            .filter_map(move |(v, coefficient)| match v.node() {
                Mul(a, b) if b == d => Some((a.clone(), v.clone())),
                Mul(a, b) if a == d => Some((b.clone(), v.clone())),
                _ if v == d && self.terms.contains_key(x) => {
                    let k = coefficient.checked_abs()?;
                    (k > 2).then(|| (V::from(k), d.times(k)))
                }
                _ => None,
            })
    }
    pub fn reads(&self) -> impl Iterator<Item = (&V, &V)> {
        [true, false].into_iter().flat_map(|positive| {
            self.terms.iter().filter_map(move |(x, k)| match x.node() {
                Read(a, i) if (*k > 0) == positive => Some((a, i)),
                _ => None,
            })
        })
    }

    // Keep an elementwise product as a single arithmetic atom. The two
    // array snapshots and their common index identify an occurrence.
    pub fn read_products(&self) -> impl Iterator<Item = (&V, &V, &V)> {
        self.terms.keys().filter_map(|term| {
            let Mul(x, y) = term.node() else { return None };
            let (Read(a, i), Read(b, j)) = (x.node(), y.node()) else {
                return None;
            };
            (i == j).then_some((a, b, i))
        })
    }
}

pub(super) type Combination = Vec<(usize, u64)>;

// Each unit row is x <= -c or x >= c. Bound each term of an affine
// dividend on the appropriate side, including negative coefficients.
type Bounds = BTreeMap<(V, bool), i128>;

fn endpoint(row: &Row, upper: bool, bounds: &Bounds) -> Option<i128> {
    let mut total = row.constant;
    for (atom, &k) in &row.terms {
        let high = upper == (k > 0);
        let c = *bounds.get(&(atom.clone(), high))?;
        let value = if high { c.checked_neg()? } else { c };
        total = total.checked_add(k.checked_mul(value)?)?;
    }
    Some(total)
}

// w*q <= x < w*q+w alone permits fractional q during linear elimination.
// On integers, x <= h gives q <= floor(h/w), and similarly for lower
// bounds. Neither the dividend nor its bounds come from the certificate.
fn bound_quotient(q: &V, bounds: &mut Bounds, seen: &mut BTreeSet<V>, out: &mut Cow<'_, [Row]>) {
    let DivPos(x, width) = q.node() else { return };
    if out.len() >= 512 || !seen.insert(q.clone()) {
        return;
    }
    let Some(dividend) = Row::le(x, &V::from(0), false) else {
        return;
    };
    for (inner, _, _) in dividend.quotients() {
        bound_quotient(inner, bounds, seen, out);
    }
    for upper in [false, true] {
        if out.len() >= 512 {
            return;
        }
        let Some(v) = endpoint(&dividend, upper, bounds) else {
            continue;
        };
        let limit = v.div_euclid(i128::from(width.get()));
        let (atom, value) = (q.clone(), V::from(limit));
        let row = if upper {
            Row::le(&atom, &value, false)
        } else {
            Row::le(&value, &atom, false)
        };
        let Some(row) = row else { continue };
        let key = (atom, upper);
        if bounds.get(&key).is_some_and(|&old| old >= row.constant) {
            continue;
        }
        bounds.insert(key, row.constant);
        out.to_mut().push(row);
    }
}

// A chain of Euclidean floors with positive divisors is a single floor
// by their product. Extract multiples of that product only when the
// remaining low digits are proved to be in [0, divisor).
fn high_digits(q: &V, bounds: &Bounds) -> Option<Row> {
    let mut x = q;
    let mut d = 1i128;
    while let DivPos(inner, w) = x.node() {
        d = d.checked_mul(i128::from(w.get()))?;
        x = inner;
    }
    let (high, low) = split_digits(Row::le(x, &V::from(0), false)?, d);
    (endpoint(&low, false, bounds)? >= 0 && endpoint(&low, true, bounds)? < d).then_some(high)
}

// Exact decomposition of the affine expression as d * high + low.
fn split_digits(mut low: Row, d: i128) -> (Row, Row) {
    let mut high = Row::default();
    low.terms.retain(|atom, &mut k| {
        if k % d != 0 {
            return true;
        }
        high.terms.insert(atom.clone(), k / d);
        false
    });
    high.constant = low.constant.div_euclid(d);
    low.constant = low.constant.rem_euclid(d);
    (high, low)
}

fn strip_digits(row: &Row, bounds: &Bounds) -> Option<Row> {
    let mut reduced = row.clone();
    for (q, _, _) in row.quotients() {
        if let Some(high) = high_digits(q, bounds) {
            let k = row.terms[q];
            add(&mut reduced.terms, q, k.checked_neg()?)?;
            reduced.accumulate(&high, k)?;
        }
    }
    Some(reduced)
}

// For q = floor(x / d), add x - d*q < d to a bound such as d*k <= x.
// The sum d*(k-q) < d tightens to k <= q over integers. This also works
// when x differs from the bounded expression by an affine multiple of d.
// Search and replay derive the cut from the same two inequalities.
fn tighten_quotient(q: &V, rows: &[Row], bounds: &Bounds, out: &mut Cow<'_, [Row]>) {
    let DivPos(x, width) = q.node() else { return };
    let d = i128::from(width.get());
    let Some(remainder) = Row::le(x, &q.times(d), false) else {
        return;
    };
    // Only try rows that cancel a non-multiple coefficient of the dividend.
    let Some((atom, k)) = remainder.terms.iter().find(|(_, k)| **k % d != 0) else {
        return;
    };
    let Some(opposite) = k.checked_neg() else {
        return;
    };
    for r in rows {
        if out.len() >= 512 {
            return;
        }
        if r.terms.len() < 2 || r.terms.get(atom) != Some(&opposite) || r.terms.contains_key(q) {
            continue;
        }
        let mut sum = remainder.clone();
        if sum.accumulate(r, 1).is_none() {
            continue;
        }
        // d * high + low = remainder + r < d. If low >= 0, high <= 0.
        let (high, low) = split_digits(sum, d);
        if endpoint(&low, false, bounds).is_some_and(|lo| lo >= 0) && !out.contains(&high) {
            out.to_mut().push(high);
        }
    }
}

fn unit_bounds(rows: &[Row]) -> Bounds {
    let mut bounds = Bounds::new();
    for r in rows {
        if r.terms.len() == 1
            && let Some((x, &k)) = r.terms.first_key_value()
            && matches!(k, -1 | 1)
        {
            bounds
                .entry((x.clone(), k == 1))
                .and_modify(|c| *c = (*c).max(r.constant))
                .or_insert(r.constant);
        }
    }
    bounds
}

fn factor_interval(x: &V, bounds: &Bounds) -> Option<(i128, i128)> {
    // div_rem_positive represents the Euclidean remainder by x - floor(x/d)*d.
    // Retain the correlation between the two terms, even for an unbounded x.
    if let Some((_, scale)) = x.as_remainder()
        && let Int(d) = scale.node()
        && *d > 0
    {
        return Some((0, d - 1));
    }
    let row = Row::le(x, &V::from(0), false)?;
    Some((
        endpoint(&row, false, bounds)?,
        endpoint(&row, true, bounds)?,
    ))
}

fn product_interval(a: &V, b: &V, bounds: &Bounds) -> Option<(i128, i128)> {
    let (lo, hi) = factor_interval(a, bounds)?;
    let (left, right) = factor_interval(b, bounds)?;
    let corners = [
        lo.checked_mul(left)?,
        lo.checked_mul(right)?,
        hi.checked_mul(left)?,
        hi.checked_mul(right)?,
    ];
    Some((*corners.iter().min()?, *corners.iter().max()?))
}

// Products of two non-constant terms are atoms in linear combinations.
// Append their bounds after the existing rows to preserve old proof indices.
// Replay computes the bounds without trusting a supplied interval.
pub(super) fn product_bounds(rows: &mut Cow<'_, [Row]>) {
    if rows.len() >= 512 || rows.iter().any(Row::absurd) {
        return;
    }
    let products = rows
        .iter()
        .flat_map(|r| r.terms.keys())
        .filter(|v| matches!(v.node(), Mul(..)))
        .take(512)
        .cloned()
        .collect::<BTreeSet<_>>();
    if products.is_empty() {
        return;
    }
    let bounds = unit_bounds(rows);
    // Keep extra lower bounds after all existing product rows so previously
    // issued certificates still refer to the same inequalities.
    let mut lower_bounds = Vec::new();
    for product in products {
        if rows.len() + 2 > 512 {
            break;
        }
        let Mul(a, b) = product.node() else {
            unreachable!()
        };
        // The divisor may become a known constant on this branch, even
        // though it was a variable at the point of division.
        if matches!(a.node(), Div(_, d) if d == b)
            && let Some(&k) = bounds.get(&(b.clone(), false))
            && k.checked_neg()
                .is_some_and(|neg| bounds.get(&(b.clone(), true)) == Some(&neg))
        {
            let scaled = a.times(k);
            if let (Some(left), Some(right)) = (
                Row::le(&product, &scaled, false),
                Row::le(&scaled, &product, false),
            ) {
                rows.to_mut().extend([left, right]);
                continue;
            }
        }
        let interval = product_interval(a, b, &bounds);
        // A square is nonnegative even without finite endpoints.
        let lower = match interval {
            Some((lo, _)) if a == b => lo.max(0),
            Some((lo, _)) => lo,
            None => {
                // For nonnegative factors, clipping the lower endpoint to
                // i128::MAX only weakens the inequality. Never clip an upper
                // bound when the mathematical product could be larger.
                let lower = |x: &V| {
                    Row::le(x, &0.into(), false)
                        .and_then(|row| endpoint(&row, false, &bounds))
                        .filter(|lo| *lo >= 0)
                };
                if let (Some(u), Some(v)) = (lower(a), lower(b))
                    && (a != b || u > 0)
                    && let Some(row) = Row::le(&u.saturating_mul(v).into(), &product, false)
                {
                    lower_bounds.push(row);
                }
                if a != b {
                    continue;
                }
                0
            }
        };
        if let Some(row) = Row::le(&lower.into(), &product, false) {
            rows.to_mut().push(row);
        }
        if let Some((_, hi)) = interval
            && let Some(row) = Row::le(&product, &hi.into(), false)
        {
            rows.to_mut().push(row);
        }
    }
    if !lower_bounds.is_empty() {
        let room = 512usize.saturating_sub(rows.len());
        rows.to_mut().extend(lower_bounds.into_iter().take(room));
    }
}

pub(super) fn quotient_bounds(rows: &[Row], tighten: bool) -> Cow<'_, [Row]> {
    if !rows.iter().any(|r| r.quotients().next().is_some()) {
        return Cow::Borrowed(rows);
    }
    let mut out = Cow::Borrowed(rows);
    let mut bounds = unit_bounds(rows);
    let mut seen = BTreeSet::new();
    for (q, _, _) in rows.iter().flat_map(Row::quotients) {
        bound_quotient(q, &mut bounds, &mut seen, &mut out);
    }
    if out.len() < 512
        && rows.iter().any(|r| {
            r.quotients().next().is_some() && strip_digits(r, &bounds).is_some_and(|s| s.absurd())
        })
    {
        out.to_mut().push(Row::contradiction());
    }
    if tighten && !out.iter().any(Row::absurd) {
        for q in &seen {
            if out.len() >= 512 {
                break;
            }
            tighten_quotient(q, rows, &bounds, &mut out);
        }
    }
    out
}

pub(super) fn check(rows: &[Row], terms: &Combination) -> bool {
    if terms.len() > rows.len() {
        return false;
    }
    let mut total = Row::default();
    let mut last = None;
    for &(i, k) in terms {
        let Some(row) = rows.get(i) else { return false };
        if last.is_some_and(|j| j >= i) || k == 0 || total.accumulate(row, i128::from(k)).is_none()
        {
            return false;
        }
        last = Some(i);
    }
    total.absurd()
}

// The v1 worker frame has 256 integers, including a tag and row width.
// Keep every row in replay order and use a single atom order for the branch.
pub(super) fn lp_hint(
    rows: &[Row],
    solve: &mut impl FnMut(usize, &[i64]) -> Result<Vec<i64>>,
) -> Result<Option<Combination>> {
    if rows.is_empty() || rows.len() > 254 {
        return Ok(None);
    }
    let mut atoms = BTreeSet::new();
    for row in rows {
        atoms.extend(row.terms.keys());
        if (atoms.len() + 1) * rows.len() > 254 {
            return Ok(None);
        }
    }
    let width = atoms.len() + 1;
    let mut data = Vec::with_capacity(width * rows.len());
    for row in rows {
        for &v in std::iter::once(&row.constant)
            .chain(atoms.iter().map(|&x| row.terms.get(x).unwrap_or(&0)))
        {
            let Ok(v) = i64::try_from(v) else {
                return Ok(None);
            };
            data.push(v);
        }
    }
    let weights = solve(width, &data)?;
    if weights.is_empty() {
        return Ok(None);
    }
    ensure!(
        weights.len() == rows.len() && weights.iter().all(|&k| (0..=4096).contains(&k)),
        "invalid LP coefficients"
    );
    let terms = weights
        .into_iter()
        .enumerate()
        .filter_map(|(i, k)| (k != 0).then_some((i, k as u64)))
        .collect();
    ensure!(check(rows, &terms), "invalid LP linear combination");
    Ok(Some(terms))
}

#[derive(Clone)]
struct Derived {
    row: Row,
    origin: BTreeMap<usize, i128>,
}
impl Derived {
    fn combine(a: &Self, k: i128, b: &Self, l: i128) -> Option<Self> {
        let mut row = Row::default();
        row.accumulate(&a.row, k)?;
        row.accumulate(&b.row, l)?;
        let mut origin = BTreeMap::new();
        for (item, scale) in [(a, k), (b, l)] {
            for (i, c) in &item.origin {
                add(&mut origin, i, c.checked_mul(scale)?)?;
            }
        }
        Some(Self { row, origin })
    }
    fn proof(&self) -> Option<Combination> {
        self.origin
            .iter()
            .map(|(&i, &k)| Some((i, u64::try_from(k).ok()?)))
            .collect()
    }
}

pub(super) fn find(rows: &[Row]) -> Option<Combination> {
    if rows.len() > 512 {
        return None;
    }
    let mut active = vec![];
    let mut seen = BTreeSet::new();
    // Extract the tightest upper and lower bounds before elimination.
    // A disjoint interval has a two-row certificate with unit weights.
    let mut bounds = BTreeMap::<(&V, bool), (usize, i128)>::new();
    let mut differences = BTreeMap::new();
    for (i, r) in rows.iter().enumerate() {
        if r.absurd() {
            return Some(vec![(i, 1)]);
        }
        if r.terms.is_empty() || !seen.insert(r.clone()) {
            continue;
        }
        // Close opposite index bounds before eliminating unrelated
        // quotient rows with much larger coefficients.
        if r.terms.len() == 2 {
            let mut terms = r.terms.iter();
            let (x, &a) = terms.next()?;
            let (y, &b) = terms.next()?;
            if matches!((a, b), (1, -1) | (-1, 1)) {
                let key = if a == 1 { (x, y) } else { (y, x) };
                if let Some(&(j, c)) = differences.get(&(key.1, key.0))
                    && r.constant.checked_add(c).is_some_and(|sum| sum > 0)
                {
                    return Some(vec![(j, 1), (i, 1)]);
                }
                let entry = differences.entry(key).or_insert((i, r.constant));
                if r.constant > entry.1 {
                    *entry = (i, r.constant);
                }
            }
        }
        if r.terms.len() == 1 {
            let (atom, &k) = r.terms.first_key_value()?;
            let upper = k == 1;
            if let Some(&(j, c)) = bounds.get(&(atom, !upper))
                && c.checked_add(r.constant).is_some_and(|sum| sum > 0)
            {
                return Some(vec![(j, 1), (i, 1)]);
            }
            let slot = bounds.entry((atom, upper)).or_insert((i, r.constant));
            if slot.1 >= r.constant && slot.0 != i {
                continue;
            }
            *slot = (i, r.constant);
        }
        active.push(Derived {
            row: r.clone(),
            origin: BTreeMap::from([(i, 1)]),
        });
    }
    // Cancel a weighted sum directly with unit bounds. Pairwise elimination
    // can overflow on the intermediate products of eight byte weights.
    'candidate: for (i, row) in rows.iter().enumerate() {
        if row.terms.len() < 2 {
            continue;
        }
        let mut terms = vec![(i, 1)];
        for (x, &k) in &row.terms {
            let Some(&(j, _)) = bounds.get(&(x, k < 0)) else {
                continue 'candidate;
            };
            let Ok(scale) = u64::try_from(k.unsigned_abs()) else {
                continue 'candidate;
            };
            terms.push((j, scale));
        }
        terms.sort_unstable();
        if check(rows, &terms) {
            return Some(terms);
        }
    }
    let mut fuel = 4096usize;
    loop {
        let mut signs = BTreeMap::<V, (usize, usize)>::new();
        for d in &active {
            for (x, k) in &d.row.terms {
                let s = signs.entry(x.clone()).or_default();
                if *k > 0 { s.0 += 1 } else { s.1 += 1 }
            }
        }
        let (x, _) = signs.into_iter().min_by_key(|(_, (a, b))| a * b)?;
        let (mut positive, mut negative) = (vec![], vec![]);
        active.retain(|d| {
            if let Some(&v) = d.row.terms.get(&x) {
                if v > 0 {
                    positive.push((d.clone(), v))
                } else {
                    negative.push((d.clone(), v))
                }
                false
            } else {
                true
            }
        });
        for (a, k) in &positive {
            for (b, l) in &negative {
                fuel = fuel.checked_sub(1)?;
                let item = Derived::combine(a, l.checked_neg()?, b, *k)?;
                if item.row.absurd() {
                    return item.proof();
                }
                if !item.row.terms.is_empty() && seen.insert(item.row.clone()) {
                    active.push(item);
                }
            }
        }
    }
}
