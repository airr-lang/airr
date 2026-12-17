//! The checker reconstructs each quotient from its operands, both during
//! search and during replay. Only a branch proving the domain can use
//! quotient bounds. Exact block positions are optional further splits.
use super::*;

// Compare residues only under a common positive modulus. This leaves
// all overflow goals for the actual additions and products untouched.
pub(super) fn equal_residues(x: &V, y: &V) -> bool {
    fn congruent(a: &V, b: &V, modulus: &V) -> bool {
        if a == b {
            return true;
        }
        if let Some((n, d)) = a.as_remainder()
            && d == modulus
        {
            return congruent(n, b, modulus);
        }
        if let Some((n, d)) = b.as_remainder()
            && d == modulus
        {
            return congruent(a, n, modulus);
        }
        match (a.node(), b.node()) {
            (Add(l, r), Add(u, v)) | (Mul(l, r), Mul(u, v)) => {
                congruent(l, u, modulus) && congruent(r, v, modulus)
            }
            _ => false,
        }
    }
    matches!((x.as_remainder(), y.as_remainder()),
        (Some((a, d)), Some((b, e)))
            if d == e && matches!(d.node(), Int(n) if *n > 0) && congruent(a, b, d))
}

// Canonicalize d*q and q*d. Expanding (q +/- c)*d exposes the adjoining
// page boundary without distributing arbitrary products.
pub(super) fn product(a: V, b: V) -> V {
    // The signed quotient is a possibly negated magnitude. Pull signs
    // outside a product so q * d and abs(q) * abs(d) use the same atom.
    fn unsigned_factor(mut x: &V) -> (&V, bool) {
        let mut neg = false;
        while let Sub(z, inner) = x.node()
            && matches!(z.node(), Int(0))
        {
            neg = !neg;
            x = inner;
        }
        (x, neg)
    }
    let (a, na) = unsigned_factor(&a);
    let (b, nb) = unsigned_factor(&b);
    fn scaled(v: &V, d: &V) -> Option<V> {
        match v.node() {
            Div(_, y) if unsigned_factor(y).0 == d => {
                let p = v.times(y);
                Some(if unsigned_factor(y).1 {
                    V::from(0).minus(p)
                } else {
                    p
                })
            }
            Add(q, c) | Sub(q, c)
                if matches!(q.node(), Div(_, y) if y == d) && matches!(c.node(), Int(_)) =>
            {
                let base = q.times(d);
                let delta = c.times(d);
                Some(if matches!(v.node(), Add(..)) {
                    base.plus(delta)
                } else {
                    base.minus(delta)
                })
            }
            _ => None,
        }
    }
    let p = scaled(a, b)
        .or_else(|| scaled(b, a))
        .unwrap_or_else(|| a.times(b));
    if na != nb { V::from(0).minus(p) } else { p }
}

impl Branch {
    // A standalone VC may have neither of the front end's domain checks.
    // Keep an unconstrained branch for a negative dividend or a bad divisor.
    pub(super) fn guard_division(&mut self) -> Option<Self> {
        let q = self
            .rows
            .iter()
            .flat_map(Row::divisions)
            .find(|q| self.divisions.insert((*q).clone()))?;
        let Div(x, d) = q.node() else { unreachable!() };
        let zero = V::from(0);
        let domain = zero.le(x).and(zero.lt(d));
        let base = q.times(d);
        let mut outside = self.clone();
        outside.todo.push((domain.clone(), false));
        // For d >= 1 and x >= 0, 0 <= q <= q*d <= x < q*d + d.
        self.todo.extend([
            (domain, true),
            (zero.le(q), true),
            (q.le(&base), true),
            (base.le(x), true),
            (x.lt(base.plus(d)), true),
        ]);
        self.block_cases.push(q.clone());
        Some(outside)
    }

    pub(super) fn compare_blocks(&mut self, q: V) {
        let Div(x, d) = q.node() else { unreachable!() };
        let base = q.times(d);
        // Keep short cyclic probes exact. The last case covers all
        // remaining periods with no upper bound on the dividend.
        let tail = V::from(3).le(&q).and(d.times(3).le(&base));
        let rest = (1..3)
            .rev()
            .fold(tail, |rest, k| q.eqv(k).and(base.eqv(d.times(k))).or(rest));
        self.splits.push((
            vec![(q.eqv(0), true), (base.eqv(0), true)],
            vec![(rest, true)],
        ));

        // Distinct blocks start at least d apart. Limit the number of
        // extra comparisons per division, never the number of blocks.
        let mut seen = std::collections::BTreeSet::new();
        for (k, product) in self
            .rows
            .iter()
            .flat_map(|r| r.multiples(x, d))
            .filter(|(k, p)| k != &q && seen.insert(p.clone()))
            .take(8)
        {
            let before = k.lt(&q).and(product.plus(d).le(&base));
            let same = k.eqv(&q).and(product.eqv(&base));
            let after = q.lt(&k).and(base.plus(d).le(&product));
            self.splits
                .push((vec![(before, true)], vec![(same.or(after), true)]));
            if !matches!(k.node(), Int(_)) {
                let zero = V::from(0);
                self.splits.push((
                    vec![(k.lt(0), true)],
                    vec![(zero.le(&k), true), (zero.le(&product), true)],
                ));
            }
        }
    }
}
