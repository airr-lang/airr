//! Distribute products over integer sums before linear elimination. Sorted
//! factors identify equal monomials. Each monomial still denotes the actual
//! product. This is a separate leaf so existing certificates retain their
//! original row numbering, including the derived rows of integer cuts.
//! Both search and replay derive the rows from the branch, never from hints.
use super::*;

type Product = (Vec<V>, i128);

fn expand(x: &V, k: i128, bounds: &Bounds, fuel: &mut usize) -> Option<Vec<Product>> {
    *fuel = fuel.checked_sub(1)?;
    // At a loop exit a symbolic factor may now have a single possible
    // value. Both bounds must be present in this very branch.
    if let Some(&lo) = bounds.get(&(x.clone(), false))
        && let Some(&hi) = bounds.get(&(x.clone(), true))
        && hi.checked_neg() == Some(lo)
    {
        return Some(vec![(vec![], lo.checked_mul(k)?)]);
    }
    match x.node() {
        Int(n) => Some(vec![(vec![], n.checked_mul(k)?)]),
        Add(a, b) | Sub(a, b) => {
            let mut left = expand(a, k, bounds, fuel)?;
            let sign = if matches!(x.node(), Sub(..)) {
                k.checked_neg()?
            } else {
                k
            };
            left.extend(expand(b, sign, bounds, fuel)?);
            Some(left)
        }
        Mul(a, b) => {
            let left = expand(a, k, bounds, fuel)?;
            let right = expand(b, 1, bounds, fuel)?;
            *fuel = fuel.checked_sub(left.len().checked_mul(right.len())?)?;
            let mut products = vec![];
            for (xs, c) in left {
                for (ys, d) in &right {
                    if xs.len() + ys.len() > 16 {
                        return None;
                    }
                    let mut factors = xs.clone();
                    factors.extend_from_slice(ys);
                    products.push((factors, c.checked_mul(*d)?));
                }
            }
            Some(products)
        }
        // Division, array reads and other operations are indivisible atoms.
        _ => Some(vec![(vec![x.clone()], k)]),
    }
}

fn normalized(row: &Row, bounds: &Bounds, fuel: &mut usize) -> Option<Row> {
    let mut result = Row {
        constant: row.constant,
        ..Row::default()
    };
    for (x, k) in &row.terms {
        if !matches!(x.node(), Mul(..)) {
            add(&mut result.terms, x, *k)?;
            continue;
        }
        for (mut factors, coefficient) in expand(x, *k, bounds, fuel)? {
            factors.sort_unstable();
            if let Some(atom) = factors.into_iter().reduce(|a, b| a.times(b)) {
                add(&mut result.terms, &atom, coefficient)?;
            } else {
                result.constant = result.constant.checked_add(coefficient)?;
            }
        }
    }
    result.integral()
}

fn expand_products(rows: &[Row]) -> Option<Vec<Row>> {
    if rows.len() > 512 {
        return None;
    }
    let mut fuel = 4096;
    let mut bounds = None;
    let mut out = Cow::Borrowed(rows);
    for (i, row) in rows.iter().enumerate() {
        if fuel == 0 {
            break;
        }
        if row.terms.keys().any(|x| matches!(x.node(), Mul(..)))
            && let Some(expanded) = normalized(
                row,
                bounds.get_or_insert_with(|| unit_bounds(rows)),
                &mut fuel,
            )
            && expanded != *row
        {
            out.to_mut()[i] = expanded;
        }
    }
    match out {
        Cow::Owned(rows) => Some(rows),
        Cow::Borrowed(_) => None,
    }
}

pub(in super::super) fn find(rows: &[Row]) -> Option<Vec<Combination>> {
    let rows = expand_products(rows)?;
    super::find(&rows)
        .map(|c| vec![c])
        .or_else(|| cuts::find(&rows))
}

pub(in super::super) fn check(rows: &[Row], proof: &[Combination]) -> bool {
    let Some(rows) = expand_products(rows) else {
        return false;
    };
    match proof {
        [terms] => super::check(&rows, terms),
        _ => cuts::check(&rows, proof),
    }
}
