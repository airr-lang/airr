//! Integer elimination. The trace names only input rows and positive
//! multipliers. Each tightening is recomputed by the verifier.
use super::*;

const LIMIT: usize = 256;

fn sum(rows: &[Row], terms: &Combination) -> Option<Row> {
    if !(1..=2).contains(&terms.len()) {
        return None;
    }
    let mut total = Row::default();
    let mut prev = None;
    for &(i, k) in terms {
        if k == 0 || prev.is_some_and(|j| i <= j) {
            return None;
        }
        total.accumulate(rows.get(i)?, i128::from(k))?;
        prev = Some(i);
    }
    Some(total)
}

pub(in super::super) fn check(input: &[Row], steps: &[Combination]) -> bool {
    if steps.is_empty() || steps.len() > LIMIT || input.len() > 512 {
        return false;
    }
    let mut rows = input.to_vec();
    for step in steps {
        let Some(row) = sum(&rows, step).and_then(Row::integral) else {
            return false;
        };
        rows.push(row);
    }
    rows.last().is_some_and(Row::absurd)
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

// Project one variable at a time, keeping a proof edge at each rounded
// intermediate bound. A rational combination alone can lose this step.
pub(in super::super) fn find(input: &[Row]) -> Option<Vec<Combination>> {
    if input.len() > 128 {
        return None;
    }
    let mut rows = input.to_vec();
    let mut active = Vec::new();
    let mut seen = BTreeSet::new();
    let mut steps = Vec::new();
    for (i, row) in input.iter().enumerate() {
        let tight = row.clone().integral()?;
        if tight.absurd() {
            return Some(vec![vec![(i, 1)]]);
        }
        if tight.terms.is_empty() || !seen.insert(tight.clone()) {
            continue;
        }
        if tight == *row {
            active.push(i);
        } else {
            active.push(rows.len());
            steps.push(vec![(i, 1)]);
            rows.push(tight);
        }
    }
    let mut fuel = 4096usize;
    loop {
        let mut signs = BTreeMap::<V, (usize, usize)>::new();
        for &i in &active {
            for (x, &k) in &rows[i].terms {
                let (p, n) = signs.entry(x.clone()).or_default();
                if k > 0 { *p += 1 } else { *n += 1 }
            }
        }
        let (x, _) = signs.into_iter().min_by_key(|(_, (a, b))| a * b)?;
        let (mut positive, mut negative) = (Vec::new(), Vec::new());
        active.retain(|&i| {
            let Some(&v) = rows[i].terms.get(&x) else {
                return true;
            };
            if v > 0 {
                positive.push((i, v as u128))
            } else {
                negative.push((i, v.unsigned_abs()))
            }
            false
        });
        for &(i, a) in &positive {
            for &(j, b) in &negative {
                fuel = fuel.checked_sub(1)?;
                let d = gcd(a, b);
                let mut edge = vec![
                    (i, u64::try_from(b / d).ok()?),
                    (j, u64::try_from(a / d).ok()?),
                ];
                edge.sort_unstable();
                let row = sum(&rows, &edge)?.integral()?;
                if !row.absurd() && (row.terms.is_empty() || !seen.insert(row.clone())) {
                    continue;
                }
                if steps.len() == LIMIT {
                    return None;
                }
                steps.push(edge);
                if row.absurd() {
                    return Some(prune(input.len(), steps));
                }
                active.push(rows.len());
                rows.push(row);
            }
        }
    }
}

// Drop unrelated consequences before constructing proof terms.
fn prune(n: usize, steps: Vec<Combination>) -> Vec<Combination> {
    let mut live = vec![false; n + steps.len()];
    *live.last_mut().unwrap() = true;
    for (i, c) in steps.iter().enumerate().rev() {
        if live[n + i] {
            for &(j, _) in c {
                live[j] = true;
            }
        }
    }
    let mut ids = (0..n + steps.len()).collect::<Vec<_>>();
    let mut out = vec![];
    for (i, mut c) in steps.into_iter().enumerate() {
        if live[n + i] {
            for (j, _) in &mut c {
                *j = ids[*j];
            }
            ids[n + i] = n + out.len();
            out.push(c);
        }
    }
    out
}

pub(crate) struct Cut {
    pub terms: Combination,
    pub row: Vec<i128>,
    pub factor: u64,
    pub excess: u64,
}

/// Proof IR uses the search only. It constructs ordinary Nat proof terms
/// for every returned step, including the integer division of a row.
pub(crate) fn derive(matrix: &[Vec<i128>]) -> Option<Vec<Cut>> {
    let width = matrix.first()?.len();
    if width == 0 || width > 65 {
        return None;
    }
    let mut rows = Vec::new();
    for v in matrix {
        if v.len() != width {
            return None;
        }
        let terms = v
            .iter()
            .copied()
            .enumerate()
            .skip(1)
            .filter(|(_, c)| *c != 0)
            .map(|(i, c)| (V::new(Var(i, Sort::Int)), c))
            .collect();
        rows.push(Row {
            terms,
            constant: v[0],
        });
    }
    let mut out = Vec::new();
    for terms in find(&rows)? {
        let raw = sum(&rows, &terms)?;
        let d = raw
            .terms
            .values()
            .fold(0, |d, k| gcd(d, k.unsigned_abs()))
            .max(1);
        let factor = u64::try_from(d).ok()?;
        let rem = raw.constant.rem_euclid(i128::from(factor));
        let excess = (factor - rem as u64) % factor;
        let tight = raw.integral()?;
        let mut row = vec![0; width];
        row[0] = tight.constant;
        for (x, &k) in &tight.terms {
            let Var(i, _) = x.node() else { return None };
            row[*i] = k;
        }
        rows.push(tight);
        out.push(Cut {
            terms,
            row,
            factor,
            excess,
        });
    }
    Some(out)
}
