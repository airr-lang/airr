//! Construct every allowed premise product locally. The worker assigns
//! nonnegative weights. Equality hypotheses provide both orientations.
use super::*;

mod proof;

type Positions = BTreeMap<Vec<Id>, (usize, usize)>;
type Entry = (usize, usize, i64);

#[derive(Clone, Copy)]
struct Source {
    left: Id,
    right: Id,
    proof: Id,
    equality: bool,
}

#[derive(Clone)]
enum Factor {
    Monomial(Vec<Id>),
    // (x +/- y)^2. A missing y denotes the constant 1.
    Square(Id, Option<Id>, bool),
}

pub(super) struct Premise {
    pub entries: Vec<Entry>,
    pub weight: i64,
    // No hypothesis is needed to move a coefficient between two Gram
    // entries representing the very same monomial.
    source: Option<Source>,
    reverse: bool,
    factor: Factor,
}

impl Premise {
    pub fn diagonal(&self) -> bool {
        self.entries
            .iter()
            .all(|&(i, j, c)| i == j && c.abs() <= 1_000_000_000)
    }
}

fn degree(p: &Terms) -> usize {
    p.keys().map(Vec::len).max().unwrap_or(0)
}

fn homogeneous(p: &Terms) -> bool {
    let d = degree(p);
    p.keys().all(|term| term.len() == d)
}

fn product(x: &[Id], y: &[Id]) -> Vec<Id> {
    let mut term = [x, y].concat();
    term.sort_unstable();
    term
}

fn monomials(vars: &[Id], degree: usize) -> Vec<Vec<Id>> {
    if degree == 0 {
        return vec![vec![]];
    }
    let mut result = vec![];
    for (i, &x) in vars.iter().enumerate() {
        for mut term in monomials(&vars[i..], degree - 1) {
            term.insert(0, x);
            result.push(term);
        }
    }
    result
}

impl Factor {
    fn multiply(&self, p: &Terms, positions: &Positions) -> Result<Vec<Entry>> {
        let factors = match self {
            Self::Monomial(m) => vec![(m.clone(), 1)],
            Self::Square(x, y, plus) => {
                let y = y.as_slice();
                vec![
                    (vec![*x, *x], 1),
                    (product(y, y), 1),
                    (product(&[*x], y), if *plus { 2 } else { -2 }),
                ]
            }
        };
        let mut result = BTreeMap::new();
        for (m, k) in factors {
            for (term, &c) in p {
                let &pos = positions
                    .get(&product(&m, term))
                    .context("missing product in square basis")?;
                *result.entry(pos).or_insert(0i64) += k * c;
            }
        }
        Ok(result
            .into_iter()
            .filter_map(|((i, j), c)| (c != 0).then_some((i, j, c)))
            .collect())
    }
}

// For Nat, any monomial is nonnegative. For inequalities we also allow
// squares of sums and differences. Equality multipliers can have either sign.
fn factors(vars: &[Id], max: usize, homogeneous: bool, equality: bool) -> Vec<Factor> {
    let mut factors = vec![];
    for d in (if homogeneous { max } else { 0 })..=max {
        factors.extend(monomials(vars, d).into_iter().map(Factor::Monomial));
    }
    if !equality && max >= 2 && (!homogeneous || max == 2) {
        for (i, &x) in vars.iter().enumerate() {
            for y in vars[i + 1..]
                .iter()
                .copied()
                .map(Some)
                .chain((!homogeneous).then_some(None))
            {
                for plus in [false, true] {
                    factors.push(Factor::Square(x, y, plus));
                }
            }
        }
    }
    factors
}

impl Polynomial<'_, '_> {
    fn hypotheses(
        &mut self,
        hypotheses: &[(Id, Id)],
        limit: usize,
    ) -> Result<Vec<(Source, Terms)>> {
        let mut items = vec![];
        for &(ty, proof) in hypotheses {
            let (left, right, equality) = if let Some((a, b, false)) = self.a.nat_inequality(ty)? {
                (a, b, false)
            } else if let Some((carrier, a, b)) = self.a.equality_parts(ty)?
                && self.a.natural_type(carrier)?
            {
                (a, b, true)
            } else {
                continue;
            };
            let terms = match self.terms(left, right) {
                Ok(p) if !p.is_empty() && degree(&p) <= limit => p,
                Ok(_) => continue,
                Err(e) if e.is::<Mismatch>() => continue,
                Err(e) => return Err(e),
            };
            if items.len() == 12 {
                bail!(mismatch("square search supports at most 12 premises"));
            }
            items.push((
                Source {
                    left,
                    right,
                    proof,
                    equality,
                },
                terms,
            ));
        }
        Ok(items)
    }

    pub(super) fn constrained_goal(
        &mut self,
        vars: &[Id],
        left: Id,
        right: Id,
        hypotheses: &[(Id, Id)],
    ) -> Result<(Quadratic, Vec<Premise>)> {
        let goal = self.terms(left, right)?;
        let limit = if degree(&goal) > 2 { 4 } else { 2 };
        let items = self.hypotheses(hypotheses, limit)?;
        if limit == 4 && items.is_empty() {
            return Ok((self.binary_quartic(goal)?, vec![]));
        }
        // Cubic terms still need products between degree-one and
        // degree-two basis elements, even when every input is homogeneous.
        let homogeneous =
            degree(&goal) == 4 && homogeneous(&goal) && items.iter().all(|(_, p)| homogeneous(p));
        let mut active = vars.to_vec();
        if limit == 4 {
            active.retain(|v| {
                goal.keys()
                    .chain(items.iter().flat_map(|(_, p)| p.keys()))
                    .any(|m| m.contains(v))
            });
        }
        let mut basis = monomials(&active, limit / 2);
        if !homogeneous {
            if limit == 4 {
                basis.extend(monomials(&active, 1));
            }
            basis.push(vec![]);
        }
        if basis.len() > 10 {
            // Unrelated hypotheses must not prevent a smaller, standalone
            // quartic certificate when the lifted basis is too large.
            if limit == 4 {
                match self.binary_quartic(goal) {
                    Ok(q) => return Ok((q, vec![])),
                    Err(e) if e.is::<Mismatch>() => (),
                    Err(e) => return Err(e),
                }
            }
            bail!(mismatch("constrained square basis exceeds 10 monomials"));
        }
        let mut positions = Positions::new();
        let mut identities = vec![];
        // Prefer diagonal entries. The other representations are free
        // directions of the coefficient matching equations.
        for (i, m) in basis.iter().enumerate() {
            positions.insert(product(m, m), (i, i));
        }
        for (i, x) in basis.iter().enumerate() {
            for (j, y) in basis.iter().enumerate().skip(i + 1) {
                let (r, s) = *positions.entry(product(x, y)).or_insert((i, j));
                if (r, s) != (i, j) {
                    for sign in [1, -1] {
                        identities.push(Premise {
                            entries: vec![(r, s, sign), (i, j, -sign)],
                            source: None,
                            reverse: false,
                            weight: 0,
                            factor: Factor::Monomial(vec![]),
                        });
                    }
                }
            }
        }
        let mut terms = vec![];
        for m in &basis {
            terms.push(self.a.monomial(self.mul, m)?);
        }
        let mut q = Quadratic::new(terms);
        for (m, &c) in &goal {
            let &(i, j) = positions
                .get(m)
                .context("missing monomial in square basis")?;
            q.coefficients[i][j] = c;
        }

        // Offer the simplest multiplier for every source before enriching
        // any one hypothesis. The vector transport admits 256 integers.
        let mut templates = vec![];
        for (source, p) in &items {
            let d = degree(p);
            let max = if d == 0 && !homogeneous { 0 } else { limit - d };
            for (order, factor) in factors(&active, max, homogeneous, source.equality)
                .into_iter()
                .enumerate()
            {
                templates.push((order, *source, p, factor));
            }
        }
        templates.sort_by_key(|t| t.0);
        let mut columns = vec![];
        let mut remaining = 256 - 4 - goal.len();
        for (_, source, p, factor) in templates {
            let entries = factor.multiply(p, &positions)?;
            let count = if source.equality { 2 } else { 1 };
            if columns.len() + count > 64 || (entries.len() + 1) * count > remaining {
                continue;
            }
            for reverse in [false, true].into_iter().take(count) {
                let mut row = entries.clone();
                if reverse {
                    for (_, _, c) in &mut row {
                        *c = -*c;
                    }
                }
                remaining -= 1 + row.len();
                columns.push(Premise {
                    entries: row,
                    source: Some(source),
                    reverse,
                    factor: factor.clone(),
                    weight: 0,
                });
            }
        }
        for column in identities {
            if remaining < 3 || columns.len() == 64 {
                break;
            }
            remaining -= 3;
            columns.push(column);
        }
        Ok((q, columns))
    }
}
