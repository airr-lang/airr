//! Solver proposals are hints. Test each reconstructed point, row
//! multiplier, cone slack and objective in the original integer units.
use super::*;
use crate::backends::LpProposal;

// Undo the free-variable and equality splits in the solver's own units.
fn collapse<T: Copy + Default + std::ops::AddAssign + std::ops::SubAssign>(
    values: &[T],
    n: usize,
    width: usize,
    rows: usize,
    map: &[(usize, i64)],
) -> Option<(Vec<T>, Vec<T>)> {
    if values.len() != width + map.len() {
        return None;
    }
    let mut x = values[..n].to_vec();
    for (p, &m) in x.iter_mut().zip(&values[n..width]) {
        *p -= m;
    }
    let mut y = vec![T::default(); rows];
    for (&(i, sign), &v) in map.iter().zip(&values[width..]) {
        if sign == 1 {
            y[i] += v;
        } else {
            y[i] -= v;
        }
    }
    Some((x, y))
}

fn rounded(values: &[f64], d: i64) -> Option<Vec<i64>> {
    values
        .iter()
        .map(|x| {
            let v = (x * d as f64).round();
            (v.abs() <= LIMIT as f64).then_some(v as i64)
        })
        .collect()
}

impl Model {
    fn orientations(&self) -> Vec<(usize, i64)> {
        self.rows
            .iter()
            .enumerate()
            .flat_map(|(i, r)| signs(r.sense).map(move |s| (i, s)))
            .collect()
    }

    fn candidate(&self, backend: &Backend) -> io::Result<Option<(Point, Bound)>> {
        let n = self.cost.len();
        if let Cone::Psd(order) = self.cone {
            let solve = backend
                .matrix
                .ok_or_else(|| io::Error::other("PSD needs clarabel-sdp or mosek"))?;
            let packed = |a: &[i64]| {
                a.iter()
                    .enumerate()
                    .map(|(j, x)| x / self.cone.weight(j))
                    .collect::<Vec<_>>()
            };
            let cost = packed(&self.cost);
            let matrices: Vec<_> = self.rows.iter().map(|r| packed(&r.a)).collect();
            let rows: Vec<_> = self
                .rows
                .iter()
                .zip(&matrices)
                .map(|(r, a)| Row {
                    a: a.as_slice(),
                    sense: r.sense,
                    rhs: r.rhs,
                })
                .collect();
            let point = solve(matrix::Program {
                order,
                cost: &cost,
                rows: &rows,
            })
            .map_err(io::Error::other)?
            .and_then(matrix::Estimate::into_point);
            return Ok(point.and_then(|p| {
                if p.values.len() != 2 * n + rows.len() {
                    return None;
                }
                self.recover(&p.values[..n], &p.values[n..n + rows.len()])
            }));
        }
        // Split free x into nonnegative parts and equalities into both
        // inequalities. Collapse the differences before rational recovery.
        let map = self.orientations();
        let goal: Vec<_> = map.iter().map(|&(i, s)| s * self.rows[i].rhs).collect();
        let mut columns: Vec<Vec<_>> = (0..n)
            .map(|j| map.iter().map(|&(i, s)| s * self.rows[i].a[j]).collect())
            .collect();
        let mut cost = self.cost.clone();
        if self.cone == Cone::Free {
            cost.extend(self.cost.iter().map(|c| -c));
            for j in 0..n {
                columns.push(columns[j].iter().map(|v| -v).collect());
            }
        }
        let lp = Problem {
            goal: &goal,
            columns: columns.iter().map(Vec::as_slice).collect(),
        };
        let proposal = if self.cone == Cone::Free {
            backend.maximize(&lp, &cost)
        } else {
            let solve = backend
                .lorentz
                .ok_or_else(|| io::Error::other("SOC needs clarabel or mosek"))?;
            solve(&lp, &cost).map(|p| p.map(LpProposal::Numerical))
        }
        .map_err(io::Error::other)?;
        Ok(proposal.and_then(|v| match v {
            LpProposal::Numerical(p) => {
                let (x, y) = collapse(&p.values, n, cost.len(), self.rows.len(), &map)?;
                self.recover(&x, &y)
            }
            #[cfg(feature = "symplex")]
            LpProposal::Exact {
                denominator,
                numerators,
            } => {
                let (x, y) = collapse(&numerators, n, cost.len(), self.rows.len(), &map)?;
                self.check_pair(x, y, denominator)
            }
        }))
    }

    fn check_pair(&self, x: Vec<i64>, y: Vec<i64>, den: i64) -> Option<(Point, Bound)> {
        let p = Point { x, den };
        if self.row_value(&y) != dot(&self.cost, &p.x) || !self.feasible(&p, false) {
            return None;
        }
        Some((p, self.bound(y, den)?))
    }

    fn recover(&self, x: &[f64], y: &[f64]) -> Option<(Point, Bound)> {
        for den in 1..=LIMIT {
            if let Some(pair) = self.check_pair(rounded(x, den)?, rounded(y, den)?, den) {
                return Some(pair);
            }
        }
        None
    }

    // Infeasibility at a leaf needs a Farkas combination, even if a
    // solver returned "infeasible". Free variables must cancel exactly.
    fn farkas(&self, backend: &Backend) -> io::Result<Option<Vec<i64>>> {
        let map = self.orientations();
        let width = self.cost.len() + 1;
        let mut data = Vec::with_capacity(width * map.len());
        for &(i, s) in &map {
            let r = &self.rows[i];
            data.push(-s * r.rhs);
            data.extend(r.a.iter().map(|&x| s * x));
        }
        let weights = crate::lp::farkas(backend, width, &data)?;
        if weights.is_empty() {
            return Ok(None);
        }
        let mut y = vec![0; self.rows.len()];
        for ((i, s), v) in map.into_iter().zip(weights) {
            y[i] += s * v;
        }
        Ok(Some(y))
    }

    pub(crate) fn solve(&self, backend: &Backend) -> io::Result<Certificate> {
        self.solve_with_budget(backend, 255)
    }

    pub(super) fn solve_with_budget(
        &self,
        backend: &Backend,
        mut remaining: usize,
    ) -> io::Result<Certificate> {
        let mut best = None;
        let tree = self.clone().visit(backend, &mut best, &mut remaining, 0)?;
        Ok(Certificate { tree, point: best })
    }

    fn visit(
        &mut self,
        backend: &Backend,
        best: &mut Option<Point>,
        remaining: &mut usize,
        depth: usize,
    ) -> io::Result<Tree> {
        if *remaining == 0 || depth > 32 {
            return Err(io::Error::other(
                "incomplete branch proof: search budget exhausted",
            ));
        }
        *remaining -= 1;
        let Some((point, bound)) = self.candidate(backend)? else {
            if self.cone == Cone::Free
                && let Some(y) = self.farkas(backend)?
            {
                return Ok(Tree::Empty(y));
            }
            return Err(io::Error::other(
                "no exact primal-dual pair or separating certificate recovered",
            ));
        };
        let [v, d] = self.value(&point);
        if best.as_ref().is_some_and(|p| {
            let [u, k] = self.value(p);
            v * k <= u * d
        }) {
            return Ok(Tree::Upper(bound));
        }
        let fractional = self
            .integer
            .iter()
            .zip(&point.x)
            .position(|(&i, &x)| i && x % point.den != 0);
        let Some(index) = fractional else {
            *best = Some(point);
            return Ok(Tree::Upper(bound));
        };
        let floor = point.x[index].div_euclid(point.den);
        let mut branch = |sense, rhs| {
            self.rows.push(unit(self.cost.len(), index, rhs, sense));
            let subtree = self.visit(backend, best, remaining, depth + 1);
            self.rows.pop();
            subtree.map(Box::new)
        };
        let left = branch(Sense::Le, floor)?;
        let right = branch(Sense::Ge, floor + 1)?;
        Ok(Tree::Split {
            index,
            floor,
            left,
            right,
        })
    }
}
