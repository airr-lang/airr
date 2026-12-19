//! A signed maximization problem. The leading block can be a Lorentz
//! cone or a symmetric PSD matrix. Other coordinates are free. Integer
//! coordinates are split only by proved disjunctions in the final proof.
use crate::{
    Backend, Problem,
    lp::{LIMIT, gcd},
    matrix::{self, Row, Sense},
    squares::Quadratic,
};
use std::{io, path::Path};

mod proof;
mod search;

type Constraint = Row<Vec<i64>>;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Cone {
    Free,
    Lorentz(usize),
    Psd(usize),
}

impl Cone {
    fn width(self) -> usize {
        match self {
            Self::Free => 0,
            Self::Lorentz(n) => n,
            Self::Psd(n) => n * (n + 1) / 2,
        }
    }

    fn nonnegative(self, j: usize) -> bool {
        match self {
            Self::Free => false,
            Self::Lorentz(_) => j == 0,
            Self::Psd(n) => j < n,
        }
    }

    // The model stores ordinary dot products. Only matrix I/O and
    // membership tests work with undoubled off-diagonal entries.
    fn weight(self, j: usize) -> i64 {
        if matches!(self, Self::Psd(n) if (n..self.width()).contains(&j)) {
            2
        } else {
            1
        }
    }

    fn contains(self, v: &[i64]) -> bool {
        match self {
            Self::Free => true,
            // The support proof emits the exact squared leading
            // coordinate as a numeral in the worker's i64 format.
            Self::Lorentz(n) => {
                v[0] >= 0
                    && v[0].checked_mul(v[0]).is_some()
                    && v[1..n].iter().map(|&x| i128::from(x).pow(2)).sum::<i128>()
                        <= i128::from(v[0]).pow(2)
            }
            Self::Psd(n) => Quadratic::factor_packed(n, &v[..self.width()]).is_some(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct Model {
    cone: Cone,
    integer: Vec<bool>,
    cost: Vec<i64>,
    rows: Vec<Constraint>,
}

#[derive(Debug, Clone)]
struct Point {
    x: Vec<i64>,
    den: i64,
}

#[derive(Debug, Clone)]
struct Bound {
    y: Vec<i64>,
    den: i64,
    slack: Vec<i64>,
}

#[derive(Debug)]
enum Tree {
    Upper(Bound),
    Empty(Vec<i64>),
    Split {
        index: usize,
        floor: i64,
        left: Box<Tree>,
        right: Box<Tree>,
    },
}

#[derive(Debug)]
pub(crate) struct Certificate {
    point: Option<Point>,
    tree: Tree,
}

fn dot(a: &[i64], x: &[i64]) -> i64 {
    debug_assert_eq!(a.len(), x.len());
    a.iter().zip(x).map(|(a, x)| a * x).sum()
}

fn signs(sense: Sense) -> impl Iterator<Item = i64> {
    [1, -1].into_iter().filter(move |&s| match sense {
        Sense::Eq => true,
        Sense::Le => s > 0,
        Sense::Ge => s < 0,
    })
}

fn unit(n: usize, j: usize, rhs: i64, sense: Sense) -> Constraint {
    let mut a = vec![0; n];
    a[j] = 1;
    Row { a, rhs, sense }
}

impl Model {
    pub fn parse(kind: &str, shape: &str, values: &[&str]) -> io::Result<Self> {
        let invalid = || {
            io::Error::other(
                "expected lp rri... | soc dimension | psd order, cost then (eq|le|ge rhs row)..., coefficients -64..=64",
            )
        };
        let dimension = || shape.parse::<usize>().map_err(|_| invalid());
        let cone = match kind {
            "lp" if !shape.is_empty() && shape.bytes().all(|c| matches!(c, b'r' | b'i')) => {
                Cone::Free
            }
            "soc" if dimension()? >= 2 => Cone::Lorentz(dimension()?),
            "psd" if (1..=9).contains(&dimension()?) => Cone::Psd(dimension()?),
            _ => return Err(invalid()),
        };
        let n = if cone == Cone::Free {
            shape.len()
        } else {
            cone.width()
        };
        // Splitting both free columns and equality rows doubles each
        // dimension. Leave room for the branch and Farkas rows.
        if n > values.len() || values.len() > (i32::MAX as usize - 128) / 4 {
            return Err(invalid());
        }
        let number = |s: &str| {
            s.parse::<i64>()
                .ok()
                .filter(|x| x.unsigned_abs() <= 64)
                .ok_or_else(invalid)
        };
        let coefficients = |a: &[&str]| {
            a.iter()
                .enumerate()
                .map(|(j, s)| Ok(number(s)? * cone.weight(j)))
                .collect::<io::Result<Vec<_>>>()
        };
        let (cost, rest) = values.split_at(n);
        if rest.is_empty() || !rest.len().is_multiple_of(n + 2) {
            return Err(invalid());
        }
        let mut rows = vec![];
        for line in rest.chunks_exact(n + 2) {
            let sense = match line[0] {
                "eq" => Sense::Eq,
                "le" => Sense::Le,
                "ge" => Sense::Ge,
                _ => return Err(invalid()),
            };
            rows.push(Row {
                sense,
                rhs: number(line[1])?,
                a: coefficients(&line[2..])?,
            });
        }
        let integer = if cone == Cone::Free {
            shape.bytes().map(|c| c == b'i').collect()
        } else {
            vec![false; n]
        };
        Ok(Self {
            cone,
            integer,
            cost: coefficients(cost)?,
            rows,
        })
    }

    fn feasible(&self, point: &Point, integral: bool) -> bool {
        let Point { x, den } = point;
        *den > 0
            && x.len() == self.cost.len()
            && (!integral || self.integer.iter().zip(x).all(|(&i, v)| !i || v % den == 0))
            && self.rows.iter().all(|row| {
                let v = dot(&row.a, x);
                let rhs = row.rhs * den;
                match row.sense {
                    Sense::Eq => v == rhs,
                    Sense::Le => v <= rhs,
                    Sense::Ge => v >= rhs,
                }
            })
            && self.cone.contains(x)
    }

    fn value(&self, p: &Point) -> [i64; 2] {
        let v = dot(&self.cost, &p.x);
        let g = gcd(v.abs(), p.den);
        [v / g, p.den / g]
    }

    fn row_value(&self, y: &[i64]) -> i64 {
        self.rows.iter().zip(y).map(|(row, y)| row.rhs * y).sum()
    }

    // Compute the slack from exact original rows, never from the
    // solver's scaled cone coordinates. Free columns have zero slack.
    fn bound(&self, y: Vec<i64>, den: i64) -> Option<Bound> {
        if den <= 0
            || y.len() != self.rows.len()
            || self
                .rows
                .iter()
                .zip(&y)
                .any(|(r, &v)| v != 0 && !signs(r.sense).any(|s| s == v.signum()))
        {
            return None;
        }
        let mut slack = Vec::new();
        for (j, &c) in self.cost.iter().enumerate() {
            let s = self
                .rows
                .iter()
                .zip(&y)
                .map(|(r, y)| r.a[j] * y)
                .sum::<i64>()
                - den * c;
            if j < self.cone.width() {
                let w = self.cone.weight(j);
                if s % w != 0 {
                    return None;
                }
                slack.push(s / w);
            } else if s != 0 {
                return None;
            }
        }
        self.cone
            .contains(&slack)
            .then_some(Bound { y, den, slack })
    }

    // The continuous dual is itself a maximization, with objective -b·y.
    // Its coordinates are (cone slack, free row multipliers). The final
    // sign constraints and stationarity equations are public proof goals.
    fn dual(&self, point: &Point, bound: &Bound) -> Option<(Self, Point, Bound)> {
        let w = self.cone.width();
        let mut cost = vec![0; w];
        cost.extend(self.rows.iter().map(|r| -r.rhs));
        let mut rows = vec![];
        for (j, &rhs) in self.cost.iter().enumerate() {
            let mut a = vec![0; w];
            if j < w {
                a[j] = -self.cone.weight(j);
            }
            a.extend(self.rows.iter().map(|r| r.a[j]));
            rows.push(Row {
                a,
                rhs,
                sense: Sense::Eq,
            });
        }
        let mut weights: Vec<_> = point.x.iter().map(|x| -x).collect();
        for (i, row) in self.rows.iter().enumerate() {
            let sign = match row.sense {
                Sense::Le => Sense::Ge,
                Sense::Ge => Sense::Le,
                Sense::Eq => continue,
            };
            rows.push(unit(cost.len(), w + i, 0, sign));
            weights.push(dot(&row.a, &point.x) - row.rhs * point.den);
        }
        let d = Self {
            cone: self.cone,
            integer: vec![false; cost.len()],
            cost,
            rows,
        };
        let witness = Point {
            x: [bound.slack.as_slice(), &bound.y].concat(),
            den: bound.den,
        };
        let lower = d.bound(weights, point.den)?;
        (d.feasible(&witness, true)
            && d.value(&witness) == [-self.value(point)[0], self.value(point)[1]])
        .then_some((d, witness, lower))
    }

    pub(crate) fn check(&self, cert: &Certificate, airr: &Path) -> io::Result<String> {
        let (source, goals) = self.source(cert)?;
        crate::check_goals(airr, &goals, &source)?;
        Ok(source)
    }

    pub fn prove(&self, backend: &Backend, airr: &Path, emit: bool) -> io::Result<()> {
        let cert = self.solve(backend)?;
        let source = self.check(&cert, airr)?;
        if emit {
            print!("{source}");
        } else if let Some(point) = &cert.point {
            let [num, den] = self.value(point);
            println!(
                "verified maximum {num}/{den}, primal {:?}/{}, {} leaves",
                point.x,
                point.den,
                cert.tree.leaves()
            );
        } else {
            println!("verified infeasible, {} leaves", cert.tree.leaves());
        }
        Ok(())
    }
}

impl Tree {
    fn leaves(&self) -> usize {
        match self {
            Self::Split { left, right, .. } => left.leaves() + right.leaves(),
            _ => 1,
        }
    }
}
