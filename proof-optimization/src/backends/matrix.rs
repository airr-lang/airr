//! Free variables are the distinct matrix entries. The objective and
//! trace constraints count off-diagonals twice. Only svec uses sqrt(2).
use super::Proposal;
use crate::matrix::{Candidate, Estimate, Program, Sense, indices};
use std::f64::consts::SQRT_2;

fn inner(n: usize, j: usize, coefficient: i64) -> f64 {
    (if j < n { 1. } else { 2. }) * coefficient as f64
}

fn scale(n: usize, j: usize) -> f64 {
    if j < n { 1. } else { SQRT_2 }
}

fn unpack(n: usize, packed: &mut [f64], positions: impl Iterator<Item = usize>) {
    let source = packed.to_vec();
    for (j, i) in positions.enumerate() {
        packed[j] = source[i] / scale(n, j);
    }
}

#[cfg(feature = "clarabel-sdp")]
pub(super) fn clarabel_matrix(problem: Program<'_>) -> Candidate {
    use clarabel::{algebra::CscMatrix, solver::*};
    let n = problem.order;
    let m = problem.rows.len();
    let t = problem.cost.len();
    // Keep the original row order. Only lower bounds need negating.
    let sign = |sense| if sense == Sense::Ge { -1 } else { 1 };
    let upper = || indices(n).map(|(i, j)| j * (j + 1) / 2 + i);
    let mut pointers = vec![0];
    let mut rows = vec![];
    let mut data = vec![];
    let mut cost = vec![];
    for (j, position) in upper().enumerate() {
        cost.push(-inner(n, j, problem.cost[j]));
        for (i, row) in problem.rows.iter().enumerate() {
            if row.a[j] != 0 {
                rows.push(i);
                data.push(inner(n, j, sign(row.sense) * row.a[j]));
            }
        }
        rows.push(m + position);
        data.push(-scale(n, j));
        pointers.push(rows.len());
    }
    let mut rhs: Vec<_> = problem
        .rows
        .iter()
        .map(|r| (sign(r.sense) * r.rhs) as f64)
        .collect();
    rhs.resize(m + t, 0.);
    let mut cones = vec![];
    let equality = |i: &crate::matrix::Row<_>| i.sense == Sense::Eq;
    for group in problem.rows.chunk_by(|a, b| equality(a) == equality(b)) {
        cones.push(if equality(&group[0]) {
            ZeroConeT(group.len())
        } else {
            NonnegativeConeT(group.len())
        });
    }
    cones.push(PSDTriangleConeT(n));
    let solution = super::clarabel_solution(
        CscMatrix::new(m + t, t, pointers, rows, data),
        &rhs,
        &cones,
        &cost,
    )?;
    let (status, ray) = match solution.status {
        SolverStatus::Solved => ("Solved", false),
        SolverStatus::AlmostSolved => ("AlmostSolved", false),
        SolverStatus::PrimalInfeasible => ("PrimalInfeasible", true),
        SolverStatus::AlmostPrimalInfeasible => ("AlmostPrimalInfeasible", true),
        SolverStatus::DualInfeasible | SolverStatus::AlmostDualInfeasible => {
            let status = if solution.status == SolverStatus::DualInfeasible {
                "DualInfeasible"
            } else {
                "AlmostDualInfeasible"
            };
            // x uses the original (unscaled) symmetric entries.
            return Ok(Some(Estimate::direction(solution.x, status)));
        }
        _ => return Ok(None),
    };
    let mut dual = solution.z;
    for (y, row) in dual[..m].iter_mut().zip(problem.rows) {
        *y *= sign(row.sense) as f64;
    }
    if ray {
        dual.truncate(m);
        return Ok(Some(Estimate::Ray(Proposal {
            values: dual,
            status,
        })));
    }
    unpack(n, &mut dual[m..], upper());
    let mut values = solution.x;
    values.extend(dual);
    Ok(Some(Estimate::Point(Proposal { values, status })))
}

#[cfg(feature = "mosek")]
fn lower(n: usize) -> impl Iterator<Item = usize> {
    indices(n).map(move |(i, j)| i * (2 * n - i - 1) / 2 + j)
}

#[cfg(feature = "mosek")]
pub(super) fn mosek_matrix(problem: Program<'_>) -> Candidate {
    use mosek::{Boundkey, Solsta, Soltype};
    let n = problem.order;
    let t = problem.cost.len();
    let rhs: Vec<_> = problem.rows.iter().map(|r| r.rhs).collect();
    let mut task = super::mosek_task(&rhs, t)?;
    task.append_afes(t as i64)?;
    for (i, row) in problem.rows.iter().enumerate() {
        let rhs = row.rhs as f64;
        match row.sense {
            Sense::Eq => task.put_con_bound(i as i32, Boundkey::FX, rhs, rhs)?,
            Sense::Le => (), // mosek_task already set the upper bound.
            Sense::Ge => task.put_con_bound(i as i32, Boundkey::LO, rhs, 0.)?,
        }
        for (j, &v) in row.a.iter().enumerate() {
            if v != 0 {
                task.put_aij(i as i32, j as i32, inner(n, j, v))?;
            }
        }
    }
    for (j, position) in lower(n).enumerate() {
        let index = j as i32;
        task.put_var_bound(index, Boundkey::FR, 0., 0.)?;
        task.put_c_j(index, -inner(n, j, problem.cost[j]))?;
        task.put_afe_f_entry(position as i64, index, scale(n, j))?;
    }
    let cone = task.append_svec_psd_cone_domain(t as i64)?;
    task.append_acc_seq(cone, 0, &vec![0.; t])?;
    task.optimize()?;
    let kind = Soltype::ITR;
    if !task.solution_def(kind)? {
        return Ok(None);
    }
    let (status, ray) = match task.get_sol_sta(kind)? {
        Solsta::OPTIMAL => ("OPTIMAL", false),
        Solsta::UNKNOWN => ("UNKNOWN", false),
        Solsta::PRIM_INFEAS_CER => ("PRIM_INFEAS_CER", true),
        Solsta::DUAL_INFEAS_CER => {
            let mut step = vec![0.; t];
            task.get_xx(kind, &mut step)?;
            return Ok(Some(Estimate::direction(step, "DUAL_INFEAS_CER")));
        }
        _ => return Ok(None),
    };
    let mut rows = vec![0.; problem.rows.len()];
    if !rows.is_empty() {
        task.get_y(kind, &mut rows)?;
    }
    // Both points and rays use the sign convention for maximization.
    for y in &mut rows {
        *y = -*y;
    }
    if ray {
        return Ok(Some(Estimate::Ray(Proposal {
            values: rows,
            status,
        })));
    }
    let mut values = vec![0.; t];
    task.get_xx(kind, &mut values)?;
    let mut packed = vec![0.; t];
    task.get_acc_dot_y(kind, 0, &mut packed)?;
    unpack(n, &mut packed, lower(n));
    values.extend(rows);
    values.extend(packed);
    Ok(Some(Estimate::Point(Proposal { values, status })))
}
