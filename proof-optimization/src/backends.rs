use crate::{lp::Problem, matrix::Program, spectral::Spectral, squares::Quadratic};

#[cfg(feature = "symplex")]
mod exact;
#[cfg(any(feature = "clarabel-sdp", feature = "mosek"))]
mod matrix;

pub struct Proposal {
    pub values: Vec<f64>,
    pub status: &'static str,
}

type Candidate = Result<Option<Proposal>, String>;
type LorentzSolver = fn(&Problem<'_>, &[i64]) -> Candidate;

pub(crate) enum LpProposal {
    Numerical(Proposal),
    #[cfg(feature = "symplex")]
    Exact {
        denominator: i64,
        numerators: Vec<i64>,
    },
}

pub(crate) type LpCandidate = Result<Option<LpProposal>, String>;

enum LpSolver {
    #[cfg(any(feature = "clarabel", feature = "feasible", feature = "mosek"))]
    Numerical(fn(&Problem<'_>, Objective<'_>) -> Candidate),
    #[cfg(feature = "symplex")]
    Symplex,
}

impl LpProposal {
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum DiskOutput {
    Primal,
    // Both adapters return [x, y, lower_x, lower_y, cone_t, cone_x, cone_y].
    PrimalDual,
}

#[derive(Clone, Copy)]
enum Objective<'a> {
    MinSum,
    // Maximize the objective and append the nonnegative row
    // multipliers after the primal variables, in original constraint order.
    MaxWithDual(&'a [i64]),
}

#[cfg(any(feature = "clarabel", feature = "feasible", feature = "mosek"))]
impl Objective<'_> {
    fn cost(self, i: usize) -> f64 {
        match self {
            Self::MinSum => 1.,
            Self::MaxWithDual(c) => -(c[i] as f64),
        }
    }
}

pub struct Backend {
    pub name: &'static str,
    lp: LpSolver,
    pub socp: Option<fn(&Quadratic) -> Candidate>,
    pub sdp: Option<fn(&Quadratic) -> Candidate>,
    pub spectral: Option<fn(Spectral) -> Candidate>,
    pub matrix: Option<fn(Program<'_>) -> crate::matrix::Candidate>,
    pub disk: Option<fn(i64, i64, DiskOutput) -> Candidate>,
    pub lorentz: Option<LorentzSolver>,
}

impl Backend {
    fn propose(&self, problem: &Problem<'_>, objective: Objective<'_>) -> LpCandidate {
        match self.lp {
            #[cfg(any(feature = "clarabel", feature = "feasible", feature = "mosek"))]
            LpSolver::Numerical(solve) => {
                solve(problem, objective).map(|p| p.map(LpProposal::Numerical))
            }
            #[cfg(feature = "symplex")]
            LpSolver::Symplex => exact::solve(problem, objective),
        }
    }

    pub fn solve(&self, problem: &Problem<'_>) -> LpCandidate {
        self.propose(problem, Objective::MinSum)
    }

    pub fn maximize(&self, problem: &Problem<'_>, objective: &[i64]) -> LpCandidate {
        if objective.len() != problem.columns.len() {
            return Err("wrong LP objective dimension".into());
        }
        self.propose(problem, Objective::MaxWithDual(objective))
    }

    // For c + Ax <= 0, seek nonnegative weights with wA = 0 and wc >= 1.
    // Normalize wc to 1 when the solver supports exact equalities.
    pub(crate) fn farkas(&self, rows: &[&[i64]]) -> LpCandidate {
        #[cfg(feature = "symplex")]
        if matches!(self.lp, LpSolver::Symplex) {
            return exact::farkas(rows);
        }
        if rows.iter().any(|r| r.contains(&i64::MIN)) {
            return Ok(None);
        }
        let columns: Vec<_> = rows
            .iter()
            .map(|r| {
                let mut col = vec![-r[0]];
                col.extend(r[1..].iter().flat_map(|&x| [x, -x]));
                col
            })
            .collect();
        let mut goal = vec![0; columns[0].len()];
        goal[0] = -1;
        self.solve(&Problem {
            goal: &goal,
            columns: columns.iter().map(Vec::as_slice).collect(),
        })
    }
}

pub const BACKENDS: &[Backend] = &[
    #[cfg(feature = "clarabel")]
    Backend {
        name: "clarabel",
        lp: LpSolver::Numerical(clarabel_lp),
        socp: Some(clarabel_socp),
        disk: Some(clarabel_disk),
        lorentz: Some(clarabel_lorentz),
        #[cfg(feature = "clarabel-sdp")]
        sdp: Some(clarabel_sdp),
        #[cfg(not(feature = "clarabel-sdp"))]
        sdp: None,
        #[cfg(feature = "clarabel-sdp")]
        spectral: Some(clarabel_spectral),
        #[cfg(not(feature = "clarabel-sdp"))]
        spectral: None,
        #[cfg(feature = "clarabel-sdp")]
        matrix: Some(matrix::clarabel_matrix),
        #[cfg(not(feature = "clarabel-sdp"))]
        matrix: None,
    },
    #[cfg(feature = "feasible")]
    Backend {
        name: "feasible",
        lp: LpSolver::Numerical(feasible_lp),
        socp: None,
        sdp: None,
        spectral: None,
        matrix: None,
        disk: None,
        lorentz: None,
    },
    #[cfg(feature = "mosek")]
    Backend {
        name: "mosek",
        lp: LpSolver::Numerical(mosek_lp),
        socp: Some(mosek_socp),
        sdp: Some(mosek_sdp),
        spectral: Some(mosek_spectral),
        matrix: Some(matrix::mosek_matrix),
        disk: Some(mosek_disk),
        lorentz: Some(mosek_lorentz),
    },
    #[cfg(feature = "symplex")]
    Backend {
        name: "symplex",
        lp: LpSolver::Symplex,
        socp: None,
        sdp: None,
        spectral: None,
        matrix: None,
        disk: None,
        lorentz: None,
    },
];

// Minimize -a*x - b*y with nonnegative coordinates and (1,x,y)
// in the Lorentz cone. The objective value is unknown to the caller.
#[cfg(feature = "clarabel")]
fn clarabel_disk(a: i64, b: i64, output: DiskOutput) -> Candidate {
    use clarabel::{algebra::CscMatrix, solver::*};
    let matrix = CscMatrix::new(5, 2, vec![0, 2, 4], vec![0, 3, 1, 4], vec![-1.; 4]);
    clarabel_solve(
        matrix,
        &[0., 0., 1., 0., 0.],
        &[NonnegativeConeT(2), SecondOrderConeT(3)],
        &[-(a as f64), -(b as f64)],
        if output == DiskOutput::PrimalDual {
            5
        } else {
            0
        },
    )
}

#[cfg(feature = "clarabel")]
fn clarabel_lp(problem: &Problem<'_>, objective: Objective<'_>) -> Candidate {
    clarabel_rows(problem, objective, false)
}

#[cfg(feature = "clarabel")]
fn clarabel_lorentz(problem: &Problem<'_>, cost: &[i64]) -> Candidate {
    clarabel_rows(problem, Objective::MaxWithDual(cost), true)
}

#[cfg(feature = "clarabel")]
fn clarabel_rows(problem: &Problem<'_>, objective: Objective<'_>, lorentz: bool) -> Candidate {
    use clarabel::{algebra::CscMatrix, solver::*};

    let n = problem.columns.len();
    let m = problem.goal.len();
    let mut pointers = vec![0];
    let mut rows = vec![];
    let mut values = vec![];
    for (i, col) in problem.columns.iter().enumerate() {
        for (j, &c) in col.iter().enumerate() {
            if c != 0 {
                rows.push(j);
                values.push(c as f64);
            }
        }
        // The last n slacks are the primal vector itself.
        rows.push(m + i);
        values.push(-1.0);
        pointers.push(rows.len());
    }
    let a = CscMatrix::new(m + n, n, pointers, rows, values);
    let mut b: Vec<_> = problem.goal.iter().map(|&v| v as f64).collect();
    b.resize(m + n, 0.0);
    let cost: Vec<_> = (0..n).map(|i| objective.cost(i)).collect();
    // Reconstruct the cone slack from user rows and multipliers.
    let rows = if matches!(objective, Objective::MaxWithDual(_)) {
        m
    } else {
        0
    };
    if lorentz {
        clarabel_solve(
            a,
            &b,
            &[NonnegativeConeT(m), SecondOrderConeT(n)],
            &cost,
            rows,
        )
    } else {
        clarabel_solve(a, &b, &[NonnegativeConeT(m + n)], &cost, rows)
    }
}

#[cfg(feature = "clarabel")]
fn clarabel_socp(problem: &Quadratic) -> Candidate {
    use clarabel::{algebra::CscMatrix, solver::*};

    // Two diagonal allocations a,b per pair. Clarabel uses A x + s = rhs.
    // The slack for the three cone rows is (a+b, a-b, cross).
    let m = problem.diagonal.len();
    let mut b: Vec<_> = problem.diagonal.iter().map(|&v| v as f64).collect();
    let mut cones = vec![NonnegativeConeT(m + problem.premises.len())];
    b.resize(m + problem.premises.len(), 0.);
    let mut pointers = vec![0];
    let mut rows = vec![];
    let mut values = vec![];
    for pair in &problem.pairs {
        let row = b.len();
        for (i, sign) in [(pair.i, -1.0), (pair.j, 1.0)] {
            rows.extend([i, row, row + 1]);
            values.extend([1.0, -1.0, sign]);
            pointers.push(rows.len());
        }
        b.extend([0.0, 0.0, pair.cross as f64]);
        cones.push(SecondOrderConeT(3));
    }
    for (k, premise) in problem.premises.iter().enumerate() {
        for (i, &c) in premise.iter().enumerate() {
            if c != 0 {
                rows.push(i);
                values.push(c as f64);
            }
        }
        rows.push(m + k);
        values.push(-1.);
        for (pair_idx, pair) in problem.pairs.iter().enumerate() {
            for &(column, c) in &pair.shifts {
                if column == k {
                    rows.push(m + problem.premises.len() + 3 * pair_idx + 2);
                    values.push(c as f64);
                }
            }
        }
        pointers.push(rows.len());
    }
    let a = CscMatrix::new(b.len(), pointers.len() - 1, pointers, rows, values);
    let cost = vec![1.; a.n];
    clarabel_solve(a, &b, &cones, &cost, 0)
}

// The three free coordinates are the actual matrix entries x,y,z.
// Only the PSD rows use svec, so a cost coefficient of -2*b is required.
#[cfg(feature = "clarabel-sdp")]
fn clarabel_spectral(Spectral { u, v, a, b, c }: Spectral) -> Candidate {
    use clarabel::{algebra::CscMatrix, solver::*};
    let matrix = CscMatrix::new(
        4,
        3,
        vec![0, 2, 3, 5],
        vec![0, 1, 2, 0, 3],
        vec![u as f64, -1., -std::f64::consts::SQRT_2, v as f64, -1.],
    );
    let mut result = clarabel_solve(
        matrix,
        &[1., 0., 0., 0.],
        &[ZeroConeT(1), PSDTriangleConeT(2)],
        &[-(a as f64), -2. * b as f64, -(c as f64)],
        4,
    )?;
    if let Some(proposal) = &mut result {
        // [x,y,z, t, S_11, sqrt(2)*S_12, S_22]
        proposal.values[5] /= std::f64::consts::SQRT_2;
    }
    Ok(result)
}

// Variables are diag(Q) followed by nonnegative premise multipliers.
// For affine forms 2 Q_ij = cross_ij. Minimize the multiplier sum subject
// to Q PSD and diag(Q) + P lambda = goal. For binary quartics the middle
// diagonal t is free, so minimize t subject to 2 Q_02 = c_2 - t.
#[cfg(feature = "clarabel-sdp")]
fn clarabel_sdp(problem: &Quadratic) -> Candidate {
    use clarabel::{algebra::CscMatrix, solver::*};
    let n = problem.diagonal.len();
    let m = problem.premises.len();
    let eq = n - usize::from(problem.quartic);
    let mut cones = vec![ZeroConeT(eq)];
    if m > 0 {
        cones.push(NonnegativeConeT(m));
    }
    cones.push(PSDTriangleConeT(n));
    // Upper triangle by columns, off-diagonal entries scaled by sqrt(2).
    let index = |i, j| eq + m + j * (j + 1) / 2 + i;
    let mut b: Vec<_> = problem.diagonal.iter().map(|&v| v as f64).collect();
    if problem.quartic {
        b.remove(1);
    }
    b.resize(eq + m + n * (n + 1) / 2, 0.);
    for pair in &problem.pairs {
        b[index(pair.i, pair.j)] = pair.cross as f64 / std::f64::consts::SQRT_2;
    }
    let mut pointers = vec![0];
    let mut rows = vec![];
    let mut values = vec![];
    let mut cost = vec![0.; n];
    let mut row = 0;
    for i in 0..n {
        if problem.quartic && i == 1 {
            rows.extend([index(1, 1), index(0, 2)]);
            values.extend([-1., std::f64::consts::FRAC_1_SQRT_2]);
            cost[1] = 1.;
        } else {
            rows.extend([row, index(i, i)]);
            values.extend([1., -1.]);
            row += 1;
        }
        pointers.push(rows.len());
    }
    for (k, premise) in problem.premises.iter().enumerate() {
        for (i, &c) in premise.iter().enumerate() {
            if c != 0 {
                rows.push(i);
                values.push(c as f64);
            }
        }
        rows.push(eq + k);
        values.push(-1.);
        // Pairs are stored by row, but CSC expects increasing cone rows.
        let mut shifts = Vec::new();
        for pair in &problem.pairs {
            for &(column, c) in &pair.shifts {
                if column == k {
                    shifts.push((index(pair.i, pair.j), c));
                }
            }
        }
        shifts.sort_unstable();
        for (j, c) in shifts {
            rows.push(j);
            values.push(c as f64 / std::f64::consts::SQRT_2);
        }
        pointers.push(rows.len());
    }
    let a = CscMatrix::new(b.len(), n + m, pointers, rows, values);
    cost.resize(n + m, 1.);
    clarabel_solve(a, &b, &cones, &cost, 0)
}

#[cfg(feature = "clarabel")]
fn clarabel_solve(
    a: clarabel::algebra::CscMatrix<f64>,
    b: &[f64],
    cones: &[clarabel::solver::SupportedConeT<f64>],
    cost: &[f64],
    dual_rows: usize,
) -> Candidate {
    use clarabel::solver::SolverStatus;
    let solution = clarabel_solution(a, b, cones, cost)?;
    let status = match solution.status {
        SolverStatus::Solved => "Solved",
        SolverStatus::AlmostSolved => "AlmostSolved",
        _ => return Ok(None),
    };
    let mut values = solution.x;
    values.extend_from_slice(&solution.z[..dual_rows]);
    Ok(Some(Proposal { values, status }))
}

#[cfg(feature = "clarabel")]
fn clarabel_solution(
    a: clarabel::algebra::CscMatrix<f64>,
    b: &[f64],
    cones: &[clarabel::solver::SupportedConeT<f64>],
    cost: &[f64],
) -> Result<clarabel::solver::DefaultSolution<f64>, String> {
    use clarabel::{algebra::CscMatrix, solver::*};
    let n = a.n;
    let settings = DefaultSettings {
        verbose: false,
        max_threads: 1,
        ..Default::default()
    };
    let mut solver = DefaultSolver::new(&CscMatrix::zeros((n, n)), cost, &a, b, cones, settings)
        .map_err(|e| e.to_string())?;
    solver.solve();
    Ok(solver.solution)
}

#[cfg(feature = "feasible")]
fn feasible_lp(problem: &Problem<'_>, objective: Objective<'_>) -> Candidate {
    use feasible::{LinExpr, Model, Options, Sense};

    let mut model = Model::new(Sense::Minimize);
    let vars: Vec<_> = problem
        .columns
        .iter()
        .enumerate()
        .map(|(i, _)| model.add_var(0.0.., objective.cost(i)))
        .collect();
    for (j, &bound) in problem.goal.iter().enumerate() {
        let lhs = problem
            .columns
            .iter()
            .zip(&vars)
            .filter(|(col, _)| col[j] != 0)
            .map(|(col, &var)| var * col[j] as f64)
            .sum::<LinExpr>();
        model.add_constr(lhs, ..=bound as f64);
    }
    let options = Options::default().threads(1);
    // Eliminating nearly dependent rows can lose a feasibility
    // constraint. Retry the original LP before abandoning the search.
    let outcome = model
        .solve(&options)
        .or_else(|e| match e {
            feasible::Error::Numerical(_) => model.solve(&options.presolve(false)),
            _ => Err(e),
        })
        .map_err(|e| e.to_string())?;
    Ok(outcome.solution().and_then(|s| {
        let mut values: Vec<_> = vars.iter().map(|&var| s[var]).collect();
        if matches!(objective, Objective::MaxWithDual(_)) {
            // For a minimization with upper bounds the shadow prices are
            // nonpositive. Negate them to recover the maximization dual.
            values.extend(s.duals()?.iter().map(|v| -v));
        }
        Some(Proposal {
            values,
            status: "solution",
        })
    }))
}

#[cfg(feature = "mosek")]
fn mosek_task(goal: &[i64], n: usize) -> Result<mosek::Task, String> {
    use mosek::{Boundkey, Iparam, Objsense, Task};
    let mut task = Task::new().ok_or("cannot create MOSEK task")?;
    task.put_int_param(Iparam::NUM_THREADS, 1)?;
    task.append_cons(goal.len() as i32)?;
    task.append_vars(n as i32)?;
    for (j, &bound) in goal.iter().enumerate() {
        task.put_con_bound(j as i32, Boundkey::UP, 0.0, bound as f64)?;
    }
    for i in 0..n as i32 {
        task.put_var_bound(i, Boundkey::LO, 0.0, 0.0)?;
        task.put_c_j(i, 1.0)?;
    }
    task.put_obj_sense(Objsense::MINIMIZE)?;
    Ok(task)
}

#[cfg(feature = "mosek")]
fn mosek_disk(a: i64, b: i64, output: DiskOutput) -> Candidate {
    let mut task = mosek_task(&[], 2)?;
    task.put_c_j(0, -(a as f64))?;
    task.put_c_j(1, -(b as f64))?;
    let cone = task.append_quadratic_cone_domain(3)?;
    task.append_afes(3)?;
    task.put_afe_g(0, 1.)?;
    task.put_afe_f_entry(1, 0, 1.)?;
    task.put_afe_f_entry(2, 1, 1.)?;
    task.append_acc_seq(cone, 0, &[0.; 3])?;
    mosek_solve(
        task,
        match output {
            DiskOutput::Primal => MosekOutput::Primal,
            DiskOutput::PrimalDual => MosekOutput::Disk,
        },
    )
}

#[cfg(feature = "mosek")]
fn mosek_lp(problem: &Problem<'_>, objective: Objective<'_>) -> Candidate {
    let task = mosek_rows(problem)?;
    mosek_objective(task, objective)
}

#[cfg(feature = "mosek")]
fn mosek_lorentz(problem: &Problem<'_>, cost: &[i64]) -> Candidate {
    let mut task = mosek_rows(problem)?;
    let n = cost.len();
    task.append_afes(n as i64)?;
    for i in 0..n {
        task.put_var_bound(i as i32, mosek::Boundkey::FR, 0., 0.)?;
        task.put_afe_f_entry(i as i64, i as i32, 1.)?;
    }
    let cone = task.append_quadratic_cone_domain(n as i64)?;
    task.append_acc_seq(cone, 0, &vec![0.; n])?;
    mosek_objective(task, Objective::MaxWithDual(cost))
}

#[cfg(feature = "mosek")]
fn mosek_rows(problem: &Problem<'_>) -> Result<mosek::Task, String> {
    let mut task = mosek_task(problem.goal, problem.columns.len())?;
    for (i, col) in problem.columns.iter().enumerate() {
        let (rows, values): (Vec<_>, Vec<_>) = col
            .iter()
            .enumerate()
            .filter(|&(_, &c)| c != 0)
            .map(|(j, &c)| (j as i32, c as f64))
            .unzip();
        task.put_a_col(i as i32, &rows, &values)?;
    }
    Ok(task)
}

#[cfg(feature = "mosek")]
fn mosek_objective(mut task: mosek::Task, objective: Objective<'_>) -> Candidate {
    let output = match objective {
        Objective::MinSum => MosekOutput::Primal,
        Objective::MaxWithDual(cost) => {
            for i in 0..cost.len() {
                task.put_c_j(i as i32, objective.cost(i))?;
            }
            MosekOutput::PrimalDual
        }
    };
    mosek_solve(task, output)
}

#[cfg(feature = "mosek")]
fn mosek_socp(problem: &Quadratic) -> Candidate {
    let offset = 2 * problem.pairs.len();
    let mut task = mosek_task(&problem.diagonal, offset + problem.premises.len())?;
    for (k, premise) in problem.premises.iter().enumerate() {
        for (i, &c) in premise.iter().enumerate() {
            if c != 0 {
                task.put_aij(i as i32, (offset + k) as i32, c as f64)?;
            }
        }
    }
    let cone = task.append_quadratic_cone_domain(3)?;
    task.append_afes(3 * problem.pairs.len() as i64)?;
    for (k, pair) in problem.pairs.iter().enumerate() {
        let row = 3 * k as i64;
        let a = 2 * k as i32;
        let b = a + 1;
        task.put_aij(pair.i as i32, a, 1.0)?;
        task.put_aij(pair.j as i32, b, 1.0)?;
        task.put_afe_f_entry(row, a, 1.0)?;
        task.put_afe_f_entry(row, b, 1.0)?;
        task.put_afe_f_entry(row + 1, a, 1.0)?;
        task.put_afe_f_entry(row + 1, b, -1.0)?;
        task.put_afe_g(row + 2, pair.cross as f64)?;
        for &(col, c) in &pair.shifts {
            task.put_afe_f_entry(row + 2, (offset + col) as i32, -c as f64)?;
        }
        task.append_acc_seq(cone, row, &[0.0; 3])?;
    }
    mosek_solve(task, MosekOutput::Primal)
}

#[cfg(feature = "mosek")]
fn mosek_sdp(problem: &Quadratic) -> Candidate {
    use mosek::Boundkey;
    let n = problem.diagonal.len();
    let size = (n * (n + 1) / 2) as i64;
    let mut goal = problem.diagonal.clone();
    if problem.quartic {
        goal.remove(1);
    }
    let mut task = mosek_task(&goal, n + problem.premises.len())?;
    task.append_afes(size)?;
    // MOSEK stacks the lower triangle by columns. Q is symmetric and
    // the input pair (i,j) with i <= j occupies row j of column i.
    let index = |i: usize, j: usize| (i * (2 * n - i - 1) / 2 + j) as i64;
    let mut row = 0;
    for (i, &v) in problem.diagonal.iter().enumerate() {
        if problem.quartic && i == 1 {
            task.put_afe_f_entry(index(0, 2), 1, -std::f64::consts::FRAC_1_SQRT_2)?;
        } else {
            task.put_con_bound(row, Boundkey::FX, v as f64, v as f64)?;
            task.put_aij(row, i as i32, 1.)?;
            task.put_c_j(i as i32, 0.)?;
            row += 1;
        }
        task.put_afe_f_entry(index(i, i), i as i32, 1.)?;
    }
    for (k, premise) in problem.premises.iter().enumerate() {
        for (i, &c) in premise.iter().enumerate() {
            if c != 0 {
                task.put_aij(i as i32, (n + k) as i32, c as f64)?;
            }
        }
    }
    for pair in &problem.pairs {
        task.put_afe_g(
            index(pair.i, pair.j),
            pair.cross as f64 / std::f64::consts::SQRT_2,
        )?;
        for &(col, c) in &pair.shifts {
            task.put_afe_f_entry(
                index(pair.i, pair.j),
                (n + col) as i32,
                -c as f64 / std::f64::consts::SQRT_2,
            )?;
        }
    }
    let cone = task.append_svec_psd_cone_domain(size)?;
    task.append_acc_seq(cone, 0, &vec![0.; size as usize])?;
    mosek_solve(task, MosekOutput::Sdp)
}

#[cfg(feature = "mosek")]
fn mosek_spectral(Spectral { u, v, a, b, c }: Spectral) -> Candidate {
    use mosek::Boundkey;
    let mut task = mosek_task(&[1], 3)?;
    task.put_con_bound(0, Boundkey::FX, 1., 1.)?;
    task.put_aij(0, 0, u as f64)?;
    task.put_aij(0, 2, v as f64)?;
    task.append_afes(3)?;
    for (i, coefficient) in [-a, -2 * b, -c].into_iter().enumerate() {
        // In particular, the off-diagonal entry is allowed to be negative.
        task.put_var_bound(i as i32, Boundkey::FR, 0., 0.)?;
        task.put_c_j(i as i32, coefficient as f64)?;
        let scale = if i == 1 { std::f64::consts::SQRT_2 } else { 1. };
        task.put_afe_f_entry(i as i64, i as i32, scale)?;
    }
    let cone = task.append_svec_psd_cone_domain(3)?;
    task.append_acc_seq(cone, 0, &[0.; 3])?;
    mosek_solve(task, MosekOutput::Spectral)
}

#[cfg(feature = "mosek")]
enum MosekOutput {
    Primal,
    PrimalDual,
    Disk,
    Sdp,
    Spectral,
}

#[cfg(feature = "mosek")]
fn mosek_solve(mut task: mosek::Task, output: MosekOutput) -> Candidate {
    use mosek::{Solsta, Soltype};
    task.optimize()?;
    for kind in [Soltype::BAS, Soltype::ITR] {
        if matches!(output, MosekOutput::Disk | MosekOutput::Spectral) && kind != Soltype::ITR {
            continue;
        }
        if !task.solution_def(kind)? {
            continue;
        }
        let status = match task.get_sol_sta(kind)? {
            Solsta::OPTIMAL => "OPTIMAL",
            // A singular SDP may terminate before MOSEK can certify
            // optimality. Use the iterate only to suggest rational entries.
            Solsta::UNKNOWN
                if matches!(output, MosekOutput::Sdp | MosekOutput::Spectral)
                    && kind == Soltype::ITR =>
            {
                "UNKNOWN"
            }
            _ => continue,
        };
        let mut values = vec![0.0; task.get_num_var()? as usize];
        task.get_xx(kind, &mut values)?;
        if matches!(output, MosekOutput::PrimalDual) {
            let n = values.len();
            values.resize(n + task.get_num_con()? as usize, 0.);
            task.get_suc(kind, &mut values[n..])?;
        } else if matches!(output, MosekOutput::Disk) {
            let mut lower = [0.; 2];
            let mut cone = [0.; 3];
            task.get_slx(kind, &mut lower)?;
            task.get_acc_dot_y(kind, 0, &mut cone)?;
            values.extend(lower);
            values.extend(cone);
        } else if matches!(output, MosekOutput::Spectral) {
            let mut row = [0.];
            let mut cone = [0.; 3];
            task.get_y(kind, &mut row)?;
            task.get_acc_dot_y(kind, 0, &mut cone)?;
            // MOSEK's equality multiplier is for the negated objective.
            values.extend([
                -row[0],
                cone[0],
                cone[1] / std::f64::consts::SQRT_2,
                cone[2],
            ]);
        }
        return Ok(Some(Proposal { values, status }));
    }
    Ok(None)
}
