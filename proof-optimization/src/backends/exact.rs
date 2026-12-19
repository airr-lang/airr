//! Rational LP proposals. Convert the primal and dual together so a
//! certificate has one denominator, even when their bases differ.
use super::{LpCandidate, LpProposal, Objective, Problem};
use crate::lp::{LIMIT, gcd};
use symplex::linprog::{LpProblem, Q, feasible_nonneg, qi};

fn proposal(values: &[Q]) -> Option<LpProposal> {
    let mut denominator = 1;
    for v in values {
        let d = i64::try_from(v.denom()).ok()?;
        denominator = (denominator / gcd(denominator, d)).checked_mul(d)?;
        if denominator > LIMIT {
            return None;
        }
    }
    let numerators = values
        .iter()
        .map(|v| {
            let d = i64::try_from(v.denom()).ok()?;
            let n = i64::try_from(v.numer())
                .ok()?
                .checked_mul(denominator / d)?;
            (0..=LIMIT).contains(&n).then_some(n)
        })
        .collect::<Option<_>>()?;
    Some(LpProposal::Exact {
        denominator,
        numerators,
    })
}

pub(super) fn solve(problem: &Problem<'_>, objective: Objective<'_>) -> LpCandidate {
    let mut model = match objective {
        Objective::MinSum => LpProblem::minimize(vec![qi(1); problem.columns.len()]),
        Objective::MaxWithDual(c) => LpProblem::maximize(c.iter().copied().map(qi).collect()),
    };
    for (j, &rhs) in problem.goal.iter().enumerate() {
        let row = problem.columns.iter().map(|col| qi(col[j])).collect();
        model = model.le(row, qi(rhs));
    }
    let mut result = model.solve().map_err(|e| e.to_string())?;
    if !result.is_optimal() || result.x.len() != problem.columns.len() {
        return Ok(None);
    }
    if matches!(objective, Objective::MaxWithDual(_)) {
        result.x.extend(result.duals);
    }
    Ok(proposal(&result.x))
}

pub(super) fn farkas(rows: &[&[i64]]) -> LpCandidate {
    let equations: Vec<_> = (0..rows[0].len())
        .map(|j| rows.iter().map(|row| qi(row[j])).collect())
        .collect();
    let mut rhs = vec![qi(0); equations.len()];
    rhs[0] = qi(1);
    let weights = feasible_nonneg(&equations, &rhs).map_err(|e| e.to_string())?;
    Ok(weights.and_then(|w| proposal(&w)))
}
