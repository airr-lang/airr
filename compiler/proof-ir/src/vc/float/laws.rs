//! Universal VCs over arbitrary magnitudes, split only by sign and class.
//! These exercise the very same formulas installed in program verification.
use super::*;

fn prove(vc: &mut Conditions, facts: &[V], claim: V) {
    vc.goals.clear();
    vc.push(1, 1, "float model", facts, &claim);
    let goal = vc.validated().unwrap();
    let proof = goal
        .prove(0)
        .unwrap_or_else(|e| panic!("{e:#}: {facts:?} |- {claim:?}"));
    goal.verify(0, &proof).unwrap();
}

fn signed(m: &V, negative: bool) -> V {
    if negative {
        V::from(-1).minus(m)
    } else {
        m.clone()
    }
}
