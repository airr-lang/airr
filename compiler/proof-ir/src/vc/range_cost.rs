//! Conditional cost theorems for a range of linear charges. The caller
//! supplies the coefficient in the step and the one in the proposed
//! closed form separately. No fact about a particular program is assumed.
use super::contracts;
use anyhow::Result;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug, serde::Serialize)]
pub struct RangeCost {
    pub exact: usize,
    pub upper: usize,
}

impl RangeCost {
    /// From C(0) = 0 and C(n+1) = C(n) + k*n derive
    /// C(n) = k*(n*(n-1)/2). Check the corresponding inequalities for
    /// the second counter. These are separate from the source-to-step link.
    pub fn check(self, proposed: Self) -> Result<()> {
        self.check_series(proposed, false).map(|_| ())
    }

    pub(super) fn check_series(self, proposed: Self, may_stop: bool) -> Result<String> {
        let env = contracts::instantiate(self, proposed, may_stop)?;
        let roots = ["vcComparisons", "vcSwaps"];
        contracts::check(&env, &roots)?;
        contracts::fingerprint(&env, &roots)
    }
}
