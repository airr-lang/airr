//! Conditional cost theorems for a range of linear charges. The caller
//! supplies the coefficient in the step and the one in the proposed
//! closed form separately. No fact about a particular program is assumed.
use crate::{Declaration, Expr, ExprId, Kind, Name, NameId, Pending};
use anyhow::{Context, Result, ensure};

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
        self.check_series(proposed, false)
    }

    pub(super) fn check_series(self, proposed: Self, may_stop: bool) -> Result<()> {
        let mut env = Pending::read(include_bytes!("range_cost.ndjson").as_slice())?;
        instantiate(
            &mut env,
            "vcComparisons",
            may_stop,
            self.exact,
            proposed.exact,
        )?;
        instantiate(&mut env, "vcSwaps", true, self.upper, proposed.upper)?;
        let mut lib = env.library(Default::default());
        for root in ["vcComparisons", "vcSwaps"] {
            let checked = lib.check_named(root, true)?;
            let report = checked.axiom_report();
            ensure!(report.allowed.is_empty() && report.used.is_some_and(|a| a.is_empty()));
        }
        Ok(())
    }
}

fn instantiate(
    env: &mut Pending,
    root: &str,
    upper: bool,
    rate: usize,
    total: usize,
) -> Result<()> {
    let constant = |name| -> Result<_> {
        let d = env
            .find(&format!("RangeCost.{name}"))
            .context("missing cost declaration")?;
        Ok(Expr::Const(d.name, Box::new([])))
    };
    let (relation_ty, rule) = if upper {
        (constant("Upper")?, constant("upperRange")?)
    } else {
        (constant("Exact")?, constant("exactRange")?)
    };
    let mut node = |value| {
        let id = ExprId(env.exprs.len());
        env.exprs.push(value);
        id
    };
    let rate = node(Expr::Nat(rate.to_string().into()));
    let total = node(Expr::Nat(total.to_string().into()));
    let target = node(relation_ty);
    let target = node(Expr::App(target, rate));
    let ty = node(Expr::App(target, total));
    let rule = node(rule);
    let value = node(Expr::App(rule, rate));
    let (index, fresh) = env.names.insert_full(Name::Str(NameId(0), root.into()));
    ensure!(fresh, "duplicate cost target");
    let name = NameId(index);
    env.declarations.insert(
        name,
        Declaration {
            name,
            ty,
            line: 1,
            level_params: vec![],
            kind: Kind::Theorem {
                all: vec![name],
                value,
            },
        },
    );
    Ok(())
}
