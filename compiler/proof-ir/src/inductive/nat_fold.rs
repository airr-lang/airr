//! A direct predecessor recursion. The step is postfix and cannot name any
//! function, including the one being defined. Previous is Nat.rec's result.
use super::*;

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub struct NatFold {
    pub base: String,
    pub step: Vec<NatStep>,
}

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub enum NatStep {
    Predecessor,
    Previous,
    Literal(String),
    Succ,
    Add,
    Mul,
}

impl Builder {
    pub(super) fn nat_fold(
        &mut self,
        name: NameId,
        fold: &NatFold,
        nat: UnaryIds,
        one: LevelId,
        add: ExprId,
        mul: ExprId,
    ) -> Result<()> {
        let rec = self.path("Nat.rec")?;
        let rec = self.node(Expr::Const(rec, Box::new([one])));
        let [n, k, ih] = ["n", "k", "ih"].map(|s| self.name(NameId(0), s));
        let arg = self.node(Expr::BVar(0));
        let pred = self.node(Expr::BVar(1));
        let motive = self.binder(n, nat.data, nat.data, BinderInfo::Default, true);
        let base = self.nat_literal(&fold.base)?;
        let mut stack = Vec::new();
        for op in &fold.step {
            let term = match op {
                NatStep::Predecessor => pred,
                NatStep::Previous => arg,
                NatStep::Literal(digits) => self.nat_literal(digits)?,
                NatStep::Succ => {
                    let x = stack.pop().context("missing successor argument")?;
                    self.apply(nat.succ, &[x])
                }
                NatStep::Add | NatStep::Mul => {
                    let y = stack.pop().context("missing right operand")?;
                    let x = stack.pop().context("missing left operand")?;
                    self.apply(if *op == NatStep::Add { add } else { mul }, &[x, y])
                }
            };
            stack.push(term);
        }
        ensure!(stack.len() == 1, "invalid Nat recursion step");
        let body = self.binder(ih, nat.data, stack[0], BinderInfo::Default, true);
        let step = self.binder(k, nat.data, body, BinderInfo::Default, true);
        let result = self.apply(rec, &[motive, base, step, arg]);
        let value = self.binder(n, nat.data, result, BinderInfo::Default, true);
        let ty = self.pi(n, nat.data, nat.data);
        self.declare(
            name,
            vec![],
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )
    }
}
