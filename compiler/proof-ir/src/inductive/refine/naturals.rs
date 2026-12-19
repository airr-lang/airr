//! Expose literals, natural casts and powers for Lean's standard Nat and Int instances.
//! The kernel still checks the original declarations and all conversions.
use super::*;

impl Attempt<'_> {
    // Fold small literals only. On overflow leave the unbounded Nat
    // expression alone. The emitted reflexivity proof checks the result.
    pub(super) fn small_literal(&mut self, term: Id) -> Result<Option<u64>> {
        let id = self.root(term)?;
        if let Part::Leaf(id) = self.parts[id]
            && let Expr::Nat(n) = &self.b.exprs[id.0]
        {
            return Ok(n.parse().ok());
        }
        Ok(None)
    }

    fn lookup_application(&self, mut term: ExprId, op: &str, args: &[ExprId]) -> bool {
        for &arg in args.iter().rev() {
            let Expr::App(f, x) = self.b.exprs[term.0] else {
                return false;
            };
            if !self.same_leaf(x, arg) {
                return false;
            }
            term = f;
        }
        matches!(self.b.exprs[term.0], Expr::Const(name, _) if self.global(op).ok() == Some(name))
    }

    // Init's positivity premises are often written k > 0. Keep the
    // standard LT instance and swap the operands to match source 0 < k.
    pub(super) fn nat_gt(&self, f: ExprId) -> Option<(ExprId, ExprId)> {
        let Expr::App(op, lhs) = self.b.exprs[f.0] else {
            return None;
        };
        let Expr::App(gt, inst) = self.b.exprs[op.0] else {
            return None;
        };
        (self.lookup_application(gt, "GT.gt", &[self.nat])
            && self.lookup_application(inst, "instLTNat", &[]))
        .then_some((inst, lhs))
    }

    pub(super) fn natural_notation(&mut self, f: ExprId, instance: ExprId) -> Result<Option<Id>> {
        if let Expr::App(_, int) = self.b.exprs[f.0]
            && self.b.is_int(int)
            && self.lookup_application(f, "Nat.cast", &[int])
            && self.lookup_application(instance, "instNatCastInt", &[])
        {
            return self
                .leaf(Expr::Const(self.global("Int.ofNat")?, Box::new([])))
                .map(Some);
        }
        if let Expr::App(_, int) = self.b.exprs[f.0]
            && self.b.is_int(int)
            && self.lookup_application(f, "Neg.neg", &[int])
            && self.lookup_application(instance, "Int.instNegInt", &[])
        {
            return self
                .leaf(Expr::Const(self.global("Int.neg")?, Box::new([])))
                .map(Some);
        }
        let Expr::App(op, arg) = self.b.exprs[instance.0] else {
            return Ok(None);
        };
        if matches!(self.b.exprs[arg.0], Expr::Nat(_))
            && self.lookup_application(op, "instOfNatNat", &[])
            && self.lookup_application(f, "OfNat.ofNat", &[self.nat, arg])
        {
            return self.push(Part::Leaf(arg)).map(Some);
        }
        if matches!(self.b.exprs[arg.0], Expr::Nat(_))
            && self.lookup_application(op, "instOfNat", &[])
            && let Expr::App(typed, _) = self.b.exprs[f.0]
            && let Expr::App(_, int) = self.b.exprs[typed.0]
            && self.b.is_int(int)
            && self.lookup_application(f, "OfNat.ofNat", &[int, arg])
        {
            let of_nat = self.leaf(Expr::Const(self.global("Int.ofNat")?, Box::new([])))?;
            let n = self.push(Part::Leaf(arg))?;
            return self.push(Part::App(of_nat, n)).map(Some);
        }
        if let Expr::App(pow, dict) = self.b.exprs[arg.0]
            && self.lookup_application(dict, "instNatPowNat", &[])
            && self.lookup_application(pow, "instPowNat", &[self.nat])
            && self.lookup_application(op, "instHPow", &[self.nat; 2])
            && self.lookup_application(f, "HPow.hPow", &[self.nat; 3])
        {
            return self
                .leaf(Expr::Const(self.global("Nat.pow")?, Box::new([])))
                .map(Some);
        }
        if let Expr::App(pow, dict) = self.b.exprs[arg.0]
            && let Expr::App(_, int) = self.b.exprs[pow.0]
            && self.b.is_int(int)
            && self.lookup_application(dict, "Int.instNatPow", &[])
            && self.lookup_application(pow, "instPowNat", &[int])
            && self.lookup_application(op, "instHPow", &[int, self.nat])
            && self.lookup_application(f, "HPow.hPow", &[int, self.nat, int])
        {
            return self
                .leaf(Expr::Const(self.global("Int.pow")?, Box::new([])))
                .map(Some);
        }
        Ok(None)
    }
}
