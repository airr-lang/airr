//! The equation for a decreasing binary function is a theorem, not an
//! unfolding rule. The two sides start WellFounded.Nat.fix with different
//! amounts of fuel. Prove that all sufficient amounts give the same result.
use super::*;
use crate::primitive::{level, term};

impl Builder {
    /// For f::eq_succ(k, x), k is the predecessor of the decreasing
    /// argument and x is the other argument, in either declaration order.
    pub(super) fn tail_equation(
        &mut self,
        name: NameId,
        tail: &NatTail,
        ids: UnaryIds,
        [motive, identity, step]: [ExprId; 3],
    ) -> Result<()> {
        let UnaryIds {
            data: nat,
            zero,
            succ,
        } = ids;
        let [v0, v1] = [0, 1].map(|i| self.var(i));
        let base = self.nat_body(&tail.base, zero, v0)?;
        let base = self.lambda("x", nat, base);
        // Given predecessor k and the other argument x, compute the next
        // pair and the proof that its measure is smaller than succ k.
        let current = self.apply(succ, &[v1]);
        let next = self.nat_body(&tail.next, current, v0)?;
        let positive = self.nat_call("Nat.zero_lt_succ", &[], &[v1])?;
        let (smaller, bound) = if let Some(dividend) = &tail.dividend {
            let a = self.nat_body(dividend, current, v0)?;
            let r = self.nat_call("Nat.mod", &[], &[a, current])?;
            let h = self.nat_call("Nat.mod_lt", &[], &[a, current, positive])?;
            (r, h)
        } else {
            (zero, positive)
        };
        let [dec, arg, less] = [smaller, next, bound].map(|body| {
            let fun = self.lambda("x", nat, body);
            self.lambda("k", nat, fun)
        });
        let f = self.node(Expr::Const(name, Box::new([])));
        let apply = |b: &mut Self, k, x| {
            if tail.measure_first {
                b.apply(f, &[k, x])
            } else {
                b.apply(f, &[x, k])
            }
        };
        let lhs = apply(self, current, v0);
        let rhs = apply(self, smaller, next);
        let (ty, value) = self.with_terms(|m| {
            let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = m.vars();
            let go = term!(m,("WellFounded.Nat.fix.go" [1 1] nat motive identity step));
            let eq = term!(m,("Eq" [1] nat));
            let lt = term!(m, "Nat.lt");
            let same = term!(m,(fun [nat nat nat (lt v0 v2) (lt v1 v2) nat]
                (eq (go v5 v3 v2 v0) (go v4 v3 v1 v0))));
            let compare = term!(m,(fun [nat nat nat] (pi [(lt v0 v2) (lt v1 v2) nat]
                (same v5 v4 v3 v2 v1 v0))));
            // Induct on the first fuel t and split on the second fuel s.
            let outer = term!(m,(fun [nat] (pi [nat nat] (compare v2 v1 v0))));
            let no_left = term!(m,(fun [nat nat (lt v0 zero) (lt v1 v2) nat]
                ("False.elim" [0] (same zero v4 v3 v2 v1 v0) ("Nat.not_lt_zero" v3 v2))));
            // Context: t, ih. Both zero-fuel branches are impossible.
            let inner = term!(m,(fun [nat] (pi [nat] (compare (succ v3) v1 v0))));
            let no_right = term!(m,(fun [nat (lt v0 (succ v2)) (lt v1 zero) nat]
                ("False.elim" [0] (same (succ v5) zero v3 v2 v1 v0) ("Nat.not_lt_zero" v3 v1))));
            // Context: t, ih, s, _. At measure zero both sides compute the
            // base expression. At a successor they take the same tail call.
            let cases = term!(m,(fun [nat] (compare (succ v4) (succ v2) v0)));
            let done = term!(m,(fun [(lt zero (succ v3)) (lt zero (succ v2)) nat]
                ("Eq.refl" [1] nat (base v0))));
            // Context: t, ih, s, _, k, _, ht, hs, x.
            let r = term!(m,(dec v4 v0));
            let ht = term!(m,("Nat.lt_of_lt_of_le" r (succ v4) v8 (less v4 v0)
                ("Nat.le_of_lt_succ" (succ v4) v8 v2)));
            let hs = term!(m,("Nat.lt_of_lt_of_le" r (succ v4) v6 (less v4 v0)
                ("Nat.le_of_lt_succ" (succ v4) v6 v1)));
            let again = term!(m,(fun [nat (compare (succ v4) (succ v2) v0) (lt (succ v1) (succ v5))
                (lt (succ v2) (succ v4)) nat] (v7 v6 r ht hs (arg v4 v0))));
            let stable = term!(m,("Nat.rec" [0] outer no_left
                (fun [nat (outer v0)] ("Nat.rec" [0] inner no_right
                    (fun [nat (pi [nat] (compare (succ v3) v1 v0))] ("Nat.rec" [0] cases done again))))));
            // Run one step with exactly succ current fuel. The remaining
            // current units suffice for the recursive call by construction.
            let fuel = term!(m,(fun [nat] ("WellFounded.Nat.eager" (succ v0))));
            let fits = term!(m,("WellFounded.Nat.fix._proof_2" [1] nat identity));
            let first = term!(m,("Nat.lt_succ_self" current));
            let mid = term!(m,(go (succ current) current first v0));
            let ty = term!(m,(pi [nat nat] (eq lhs rhs)));
            let value = term!(m,(fun [nat nat] ("Eq.trans" [1] nat lhs mid rhs
                (stable (fuel current) (succ current) current (fits current) first v0)
                (stable current (fuel smaller) smaller bound (fits smaller) next))));
            (ty, value)
        });
        let equation = self.name(name, "eq_succ");
        self.declare(
            equation,
            vec![],
            ty,
            Kind::Theorem {
                value,
                all: vec![equation],
            },
        )
    }
}
