//! Instantiate the shared Nat equations before defining the mixed operations.
use super::*;

impl Builder {
    pub(super) fn arithmetic(
        &mut self,
        layer: LibraryLayer,
        nat: ExprId,
        one: LevelId,
    ) -> Result<()> {
        let [n, m] = [0, 1].map(|i| self.var(i));
        let int = self.global("Int", &[]);
        self.int_operations(nat, int, one)?;
        if layer >= LibraryLayer::Distributivity {
            let eq = self.call("Eq", &[one], &[nat, m, n]);
            let ty = self.call("Decidable", &[], &[eq]);
            let comparison = self.call("Nat.beq", &[], &[m, n]);
            let proof = self.call("Nat.decEq._proof_1", &[], &[m, n]);
            let decision = self.call("Decidable.intro", &[], &[eq, comparison, proof]);
            self.define(
                "Nat.decEq",
                &[],
                &[("n", nat, Default), ("m", nat, Default)],
                ty,
                decision,
                Hints::Regular(2),
            )?;
        }
        if layer >= LibraryLayer::Naturals {
            self.sum_from_zero(nat, one)?;
        }
        if layer >= LibraryLayer::Counting {
            let inst = self.global("instLTNat", &[]);
            let before = self.call("LT.lt", &[LevelId(0)], &[nat, inst, n, m]);
            let decision = self.call("Nat.decLt", &[], &[n, m]);
            let after = self.call("Nat.succ", &[], &[n]);
            let result = self.call("ite", &[one], &[nat, before, decision, n, after]);
            self.define(
                "Nat.skipAt",
                &[],
                &[("_", nat, Default), ("n", nat, Default)],
                nat,
                result,
                Hints::Regular(4),
            )?;
        }
        if layer >= LibraryLayer::IntegerOrder {
            self.int_power(nat, int, one)?;
        }
        Ok(())
    }

    // The upper endpoint is included. The initial value is f(0).
    fn sum_from_zero(&mut self, nat: ExprId, one: LevelId) -> Result<()> {
        let [n, f] = [0, 1].map(|i| self.var(i));
        let function = self.telescope(&[("n", nat, Default)], nat, false);
        let motive = self.lambda("n", nat, nat);
        let zero = self.global("Nat.zero", &[]);
        let base = self.apply(f, &[zero]);
        // Inside the step the context is f, n, k, acc.
        let [acc, k, function_arg] = [0, 1, 3].map(|i| self.var(i));
        let next = self.call("Nat.succ", &[], &[k]);
        let item = self.apply(function_arg, &[next]);
        let sum = self.call("Nat.add", &[], &[acc, item]);
        let step = self.telescope(&[("k", nat, Default), ("acc", nat, Default)], sum, true);
        let body = self.call("Nat.rec", &[one], &[motive, base, step, n]);
        self.define(
            "Nat.sum_from_zero",
            &[],
            &[("f", function, Default), ("n", nat, Default)],
            nat,
            body,
            Hints::Regular(3),
        )
    }

    fn int_operations(&mut self, nat: ExprId, int: ExprId, one: LevelId) -> Result<()> {
        let [n, m] = [0, 1].map(|i| self.var(i));
        let m1 = self.call("Nat.succ", &[], &[m]);
        let n1 = self.call("Nat.succ", &[], &[n]);
        let args = [("m", int, Default), ("n", int, Default)];
        let magnitude = [("m", nat, Default), ("n", nat, Default)];
        let motive = self.telescope(&args, int, true);
        let sum = self.call("Nat.add", &[], &[m, n]);
        let positive = self.call("Int.ofNat", &[], &[sum]);
        let sub_right = self.call("Int.subNatNat", &[], &[m, n1]);
        let sub_left = self.call("Int.subNatNat", &[], &[n, m1]);
        let sum1 = self.call("Nat.succ", &[], &[sum]);
        let negative = self.call("Int.negSucc", &[], &[sum1]);
        // Constructor order is ofNat, negSucc. A negative argument stores
        // its absolute value minus one. The mixed products can be zero.
        let products =
            [(m, n, false), (m, n1, true), (m1, n, true), (m1, n1, false)].map(|(x, y, neg)| {
                let product = self.call("Nat.mul", &[], &[x, y]);
                self.call(
                    if neg { "Int.negOfNat" } else { "Int.ofNat" },
                    &[],
                    &[product],
                )
            });
        for (path, cases, height) in [
            ("Int.add", [positive, sub_right, sub_left, negative], 6),
            ("Int.mul", products, 4),
        ] {
            let [pp, pn, np, nn] = cases.map(|body| self.telescope(&magnitude, body, true));
            let result = self.call("Int.add.match_1", &[one], &[motive, m, n, pp, pn, np, nn]);
            self.define(path, &[], &args, int, result, Hints::Regular(height))?;
        }
        Ok(())
    }

    fn int_power(&mut self, nat: ExprId, int: ExprId, one: LevelId) -> Result<()> {
        let [n, m, base] = [0, 1, 3].map(|i| self.var(i));
        let args = [("_", int, Default), ("_", nat, Default)];
        let motive = self.telescope(&args, int, true);
        // Keep the nonnegative branch definitionally equal to the natural cast.
        let pow = self.call("Nat.pow", &[], &[m, n]);
        let value = self.call("Int.ofNat", &[], &[pow]);
        let positive = self.telescope(&[("m", nat, Default), ("n", nat, Default)], value, true);
        let neg = self.call("Int.negSucc", &[], &[n]);
        let eq = self.call("Eq", &[one], &[int, m, neg]);
        let abs = self.call("Int.natAbs", &[], &[base]);
        let pow = self.call("Nat.pow", &[], &[abs, n]);
        let value = self.call("Int.ofNat", &[], &[pow]);
        let negated = self.call("Int.neg", &[], &[value]);
        let two = self.nat_literal("2")?;
        let rem = self.call("Nat.mod", &[], &[n, two]);
        let zero = self.nat_literal("0")?;
        let even = self.call("Eq", &[one], &[nat, rem, zero]);
        let decision = self.call("Nat.decEq", &[], &[rem, zero]);
        let choose = self.call("ite", &[one], &[int, even, decision, value, negated]);
        let negative = self.telescope(
            &[
                ("m", int, Default),
                ("k", nat, Default),
                ("h", eq, Default),
                ("n", nat, Default),
            ],
            choose,
            true,
        );
        let body = self.call(
            "Int.pow.match_1",
            &[one],
            &[motive, m, n, positive, negative],
        );
        self.define("Int.pow", &[], &args, int, body, Hints::Regular(9))
    }
}
