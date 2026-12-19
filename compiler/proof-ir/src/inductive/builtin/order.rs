//! Nat.le n has a reflexive constructor and an upper-bound step.
//! Its recursor eliminates into Prop, with the smaller bound as an index.
use super::*;

impl Builder {
    pub(super) fn nat_order(&mut self, nat: ExprId) -> Result<()> {
        let prop = self.node(Expr::Sort(LevelId(0)));
        let family = self.path("Nat.le")?;
        let rec = self.name(family, "rec");
        let [refl, step] = self.constructors(family, ["refl", "step"])?;
        let [v0, v1, v2, v3, v4, v5] = [0, 1, 2, 3, 4, 5].map(|i| self.var(i));
        let ty = self.telescope(&[("n", nat, Default), ("_", nat, Default)], prop, false);
        let same = self.call("Nat.le", &[], &[v0, v0]);
        let base_ty = self.telescope(&[("n", nat, Implicit)], same, false);
        let less = self.call("Nat.le", &[], &[v1, v0]);
        let bigger = self.call("Nat.succ", &[], &[v1]);
        let next = self.call("Nat.le", &[], &[v2, bigger]);
        let step_ty = self.telescope(
            &[
                ("n", nat, Implicit),
                ("m", nat, Implicit),
                ("_", less, Default),
            ],
            next,
            false,
        );

        let motive = self.telescope(&[("_", nat, Default), ("t", less, Default)], prop, false);
        let first = self.call("Nat.le.refl", &[], &[v1]);
        let base = self.apply(v0, &[v1, first]);
        // n, motive, refl, m, h, ih ⊢ motive (succ m) (step h)
        let h = self.call("Nat.le", &[], &[v3, v0]);
        let ih = self.apply(v3, &[v1, v0]);
        let bigger = self.call("Nat.succ", &[], &[v2]);
        let next = self.call("Nat.le.step", &[], &[v5, v2, v1]);
        let branch = self.apply(v4, &[bigger, next]);
        let minor = self.telescope(
            &[
                ("m", nat, Implicit),
                ("_", h, Default),
                ("_ih", ih, Default),
            ],
            branch,
            false,
        );
        let major = self.call("Nat.le", &[], &[v4, v0]);
        let conclusion = self.apply(v4, &[v1, v0]);
        let tail = self.telescope(
            &[("_", nat, Implicit), ("t", major, Default)],
            conclusion,
            false,
        );
        let mut args = [
            ("n", nat, Implicit),
            ("motive", motive, Implicit),
            ("refl", base, Default),
            ("step", minor, Default),
        ];
        let rec_ty = self.telescope(&args, tail, false);
        args[0].2 = Default;
        args[1].2 = Default;
        let done = self.telescope(&args, v1, true);
        let call = self.call("Nat.le.rec", &[], &[v5, v4, v3, v2, v1, v0]);
        let apply = self.apply(v2, &[v1, v0, call]);
        let more = self.telescope(&[("m", nat, Implicit), ("_", major, Default)], apply, true);
        let more = self.telescope(&args, more, true);
        self.group(Signature {
            family,
            rec,
            universes: vec![],
            num_params: 1,
            num_indices: 1,
            is_rec: true,
            k: false,
            ty,
            ctor_types: [base_ty, step_ty],
            motive_universe: None,
            rec_ty,
            rules: [
                Rule {
                    ctor: refl,
                    num_fields: 0,
                    rhs: done,
                },
                Rule {
                    ctor: step,
                    num_fields: 2,
                    rhs: more,
                },
            ],
        })?;

        let inc = self.call("Nat.succ", &[], &[v1]);
        let lt = self.call("Nat.le", &[], &[inc, v0]);
        self.define(
            "Nat.lt",
            &[],
            &[("n", nat, Default), ("_", nat, Default)],
            prop,
            lt,
            Hints::Regular(1),
        )?;
        for (relation, constructor, op, instance, rank) in [
            ("LE", "LE.mk", "Nat.le", "instLENat", 1),
            ("LT", "LT.mk", "Nat.lt", "instLTNat", 2),
        ] {
            let ty = self.call(relation, &[LevelId(0)], &[nat]);
            let op = self.global(op, &[]);
            let body = self.call(constructor, &[LevelId(0)], &[nat, op]);
            self.define(instance, &[], &[], ty, body, Hints::Regular(rank))?;
        }
        Ok(())
    }
}
