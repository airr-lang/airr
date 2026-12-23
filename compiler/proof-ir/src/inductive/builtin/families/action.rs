//! A scalar action relates two independent universes. Its multiplication
//! and unit must come from the same scalar instance as the action itself.
use super::*;

impl Builder {
    fn action_parent(&mut self, unit: bool, levels: [LevelId; 2], extra: usize) -> ExprId {
        let a = self.var(extra + 2);
        let b = self.var(extra + 1);
        if unit {
            let m = self.var(extra);
            let sg = self.call("Monoid.toSemigroup", &levels[..1], &[a, m]);
            self.call("SemigroupAction", &levels, &[a, b, sg])
        } else {
            self.call("SMul", &levels, &[a, b])
        }
    }

    fn action_law(&mut self, unit: bool, levels: [LevelId; 2], extra: Option<usize>) -> ExprId {
        // α, β, scalar instance, recursor locals, parent (or self), arguments
        let n = extra.unwrap_or(0);
        let mut binders = vec![];
        if !unit {
            binders.push(("x", self.var(n + 3), Default));
            binders.push(("y", self.var(n + 4), Default));
        }
        binders.push(("b", self.var(n + 2 + binders.len()), Default));
        let offset = n + binders.len();
        let a = self.var(offset + 3);
        let b = self.var(offset + 2);
        let scalar = self.var(offset + 1);
        let witness = self.var(binders.len());
        let parent = match extra {
            Some(_) => witness,
            None => self.call(
                if unit {
                    "MulAction.toSemigroupAction"
                } else {
                    "SemigroupAction.toSMul"
                },
                &levels,
                &[a, b, scalar, witness],
            ),
        };
        let op = if unit {
            let sg = self.call("Monoid.toSemigroup", &levels[..1], &[a, scalar]);
            self.call("SemigroupAction.toSMul", &levels, &[a, b, sg, parent])
        } else {
            parent
        };
        let act = |builder: &mut Self, s, x| builder.call("SMul.smul", &levels, &[a, b, op, s, x]);
        let x = self.var(0);
        let (lhs, rhs) = if unit {
            let dict = self.call("Monoid.toOne", &levels[..1], &[a, scalar]);
            let one = self.call("One.one", &levels[..1], &[a, dict]);
            (act(self, one, x), x)
        } else {
            let s = self.var(2);
            let t = self.var(1);
            let dict = self.call("Semigroup.toMul", &levels[..1], &[a, scalar]);
            let product = self.call("Mul.mul", &levels[..1], &[a, dict, s, t]);
            let nested = act(self, t, x);
            (act(self, product, x), act(self, s, nested))
        };
        let sort = self.level(Level::Succ(levels[1]));
        let result = self.call("Eq", &[sort], &[b, lhs, rhs]);
        self.telescope(&binders, result, false)
    }

    pub(in crate::inductive) fn action_family(&mut self, class: &str) -> Result<()> {
        let id = self.path(class)?;
        if self.declarations.contains_key(&id) {
            return Ok(());
        }
        let names = [self.label("u"), self.label("v")];
        let levels = names.map(|u| self.level(Level::Param(u)));
        let [a, b] = levels.map(|u| {
            let l = self.level(Level::Succ(u));
            self.node(Expr::Sort(l))
        });
        let mut params = vec![("α", a, Default), ("β", b, Default)];
        let [u, v] = levels;
        let level = if class == "SMul" {
            Level::Max(u, v)
        } else {
            Level::Max(v, u)
        };
        let max = self.level(level);
        let sort = self.level(Level::Succ(max));
        let result = self.node(Expr::Sort(sort));
        if class == "SMul" {
            let operation = |b: &mut Self, n| {
                let input = b.var(n + 1);
                let output = b.var(n + 2);
                b.telescope(
                    &[("_", input, Default), ("_", input, Default)],
                    output,
                    false,
                )
            };
            self.family(
                class,
                &names,
                &params,
                result,
                Some("u_1"),
                ["mk"],
                |b, _, n| vec![("smul", operation(b, n), Default)],
            )?;
            let ty = operation(self, 1);
            return self.projection(class, "smul", &names, &params, ty, 0, InstImplicit);
        }
        let unit = class == "MulAction";
        let (scalar, parent, field, law) = if unit {
            ("Monoid", "SemigroupAction", "toSemigroupAction", "one_smul")
        } else {
            ("Semigroup", "SMul", "toSMul", "mul_smul")
        };
        self.algebra_family(scalar)?;
        self.action_family(parent)?;
        let carrier = self.var(1);
        let instance = self.call(scalar, &[u], &[carrier]);
        params.push(("inst", instance, InstImplicit));
        self.family(
            class,
            &names,
            &params,
            result,
            Some("u_1"),
            ["mk"],
            |b, _, n| {
                vec![
                    (field, b.action_parent(unit, levels, n), InstImplicit),
                    (law, b.action_law(unit, levels, Some(n)), Default),
                ]
            },
        )?;
        let ty = self.action_parent(unit, levels, 1);
        self.projection(class, field, &names, &params, ty, 0, InstImplicit)?;
        let ty = self.action_law(unit, levels, None);
        self.projection(class, law, &names, &params, ty, 1, InstImplicit)
    }
}
