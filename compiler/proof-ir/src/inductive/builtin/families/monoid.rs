//! Stored fields of monoids and their additive and group extensions.
//! Construct all computed parents from the same fields as in Mathlib.
use super::*;

// Both the constructor and the recursor minor refer to earlier locals,
// while each projection must instead refer to fields of self.
pub(super) struct Fields<'a> {
    pub class: &'a str,
    names: &'static [&'static str],
    index: usize,
    extra: Option<usize>,
    pub level: LevelId,
}

impl Fields<'_> {
    pub(super) fn multiplicative(&self) -> bool {
        matches!(
            self.class,
            "DivInvMonoid"
                | "DivInvOneMonoid"
                | "InvOneClass"
                | "InvolutiveInv"
                | "DivisionMonoid"
                | "CommMonoid"
                | "DivisionCommMonoid"
                | "Group"
                | "CommGroup"
        )
    }

    // The commutative extensions store one parent and one law. Follow
    // the same stored parent for the law and the second dictionary.
    fn stored_monoid(&self, b: &mut Builder, depth: usize) -> ExprId {
        let ty = b.var(self.offset() + depth);
        let parent = self.get(b, self.names[0], depth);
        let field = match self.class {
            "CommMonoid" | "AddCommMonoid" => return parent,
            "DivisionCommMonoid" => "DivisionMonoid.toDivInvMonoid",
            "CommGroup" => "Group.toDivInvMonoid",
            "AddCommGroup" => "AddGroup.toSubNegMonoid",
            "SubtractionCommMonoid" => "SubtractionMonoid.toSubNegMonoid",
            _ => unreachable!(),
        };
        let sub = b.call(field, &[self.level], &[ty, parent]);
        b.call(
            if self.multiplicative() {
                "DivInvMonoid.toMonoid"
            } else {
                "SubNegMonoid.toAddMonoid"
            },
            &[self.level],
            &[ty, sub],
        )
    }

    pub fn offset(&self) -> usize {
        self.extra.map_or(1, |n| n + self.index)
    }

    pub fn get(&self, b: &mut Builder, field: &str, depth: usize) -> ExprId {
        let j = self.names[..self.index]
            .iter()
            .position(|&s| s == field)
            .unwrap();
        if self.extra.is_some() {
            b.var(depth + self.index - 1 - j)
        } else {
            let ty = b.var(self.offset() + depth);
            let inst = b.var(depth);
            b.call(
                &format!("{}.{field}", self.class),
                &[self.level],
                &[ty, inst],
            )
        }
    }
}

impl Builder {
    fn monoid_field(&mut self, f: &Fields<'_>) -> ExprId {
        let u = f.level;
        let offset = f.offset();
        let field = f.names[f.index];
        if let Some(parent) = field.strip_prefix("to") {
            let ty = self.var(offset);
            return self.call(parent, &[u], &[ty]);
        }
        if matches!(field, "add_comm" | "mul_comm") {
            let (accessor, operation) = if field == "mul_comm" {
                ("Monoid.toMul", "Mul.mul")
            } else {
                ("AddMonoid.toAdd", "Add.add")
            };
            let a = self.var(offset + 2);
            let monoid = f.stored_monoid(self, 2);
            let dict = self.call(accessor, &[u], &[a, monoid]);
            let (x, y) = (self.var(1), self.var(0));
            let xy = self.call(operation, &[u], &[a, dict, x, y]);
            let yx = self.call(operation, &[u], &[a, dict, y, x]);
            let sort = self.level(Level::Succ(u));
            let result = self.call("Eq", &[sort], &[a, xy, yx]);
            let binders = [
                ("a", self.var(offset), Default),
                ("b", self.var(offset + 1), Default),
            ];
            return self.telescope(&binders, result, false);
        }
        let (op, unit, action) = match f.class {
            "Monoid" => ("Mul.mul", "One.one", "NPow.npow"),
            "AddMonoid" => ("Add.add", "Zero.zero", "NSMul.nsmul"),
            _ => return self.group_law(f, field),
        };
        let count = match field {
            "mul_assoc" | "add_assoc" => 3,
            "npow_succ" | "nsmul_succ" => 2,
            _ => 1,
        };
        let nat = self.global("Nat", &[]);
        let mut binders = vec![];
        for i in 0..count {
            let domain = if count == 2 && i == 0 {
                nat
            } else {
                self.var(offset + i)
            };
            binders.push((
                if count == 2 {
                    ["n", "x"][i]
                } else {
                    ["a", "b", "c"][i]
                },
                domain,
                Default,
            ));
        }
        let a = self.var(offset + count);
        let combine = |b: &mut Self, x, y| {
            let dict = f.get(b, f.names[1], count);
            b.call(op, &[u], &[a, dict, x, y])
        };
        let identity = |b: &mut Self| {
            let dict = f.get(b, f.names[0], count);
            b.call(unit, &[u], &[a, dict])
        };
        let x = self.var(0);
        let iterate = |b: &mut Self, n| {
            let dict = f.get(b, f.names[5], count);
            b.call(action, &[u], &[a, dict, n, x])
        };
        let (lhs, rhs) = match field {
            "mul_assoc" | "add_assoc" => {
                let y = self.var(1);
                let z = self.var(2);
                let zy = combine(self, z, y);
                let yx = combine(self, y, x);
                (combine(self, zy, x), combine(self, z, yx))
            }
            "one_mul" | "mul_one" | "zero_add" | "add_zero" => {
                let e = identity(self);
                (
                    if matches!(field, "one_mul" | "zero_add") {
                        combine(self, e, x)
                    } else {
                        combine(self, x, e)
                    },
                    x,
                )
            }
            "npow_zero" | "nsmul_zero" => {
                let n = self.node(Expr::Nat("0".into()));
                (iterate(self, n), identity(self))
            }
            "npow_succ" | "nsmul_succ" => {
                let n = self.var(1);
                let next = self.call("Nat.succ", &[], &[n]);
                let prev = iterate(self, n);
                (iterate(self, next), combine(self, prev, x))
            }
            _ => unreachable!(),
        };
        let sort = self.level(Level::Succ(u));
        let result = self.call("Eq", &[sort], &[a, lhs, rhs]);
        self.telescope(&binders, result, false)
    }

    pub(super) fn monoid_family(&mut self, class: &str) -> Result<()> {
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("M", ty, Default)];
        if let Some((field, scalar)) = match class {
            "NPow" => Some(("npow", "Nat")),
            "NSMul" => Some(("nsmul", "Nat")),
            "ZSMul" => Some(("zsmul", "Int")),
            "ZPow" => Some(("zpow", "Int")),
            _ => None,
        } {
            if scalar == "Int" {
                let name = self.path("Int")?;
                if !self.declarations.contains_key(&name) {
                    let one = self.level(Level::Succ(LevelId(0)));
                    let nat = self.global("Nat", &[]);
                    self.int_family(nat, one)?;
                }
            }
            let domain = |b: &mut Self, n| {
                let index = b.global(scalar, &[]);
                let x = b.var(n + 1);
                let value = b.var(n + 2);
                b.telescope(&[("_", index, Default), ("_", x, Default)], value, false)
            };
            self.family(class, &[u], &params, ty, Some("u_1"), ["mk"], |b, _, n| {
                vec![(field, domain(b, n), Default)]
            })?;
            let result = domain(self, 1);
            return self.projection(class, field, &[u], &params, result, 0, InstImplicit);
        }
        let (names, computed): (&[&str], &[&str]) = match class {
            "Monoid" => (
                &[
                    "toOne",
                    "toMul",
                    "mul_assoc",
                    "one_mul",
                    "mul_one",
                    "toNPow",
                    "npow_zero",
                    "npow_succ",
                ],
                &["Semigroup", "MulOneClass"],
            ),
            "AddMonoid" => (
                &[
                    "toZero",
                    "toAdd",
                    "add_assoc",
                    "zero_add",
                    "add_zero",
                    "toNSMul",
                    "nsmul_zero",
                    "nsmul_succ",
                ],
                &["AddSemigroup", "AddZeroClass"],
            ),
            "DivInvMonoid" => (
                &[
                    "toMonoid",
                    "toInv",
                    "toDiv",
                    "toZPow",
                    "div_eq_mul_inv",
                    "zpow_zero'",
                    "zpow_succ'",
                    "zpow_neg'",
                ],
                &[],
            ),
            "InvOneClass" => (&["toOne", "toInv", "inv_one"], &[]),
            "InvolutiveInv" => (&["toInv", "inv_inv"], &[]),
            "DivInvOneMonoid" => (&["toDivInvMonoid", "inv_one"], &["InvOneClass"]),
            "DivisionMonoid" => (
                &["toDivInvMonoid", "inv_inv", "mul_inv_rev", "inv_eq_of_mul"],
                &["InvolutiveInv"],
            ),
            "CommMonoid" => (&["toMonoid", "mul_comm"], &["CommSemigroup"]),
            "Group" => (&["toDivInvMonoid", "inv_mul_cancel"], &["DivisionMonoid"]),
            "CommGroup" => (
                &["toGroup", "mul_comm"],
                &["CommMonoid", "DivisionCommMonoid"],
            ),
            "DivisionCommMonoid" => (&["toDivisionMonoid", "mul_comm"], &["CommMonoid"]),
            "SubNegMonoid" => (
                &[
                    "toAddMonoid",
                    "toNeg",
                    "toSub",
                    "toZSMul",
                    "sub_eq_add_neg",
                    "zsmul_zero'",
                    "zsmul_succ'",
                    "zsmul_neg'",
                ],
                &[],
            ),
            "NegZeroClass" => (&["toZero", "toNeg", "neg_zero"], &[]),
            "InvolutiveNeg" => (&["toNeg", "neg_neg"], &[]),
            "SubNegZeroMonoid" => (&["toSubNegMonoid", "neg_zero"], &["NegZeroClass"]),
            "AddCommMonoid" => (&["toAddMonoid", "add_comm"], &["AddCommSemigroup"]),
            "AddCommGroup" => (
                &["toAddGroup", "add_comm"],
                &["AddCommMonoid", "SubtractionCommMonoid"],
            ),
            "SubtractionCommMonoid" => (&["toSubtractionMonoid", "add_comm"], &["AddCommMonoid"]),
            "AddGroup" => (
                &["toSubNegMonoid", "neg_add_cancel"],
                &["SubtractionMonoid"],
            ),
            "SubtractionMonoid" => (
                &["toSubNegMonoid", "neg_neg", "neg_add_rev", "neg_eq_of_add"],
                &["InvolutiveNeg"],
            ),
            _ => unreachable!(),
        };
        for parent in names
            .iter()
            .filter_map(|s| s.strip_prefix("to"))
            .chain(computed.iter().copied())
        {
            self.algebra_family(parent)?;
        }
        let field = |index, extra| Fields {
            class,
            names,
            index,
            extra,
            level,
        };
        self.family(
            class,
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                names
                    .iter()
                    .enumerate()
                    .map(|(i, &name)| {
                        let info = if name.starts_with("to") {
                            InstImplicit
                        } else {
                            Default
                        };
                        (name, b.monoid_field(&field(i, Some(extra))), info)
                    })
                    .collect()
            },
        )?;
        for (i, &name) in names.iter().enumerate() {
            let result = self.monoid_field(&field(i, None));
            self.projection(class, name, &[u], &params, result, i as u64, InstImplicit)?;
        }
        let a = self.var(1);
        let inst = self.var(0);
        let major = self.call(class, &[level], &[inst]);
        for &parent in computed {
            let mut args = vec![a];
            if matches!(parent, "SubtractionMonoid" | "DivisionMonoid") {
                self.group_inverse_parent(u, level, ty, major, parent == "DivisionMonoid")?;
                continue;
            } else if matches!(
                parent,
                "AddCommMonoid"
                    | "AddCommSemigroup"
                    | "SubtractionCommMonoid"
                    | "CommMonoid"
                    | "CommSemigroup"
                    | "DivisionCommMonoid"
            ) {
                let fields = field(2, None);
                let stored = if parent == "DivisionCommMonoid" {
                    let group = fields.get(self, "toGroup", 0);
                    self.call("Group.toDivisionMonoid", &[level], &[a, group])
                } else if parent == "SubtractionCommMonoid" {
                    let group = fields.get(self, "toAddGroup", 0);
                    self.call("AddGroup.toSubtractionMonoid", &[level], &[a, group])
                } else {
                    let monoid = fields.stored_monoid(self, 0);
                    if parent == "CommSemigroup" {
                        self.call("Monoid.toSemigroup", &[level], &[a, monoid])
                    } else if parent == "AddCommSemigroup" {
                        self.call("AddMonoid.toAddSemigroup", &[level], &[a, monoid])
                    } else {
                        monoid
                    }
                };
                args.push(stored);
                args.push(fields.get(self, names[1], 0));
            } else if parent == "InvolutiveInv" {
                let div = self.call("DivisionMonoid.toDivInvMonoid", &[level], &[a, inst]);
                args.push(self.call("DivInvMonoid.toInv", &[level], &[a, div]));
                args.push(self.call("DivisionMonoid.inv_inv", &[level], &[a, inst]));
            } else if parent == "InvOneClass" {
                let div = self.call("DivInvOneMonoid.toDivInvMonoid", &[level], &[a, inst]);
                let m = self.call("DivInvMonoid.toMonoid", &[level], &[a, div]);
                args.push(self.call("Monoid.toOne", &[level], &[a, m]));
                args.push(self.call("DivInvMonoid.toInv", &[level], &[a, div]));
                args.push(self.call("DivInvOneMonoid.inv_one", &[level], &[a, inst]));
            } else if parent == "InvolutiveNeg" {
                let sub = self.call("SubtractionMonoid.toSubNegMonoid", &[level], &[a, inst]);
                args.push(self.call("SubNegMonoid.toNeg", &[level], &[a, sub]));
                args.push(self.call("SubtractionMonoid.neg_neg", &[level], &[a, inst]));
            } else if parent == "NegZeroClass" {
                let sub = self.call("SubNegZeroMonoid.toSubNegMonoid", &[level], &[a, inst]);
                let add = self.call("SubNegMonoid.toAddMonoid", &[level], &[a, sub]);
                args.push(self.call("AddMonoid.toZero", &[level], &[a, add]));
                args.push(self.call("SubNegMonoid.toNeg", &[level], &[a, sub]));
                args.push(self.call("SubNegZeroMonoid.neg_zero", &[level], &[a, inst]));
            } else {
                let indices: &[usize] = match parent {
                    "Semigroup" | "AddSemigroup" => &[1, 2],
                    "MulOneClass" | "AddZeroClass" => &[0, 1, 3, 4],
                    _ => unreachable!(),
                };
                for &i in indices {
                    args.push(self.call(&format!("{class}.{}", names[i]), &[level], &[a, inst]));
                }
            }
            let value = self.call(&format!("{parent}.mk"), &[level], &args);
            let result = self.call(parent, &[level], &[a]);
            let path = if parent == "SubtractionCommMonoid" {
                // Mathlib's to_additive name for CommGroup.toDivisionCommMonoid.
                "AddCommGroup.toDivisionAddCommMonoid".to_owned()
            } else {
                format!("{class}.to{parent}")
            };
            self.define(
                &path,
                &[u],
                &[("M", ty, Implicit), ("self", major, InstImplicit)],
                result,
                value,
                Hints::Abbrev,
            )?;
        }
        Ok(())
    }
}
