//! The additive and multiplicative structures have the same telescopes.
//! Keep integer scaling and powers even when only division is used.
use super::{monoid::Fields, *};

impl Builder {
    // The stored parent is already available. Elaborate the three laws
    // using the same source lemmas as the standalone math library.
    pub(super) fn group_inverse_parent(
        &mut self,
        u: NameId,
        level: LevelId,
        ty: ExprId,
        major: ExprId,
        mul: bool,
    ) -> Result<()> {
        let env = source::group_laws(self.take_pending(), mul)?;
        self.restore_pending(env);
        let (a, inst) = (self.var(1), self.var(0));
        let (parent, projection, laws) = if mul {
            (
                "DivisionMonoid",
                "Group.toDivisionMonoid",
                [
                    "Group.toDivInvMonoid",
                    "AirR.Init.Group.inv_inv",
                    "AirR.Init.Group.mul_inv_rev",
                    "AirR.Init.Group.inv_eq_of_mul",
                ],
            )
        } else {
            (
                "SubtractionMonoid",
                "AddGroup.toSubtractionMonoid",
                [
                    "AddGroup.toSubNegMonoid",
                    "AirR.Init.AddGroup.neg_neg",
                    "AirR.Init.AddGroup.neg_add_rev",
                    "AirR.Init.AddGroup.neg_eq_of_add",
                ],
            )
        };
        let result = self.call(parent, &[level], &[a]);
        let fields = laws.map(|field| self.call(field, &[level], &[a, inst]));
        let value = self.call(
            &format!("{parent}.mk"),
            &[level],
            &[a, fields[0], fields[1], fields[2], fields[3]],
        );
        self.define(
            projection,
            &[u],
            &[("G", ty, Implicit), ("inst", major, InstImplicit)],
            result,
            value,
            Hints::Abbrev,
        )
    }

    pub(super) fn group_law(&mut self, f: &Fields<'_>, field: &str) -> ExprId {
        let u = f.level;
        let mul = f.multiplicative();
        let (base, to_base, to_monoid, to_inverse, inverse, to_unit, unit, to_op, op) = if mul {
            (
                "DivInvMonoid",
                "toDivInvMonoid",
                "toMonoid",
                "toInv",
                "Inv.inv",
                "toOne",
                "One.one",
                "Monoid.toMul",
                "Mul.mul",
            )
        } else {
            (
                "SubNegMonoid",
                "toSubNegMonoid",
                "toAddMonoid",
                "toNeg",
                "Neg.neg",
                "toZero",
                "Zero.zero",
                "AddMonoid.toAdd",
                "Add.add",
            )
        };
        let mut binders = vec![];
        if matches!(
            field,
            "zsmul_succ'" | "zsmul_neg'" | "zpow_succ'" | "zpow_neg'"
        ) {
            binders.push(("n", self.global("Nat", &[]), Default));
        }
        if !matches!(field, "neg_zero" | "inv_one") {
            binders.push(("a", self.var(f.offset() + binders.len()), Default));
        }
        if matches!(
            field,
            "sub_eq_add_neg"
                | "neg_add_rev"
                | "neg_eq_of_add"
                | "div_eq_mul_inv"
                | "mul_inv_rev"
                | "inv_eq_of_mul"
        ) {
            binders.push(("b", self.var(f.offset() + 1), Default));
        }
        let depth = binders.len();
        let ty = self.var(f.offset() + depth);
        let parent = |b: &mut Self, field| {
            if f.class == base {
                f.get(b, field, depth)
            } else {
                let inst = f.get(b, to_base, depth);
                b.call(&format!("{base}.{field}"), &[u], &[ty, inst])
            }
        };
        let monoid = |b: &mut Self, name| {
            let inst = parent(b, to_monoid);
            b.call(name, &[u], &[ty, inst])
        };
        let identity = |b: &mut Self| {
            let dict = if matches!(f.class, "NegZeroClass" | "InvOneClass") {
                f.get(b, to_unit, depth)
            } else {
                monoid(
                    b,
                    if mul {
                        "Monoid.toOne"
                    } else {
                        "AddMonoid.toZero"
                    },
                )
            };
            b.call(unit, &[u], &[ty, dict])
        };
        let invert = |b: &mut Self, x| {
            let dict = if matches!(
                f.class,
                "NegZeroClass" | "InvolutiveNeg" | "InvOneClass" | "InvolutiveInv"
            ) {
                f.get(b, to_inverse, depth)
            } else {
                parent(b, to_inverse)
            };
            b.call(inverse, &[u], &[ty, dict, x])
        };
        let combine = |b: &mut Self, x, y| {
            let dict = monoid(b, to_op);
            b.call(op, &[u], &[ty, dict, x, y])
        };
        let x = self.var(0);
        let scale = |b: &mut Self, ctor, n| {
            let dict = f.get(b, if mul { "toZPow" } else { "toZSMul" }, depth);
            let i = b.call(ctor, &[], &[n]);
            b.call(
                if mul { "ZPow.zpow" } else { "ZSMul.zsmul" },
                &[u],
                &[ty, dict, i, x],
            )
        };
        let (lhs, rhs) = match field {
            "neg_zero" | "inv_one" => {
                let z = identity(self);
                (invert(self, z), z)
            }
            "neg_neg" | "inv_inv" => {
                let inv = invert(self, x);
                (invert(self, inv), x)
            }
            "neg_add_cancel" | "inv_mul_cancel" => {
                let inv = invert(self, x);
                (combine(self, inv, x), identity(self))
            }
            "neg_add_rev" | "mul_inv_rev" => {
                let a = self.var(1);
                let combined = combine(self, a, x);
                let nx = invert(self, x);
                let na = invert(self, a);
                (invert(self, combined), combine(self, nx, na))
            }
            "neg_eq_of_add" | "inv_eq_of_mul" => {
                let a = self.var(1);
                let combined = combine(self, a, x);
                let z = identity(self);
                let sort = self.level(Level::Succ(u));
                let premise = self.call("Eq", &[sort], &[ty, combined, z]);
                binders.push(("_", premise, Default));
                let g = self.var(f.offset() + depth + 1);
                let sub = f.get(self, to_base, depth + 1);
                let dict = self.call(&format!("{base}.{to_inverse}"), &[u], &[g, sub]);
                let (a, b) = (self.var(2), self.var(1));
                let inv = self.call(inverse, &[u], &[g, dict, a]);
                let goal = self.call("Eq", &[sort], &[g, inv, b]);
                return self.telescope(&binders, goal, false);
            }
            "sub_eq_add_neg" | "div_eq_mul_inv" => {
                let a = self.var(1);
                let inv = invert(self, x);
                let dict = f.get(self, if mul { "toDiv" } else { "toSub" }, depth);
                (
                    self.call(
                        if mul { "Div.div" } else { "Sub.sub" },
                        &[u],
                        &[ty, dict, a, x],
                    ),
                    combine(self, a, inv),
                )
            }
            "zsmul_zero'" | "zpow_zero'" => {
                let n = self.node(Expr::Nat("0".into()));
                (scale(self, "Int.ofNat", n), identity(self))
            }
            "zsmul_succ'" | "zsmul_neg'" | "zpow_succ'" | "zpow_neg'" => {
                let n = self.var(1);
                let succ = self.call("Nat.succ", &[], &[n]);
                let next = scale(self, "Int.ofNat", succ);
                if matches!(field, "zsmul_succ'" | "zpow_succ'") {
                    let prev = scale(self, "Int.ofNat", n);
                    (next, combine(self, prev, x))
                } else {
                    (scale(self, "Int.negSucc", n), invert(self, next))
                }
            }
            _ => unreachable!(),
        };
        let sort = self.level(Level::Succ(u));
        let result = self.call("Eq", &[sort], &[ty, lhs, rhs]);
        self.telescope(&binders, result, false)
    }
}
