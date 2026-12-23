//! Order laws are dependent fields of a supplied instance. The family,
//! its recursor and all projections are checked like any other structure.
use super::*;

#[derive(Clone, Copy)]
enum Law {
    Refl,
    Trans,
    Strict,
    Antisymm,
}

impl Law {
    fn field(self) -> (&'static str, usize) {
        match self {
            Self::Refl => ("le_refl", 2),
            Self::Trans => ("le_trans", 3),
            Self::Strict => ("lt_iff_le_not_ge", 4),
            Self::Antisymm => ("le_antisymm", 1),
        }
    }
}

impl Builder {
    pub(in crate::inductive) fn order_family(&mut self, class: &str) -> Result<()> {
        let name = self.path(class)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (parents, laws): (&[(&str, &str)], &[Law]) = match class {
            "Preorder" => (
                &[("toLE", "LE"), ("toLT", "LT")],
                &[Law::Refl, Law::Trans, Law::Strict],
            ),
            "PartialOrder" => {
                self.order_family("Preorder")?;
                (&[("toPreorder", "Preorder")], &[Law::Antisymm])
            }
            _ => anyhow::bail!("unknown order class {class}"),
        };
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let params = [("α", ty, Default)];
        self.family(
            class,
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                let mut fields = Vec::new();
                for &(field, parent) in parents {
                    let a = b.var(extra + fields.len());
                    fields.push((field, b.call(parent, &[level], &[a]), InstImplicit));
                }
                for &law in laws {
                    let (field, index) = law.field();
                    debug_assert_eq!(index, fields.len());
                    fields.push((field, b.order_law(law, level, Some(extra)), Default));
                }
                fields
            },
        )?;
        let a = self.var(1);
        for (i, &(field, parent)) in parents.iter().enumerate() {
            let result = self.call(parent, &[level], &[a]);
            self.projection(class, field, &[u], &params, result, i as u64, InstImplicit)?;
        }
        for &law in laws {
            let (field, index) = law.field();
            let result = self.order_law(law, level, None);
            self.projection(
                class,
                field,
                &[u],
                &params,
                result,
                index as u64,
                InstImplicit,
            )?;
        }
        Ok(())
    }

    // In a constructor or recursor minor, the preceding fields are local
    // variables. In a projection they come from the single self argument.
    fn order_law(&mut self, law: Law, level: LevelId, extra: Option<usize>) -> ExprId {
        let index = law.field().1;
        let carrier = extra.map_or(1, |n| n + index);
        let relation = |b: &mut Self, strict: bool, depth: usize, x, y| {
            let a = b.var(carrier + depth);
            let inst = if extra.is_some() && !matches!(law, Law::Antisymm) {
                b.var(depth + index - 1 - usize::from(strict))
            } else {
                let mut p = b.var(depth);
                if extra.is_none() && matches!(law, Law::Antisymm) {
                    p = b.call("PartialOrder.toPreorder", &[level], &[a, p]);
                }
                let parent = if strict {
                    "Preorder.toLT"
                } else {
                    "Preorder.toLE"
                };
                b.call(parent, &[level], &[a, p])
            };
            let op = if strict { "LT.lt" } else { "LE.le" };
            let x = b.var(depth - x - 1);
            let y = b.var(depth - y - 1);
            b.call(op, &[level], &[a, inst, x, y])
        };
        let n = match law {
            Law::Refl => 1,
            Law::Trans => 3,
            _ => 2,
        };
        let mut args = Vec::new();
        for (i, name) in ["a", "b", "c"].into_iter().take(n).enumerate() {
            args.push((name, self.var(carrier + i), Default));
        }
        let result = match law {
            Law::Refl => relation(self, false, 1, 0, 0),
            Law::Trans => {
                args.push(("_", relation(self, false, 3, 0, 1), Default));
                args.push(("_", relation(self, false, 4, 1, 2), Default));
                relation(self, false, 5, 0, 2)
            }
            Law::Strict => {
                let lt = relation(self, true, 2, 0, 1);
                let le = relation(self, false, 2, 0, 1);
                let ge = relation(self, false, 2, 1, 0);
                let neg = self.call("Not", &[], &[ge]);
                let rhs = self.call("And", &[], &[le, neg]);
                self.call("Iff", &[], &[lt, rhs])
            }
            Law::Antisymm => {
                args.push(("_", relation(self, false, 2, 0, 1), Default));
                args.push(("_", relation(self, false, 3, 1, 0), Default));
                let sort = self.level(Level::Succ(level));
                let a = self.var(carrier + 4);
                let x = self.var(3);
                let y = self.var(2);
                self.call("Eq", &[sort], &[a, x, y])
            }
        };
        self.telescope(&args, result, false)
    }
}
