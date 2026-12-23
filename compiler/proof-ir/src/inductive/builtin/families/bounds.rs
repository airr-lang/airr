//! Top and bottom elements and their laws depend on a specific LE witness.
use super::*;

impl Builder {
    // Keep infix terms and explicit field applications definitionally
    // identical, including the shared order on a two-sided lattice.
    pub(in crate::inductive) fn bind_order_operators(
        &mut self,
        class: &str,
        carrier: usize,
        key: &str,
        token: usize,
    ) {
        let mut bind = |symbol, path: &[&str], field: &str, arity| {
            let mut prefix = vec![ProofPath {
                text: field.into(),
                arity,
                token,
            }];
            prefix.extend(path.iter().rev().map(|p| ProofPath {
                text: p.replace('.', "::"),
                arity: 1,
                token,
            }));
            prefix.push(ProofPath {
                text: key.into(),
                arity: 0,
                token,
            });
            self.native_operators
                .entry(symbol)
                .or_default()
                .entry(carrier)
                .and_modify(|p| *p = None)
                .or_insert(Some(prefix));
        };
        if let Some(path) = Self::le_parent(class) {
            bind("<=", path, "LE::le", 3);
            if let Some((_, parents)) = path.split_last() {
                let mut lt = parents.to_vec();
                lt.push("Preorder.toLT");
                bind("<", &lt, "LT::lt", 3);
            }
        }
        match class {
            "LT" => bind("<", &[], "LT::lt", 3),
            "SemilatticeSup" => bind("⊔", &[], "SemilatticeSup::sup", 3),
            "SemilatticeInf" => bind("⊓", &[], "SemilatticeInf::inf", 3),
            "Lattice" => {
                bind("⊔", &["Lattice.toSemilatticeSup"], "SemilatticeSup::sup", 3);
                bind("⊓", &[], "Lattice::inf", 3);
            }
            "OrderTop" => bind("⊤", &["OrderTop.toTop"], "Top::top", 1),
            "OrderBot" => bind("⊥", &["OrderBot.toBot"], "Bot::bot", 1),
            _ => {}
        }
    }

    // Follow the stored parent in a lattice, where both semilattices
    // share the same order. Distinct local witnesses stay distinct.
    pub(in crate::inductive) fn le_parent(class: &str) -> Option<&'static [&'static str]> {
        Some(match class {
            "LE" => &[],
            "Preorder" => &["Preorder.toLE"],
            "PartialOrder" => &["PartialOrder.toPreorder", "Preorder.toLE"],
            "SemilatticeSup" => &[
                "SemilatticeSup.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLE",
            ],
            "SemilatticeInf" => &[
                "SemilatticeInf.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLE",
            ],
            "Lattice" => &[
                "Lattice.toSemilatticeSup",
                "SemilatticeSup.toPartialOrder",
                "PartialOrder.toPreorder",
                "Preorder.toLE",
            ],
            _ => return None,
        })
    }

    pub(in crate::inductive) fn project_le(
        &mut self,
        level: LevelId,
        ty: ExprId,
        mut inst: ExprId,
        path: &[&str],
    ) -> ExprId {
        for &step in path {
            inst = self.call(step, &[level], &[ty, inst]);
        }
        inst
    }

    pub(in crate::inductive) fn bound_family(&mut self, class: &str) -> Result<()> {
        let name = self.path(class)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let (parent, field, projection, law) = match class {
            "OrderTop" => ("Top", "top", "toTop", "le_top"),
            "OrderBot" => ("Bot", "bot", "toBot", "bot_le"),
            _ => anyhow::bail!("unknown order bound {class}"),
        };
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let ty = self.node(Expr::Sort(sort));
        let carrier = ("α", ty, Default);
        let id = self.path(parent)?;
        if !self.declarations.contains_key(&id) {
            self.family(
                parent,
                &[u],
                &[carrier],
                ty,
                Some("u_1"),
                ["mk"],
                |b, _, extra| vec![(field, b.var(extra), Default)],
            )?;
            let result = self.var(1);
            self.projection(parent, field, &[u], &[carrier], result, 0, InstImplicit)?;
        }
        let a = self.var(0);
        let relation = self.call("LE", &[level], &[a]);
        let params = [carrier, ("inst", relation, InstImplicit)];
        // Under the final a binder, access the same relation and the
        // parent provided either by the constructor or by projection.
        let law_type = |b: &mut Builder, extra: Option<usize>| {
            let n = 2 + extra.unwrap_or(0);
            let domain = b.var(n);
            let ty = b.var(n + 1);
            let le = b.var(n);
            let parent_inst = b.var(1);
            let bound = if extra.is_some() {
                parent_inst
            } else {
                b.call(
                    &format!("{class}.{projection}"),
                    &[level],
                    &[ty, le, parent_inst],
                )
            };
            let end = b.call(&format!("{parent}.{field}"), &[level], &[ty, bound]);
            let x = b.var(0);
            let (lhs, rhs) = if class == "OrderTop" {
                (x, end)
            } else {
                (end, x)
            };
            let result = b.call("LE.le", &[level], &[ty, le, lhs, rhs]);
            b.telescope(&[("a", domain, Default)], result, false)
        };
        self.family(
            class,
            &[u],
            &params,
            ty,
            Some("u_1"),
            ["mk"],
            |b, _, extra| {
                let a = b.var(1 + extra);
                let p = b.call(parent, &[level], &[a]);
                vec![
                    (projection, p, InstImplicit),
                    (law, law_type(b, Some(extra)), Default),
                ]
            },
        )?;
        let a = self.var(2);
        let result = self.call(parent, &[level], &[a]);
        self.projection(class, projection, &[u], &params, result, 0, InstImplicit)?;
        let result = law_type(self, None);
        self.projection(class, law, &[u], &params, result, 1, InstImplicit)
    }
}
