//! A lattice stores one join semilattice and the meet operation and laws.
//! Both operations refer to the partial order of that single parent.
use super::*;

struct Lattice {
    class: &'static str,
    parent: &'static str,
    fields: [&'static str; 5],
    join: bool,
}

impl Lattice {
    fn new(name: &str) -> Result<Self> {
        let (class, parent, projection, join) = match name {
            "SemilatticeSup" => ("SemilatticeSup", "PartialOrder", "toPartialOrder", true),
            "SemilatticeInf" => ("SemilatticeInf", "PartialOrder", "toPartialOrder", false),
            "Lattice" => ("Lattice", "SemilatticeSup", "toSemilatticeSup", false),
            _ => anyhow::bail!("unknown lattice class {name}"),
        };
        let fields = if join {
            [projection, "sup", "le_sup_left", "le_sup_right", "sup_le"]
        } else {
            [projection, "inf", "inf_le_left", "inf_le_right", "le_inf"]
        };
        Ok(Self {
            class,
            parent,
            fields,
            join,
        })
    }

    // In a constructor or recursor minor, earlier fields are locals.
    // In a projection the only extra binder is the structure itself.
    fn field_type(
        &self,
        b: &mut Builder,
        level: LevelId,
        index: usize,
        extra: Option<usize>,
    ) -> ExprId {
        let carrier = extra.map_or(1, |n| n + index);
        let ty = b.var(carrier);
        if index == 0 {
            return b.call(self.parent, &[level], &[ty]);
        }
        let count = if index == 4 { 3 } else { 2 };
        let mut args = Vec::new();
        for (i, key) in ["a", "b", "c"].into_iter().take(count).enumerate() {
            args.push((key, b.var(carrier + i), Default));
        }
        if index == 1 {
            let result = b.var(carrier + count);
            return b.telescope(&args, result, false);
        }
        // Number the operands from the left. The two premises of the
        // universal property add binders after a, b and c.
        let relation = |b: &mut Builder, depth: usize, x: usize, y: usize, pair: bool| {
            let ty = b.var(carrier + depth);
            let field = |b: &mut Builder, i: usize| {
                if extra.is_some() {
                    b.var(depth + index - 1 - i)
                } else {
                    let this = b.var(depth);
                    b.call(
                        &format!("{}.{}", self.class, self.fields[i]),
                        &[level],
                        &[ty, this],
                    )
                }
            };
            let mut parent = field(b, 0);
            if self.parent == "SemilatticeSup" {
                parent = b.call("SemilatticeSup.toPartialOrder", &[level], &[ty, parent]);
            }
            let pre = b.call("PartialOrder.toPreorder", &[level], &[ty, parent]);
            let le = b.call("Preorder.toLE", &[level], &[ty, pre]);
            let (mut lhs, mut rhs) = (b.var(depth - x - 1), b.var(depth - y - 1));
            if pair {
                let op = field(b, 1);
                let first = usize::from(!self.join && count == 3);
                let left = b.var(depth - first - 1);
                let right = b.var(depth - first - 2);
                let value = b.apply(op, &[left, right]);
                if self.join == (index == 4) {
                    lhs = value;
                } else {
                    rhs = value;
                }
            }
            b.call("LE.le", &[level], &[ty, le, lhs, rhs])
        };
        let result = if index == 4 {
            for i in 0..2 {
                let (x, y) = if self.join { (i, 2) } else { (0, i + 1) };
                args.push(("_", relation(b, 3 + i, x, y, false), Default));
            }
            relation(b, 5, 0, 2, true)
        } else {
            relation(b, 2, index - 2, index - 2, true)
        };
        b.telescope(&args, result, false)
    }
}

impl Builder {
    pub(in crate::inductive) fn lattice_family(&mut self, class: &str) -> Result<()> {
        let name = self.path(class)?;
        if self.declarations.contains_key(&name) {
            return Ok(());
        }
        let spec = Lattice::new(class)?;
        if spec.parent == "SemilatticeSup" {
            self.lattice_family(spec.parent)?;
            self.lattice_family("SemilatticeInf")?;
        } else {
            self.order_family(spec.parent)?;
        }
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
                spec.fields
                    .iter()
                    .enumerate()
                    .map(|(i, &field)| {
                        let domain = spec.field_type(b, level, i, Some(extra));
                        (field, domain, if i == 0 { InstImplicit } else { Default })
                    })
                    .collect()
            },
        )?;
        for (i, &name) in spec.fields.iter().enumerate() {
            let ty = spec.field_type(self, level, i, None);
            self.projection(class, name, &[u], &params, ty, i as u64, InstImplicit)?;
        }
        if class == "Lattice" {
            // The meet parent is computed, not a second stored order.
            let a = self.var(1);
            let inst = self.var(0);
            let sup = self.call("Lattice.toSemilatticeSup", &[level], &[a, inst]);
            let order = self.call("SemilatticeSup.toPartialOrder", &[level], &[a, sup]);
            let mut fields = vec![a, order];
            for name in &spec.fields[1..] {
                fields.push(self.call(&format!("Lattice.{name}"), &[level], &[a, inst]));
            }
            let value = self.call("SemilatticeInf.mk", &[level], &fields);
            let result = self.call("SemilatticeInf", &[level], &[a]);
            let major = self.call("Lattice", &[level], &[inst]);
            self.define("Lattice.toSemilatticeInf", &[u],
                &[("α", ty, Implicit), ("self", major, InstImplicit)], result, value, Hints::Abbrev)?;
        }
        Ok(())
    }
}
