//! A cancellation or distributivity class is a proposition about earlier
//! operation instances. Its field uses those operations, not fresh ones.
use super::*;

struct Mixin {
    field: &'static str,
    left: bool,
    operations: &'static [(&'static str, &'static str)],
}

impl Mixin {
    fn new(class: &str) -> Option<Self> {
        const MUL: &[(&str, &str)] = &[("*", "Mul")];
        const ADD: &[(&str, &str)] = &[("+", "Add")];
        const BOTH: &[(&str, &str)] = &[("*", "Mul"), ("+", "Add")];
        let (field, left, operations) = match class {
            "IsLeftCancelMul" => ("mul_left_cancel", true, MUL),
            "IsRightCancelMul" => ("mul_right_cancel", false, MUL),
            "IsLeftCancelAdd" => ("add_left_cancel", true, ADD),
            "IsRightCancelAdd" => ("add_right_cancel", false, ADD),
            "LeftDistribClass" => ("left_distrib", true, BOTH),
            "RightDistribClass" => ("right_distrib", false, BOTH),
            _ => return None,
        };
        Some(Self {
            field,
            left,
            operations,
        })
    }

    fn law(&self, b: &mut Builder, level: LevelId, extra: usize) -> ExprId {
        // The telescope is α, operation(s), recursor locals or self, a, b, c.
        let n = extra + self.operations.len();
        let implicit = if self.operations.len() == 1 {
            BinderInfo::StrictImplicit
        } else {
            Default
        };
        let args = [
            ("a", b.var(n), Default),
            ("b", b.var(n + 1), implicit),
            ("c", b.var(n + 2), implicit),
        ];
        // Right cancellation binds its common factor first. Right
        // distributivity binds the common factor after the two summands.
        let (a, x, y) = if !self.left && self.operations.len() == 2 {
            (b.var(0), b.var(2), b.var(1))
        } else {
            (b.var(2), b.var(1), b.var(0))
        };
        let ty = b.var(n + 3);
        let sort = b.level(Level::Succ(level));
        let op = b.var(n + 2);
        let field = if self.operations[0].0 == "*" {
            "Mul.mul"
        } else {
            "Add.add"
        };
        let combine = |b: &mut Builder, v| {
            let (l, r) = if self.left { (a, v) } else { (v, a) };
            b.call(field, &[level], &[ty, op, l, r])
        };
        let (ax, ay) = (combine(b, x), combine(b, y));
        let result = if self.operations.len() == 1 {
            let h = b.call("Eq", &[sort], &[ty, ax, ay]);
            let (t, x, y) = (b.var(n + 4), b.var(2), b.var(1));
            let eq = b.call("Eq", &[sort], &[t, x, y]);
            b.arrow_type(h, eq)
        } else {
            let add = b.var(n + 1);
            let sum = b.call("Add.add", &[level], &[ty, add, x, y]);
            let lhs = combine(b, sum);
            let rhs = b.call("Add.add", &[level], &[ty, add, ax, ay]);
            b.call("Eq", &[sort], &[ty, lhs, rhs])
        };
        b.telescope(&args, result, false)
    }
}

impl Builder {
    pub(in crate::inductive) fn algebra_mixin(
        &mut self,
        class: &str,
        carrier: usize,
        level: LevelId,
        locals: &IndexMap<String, usize>,
        args: &mut Vec<ExprId>,
    ) -> Result<bool> {
        let Some(mixin) = Mixin::new(class) else {
            return Ok(false);
        };
        // Reuse the infix resolver so x * y and the class domain share
        // exactly the same parent projections, including MulOneClass.toMul.
        for &(symbol, parent) in mixin.operations {
            let prefix = self
                .projected_operator(symbol, Some(carrier))?
                .with_context(|| format!("{class} requires an earlier {parent} instance"))?;
            let (root, path) = prefix[1..]
                .split_last()
                .context("missing algebra instance")?;
            let slot = locals.get(&root.text).context("unknown algebra instance")?;
            let path = path
                .iter()
                .rev()
                .map(|p| p.native_projection().context("unknown parent projection"))
                .collect::<Result<Vec<_>>>()?;
            let mut witness = self.var(locals.len() - 1 - *slot);
            for step in path {
                witness = self.call(step, &[level], &[args[0], witness]);
            }
            args.push(witness);
        }
        let name = self.path(class)?;
        if self.declarations.contains_key(&name) {
            return Ok(true);
        }
        let u = self.label("u");
        let level = self.level(Level::Param(u));
        let sort = self.level(Level::Succ(level));
        let mut params = vec![("α", self.node(Expr::Sort(sort)), Default)];
        for (i, &(_, parent)) in mixin.operations.iter().enumerate() {
            let a = self.var(i);
            let ty = self.call(parent, &[level], &[a]);
            params.push((if i == 0 { "inst" } else { "inst_1" }, ty, InstImplicit));
        }
        let prop = self.node(Expr::Sort(LevelId(0)));
        self.family(
            class,
            &[u],
            &params,
            prop,
            Some("u_1"),
            ["mk"],
            |b, _, n| vec![(mixin.field, mixin.law(b, level, n), Default)],
        )?;
        let result = mixin.law(self, level, 1);
        self.projection(class, mixin.field, &[u], &params, result, 0, InstImplicit)?;
        Ok(true)
    }
}
