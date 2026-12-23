//! Project the *checked kernel type* of a scalar theorem into integer VCs.
//! Never interpret a source-level operator, overloaded name or proof script
//! as evidence. Unsupported constants and nonstandard instances fail closed.
use super::*;
use crate::vc::{Sort, V};

struct Instance<'a> {
    env: &'a Pending,
    locals: Vec<Option<V>>,
    obligations: Vec<V>,
    fuel: usize,
}

impl Solution {
    /// Each argument is a mathematical integer expression from the caller.
    /// The caller must prove every obligation in order before using the result.
    pub fn integer_instance(&self, args: &[V]) -> Result<(Vec<V>, V)> {
        ensure!(
            matches!(self.axiom_report().used.as_deref(), Some([])),
            "integer theorem depends on axioms"
        );
        self.env.project_integer(self.root, args)
    }
}

impl Goal {
    /// Instantiate the checked statement of an open goal, without evidence.
    /// Only conditional previews may treat the conclusion as a hypothesis.
    pub fn integer_obligation(&self, args: &[V]) -> Result<(Vec<V>, V)> {
        let root = self.env.find(&self.name).context("missing goal")?.name;
        self.env.project_integer(root, args)
    }
}

impl Pending {
    fn project_integer(&self, root: NameId, args: &[V]) -> Result<(Vec<V>, V)> {
        let mut ctx = Instance {
            env: self,
            locals: vec![],
            obligations: vec![],
            fuel: 4096,
        };
        let mut ty = self.declaration(root).context("missing theorem")?.ty;
        let mut args = args.iter();
        while let Expr::Forall(binder) = self.expr(ty) {
            ensure!(ctx.locals.len() < 128, "too many theorem binders");
            let domain = binder.domain;
            if ctx.named(domain, "Nat") || ctx.named(domain, "Int") {
                let x = args.next().context("missing integer argument")?;
                ensure!(x.ty() == Sort::Int, "expected integer argument");
                if ctx.named(domain, "Nat") {
                    ctx.obligations.push(V::from(0).le(x));
                }
                ctx.locals.push(Some(x.clone()));
            } else if binder.name == NameId(0) && ctx.named(binder.body, "False") {
                // The frontend encodes !P as the anonymous arrow P -> False.
                // Keep it as a conclusion. Named requires remain obligations.
                break;
            } else {
                let premise = ctx.expression(domain, 0)?;
                ensure!(premise.ty() == Sort::Bool, "unsupported theorem binder");
                ctx.obligations.push(premise);
                // Keep de Bruijn indices aligned. A proof is never an operand.
                ctx.locals.push(None);
            }
            ty = binder.body;
        }
        ensure!(args.next().is_none(), "extra integer argument");
        let conclusion = ctx.expression(ty, 0)?;
        ensure!(
            conclusion.ty() == Sort::Bool,
            "expected integer proposition"
        );
        Ok((ctx.obligations, conclusion))
    }
}

impl Instance<'_> {
    fn named(&self, id: ExprId, path: &str) -> bool {
        matches!(self.env.expr(id), Expr::Const(name, levels)
            if levels.is_empty() && self.env.find(path).is_some_and(|d| d.name == *name))
    }

    fn expression(&mut self, mut id: ExprId, depth: usize) -> Result<V> {
        ensure!(
            depth < 64 && self.fuel != 0,
            "integer theorem expression limit"
        );
        self.fuel -= 1;
        match self.env.expr(id) {
            Expr::BVar(i) => {
                return self
                    .locals
                    .iter()
                    .rev()
                    .nth(usize::try_from(*i)?)
                    .and_then(Clone::clone)
                    .context("unsupported theorem variable");
            }
            Expr::Nat(n) => return Ok(V::from(n.parse::<i128>()?)),
            // Inside a premise or connective a proposition-valued domain
            // is implication. No dependent use of its proof may escape.
            Expr::Forall(binder) => {
                let premise = self.expression(binder.domain, depth + 1)?;
                ensure!(premise.ty() == Sort::Bool, "expected implication");
                if self.named(binder.body, "False") {
                    return Ok(premise.not());
                }
                self.locals.push(None);
                let conclusion = self.expression(binder.body, depth + 1)?;
                self.locals.pop();
                ensure!(conclusion.ty() == Sort::Bool, "expected implication");
                return Ok(premise.implies(conclusion));
            }
            _ => (),
        }
        let mut args = Vec::new();
        while let Expr::App(f, x) = self.env.expr(id) {
            ensure!(args.len() < 4, "unsupported integer application");
            args.push(*x);
            id = *f;
        }
        args.reverse();
        let Expr::Const(head, _) = self.env.expr(id) else {
            bail!("unsupported integer expression")
        };
        let op = self.env.display_name(*head);
        let (x, y) = match (op.as_str(), args.as_slice()) {
            ("Nat.zero", []) => return Ok(0.into()),
            ("Nat.succ", &[x]) => return Ok(self.expression(x, depth + 1)?.plus(1)),
            ("Int.ofNat", &[x]) => return self.expression(x, depth + 1),
            ("Int.neg" | "Int.negOfNat", &[x]) => {
                return Ok(V::from(0).minus(self.expression(x, depth + 1)?));
            }
            ("Int.negSucc", &[x]) => {
                return Ok(V::from(-1).minus(self.expression(x, depth + 1)?));
            }
            ("Eq", &[ty, x, y]) if self.named(ty, "Nat") || self.named(ty, "Int") => (x, y),
            ("LE.le", &[ty, inst, x, y])
                if self.named(ty, "Nat") && self.named(inst, "instLENat")
                    || self.named(ty, "Int") && self.named(inst, "Int.instLEInt") =>
            {
                (x, y)
            }
            ("LT.lt", &[ty, inst, x, y])
                if self.named(ty, "Nat") && self.named(inst, "instLTNat")
                    || self.named(ty, "Int") && self.named(inst, "Int.instLTInt") =>
            {
                (x, y)
            }
            (
                "Nat.add" | "Nat.mul" | "Nat.sub" | "Nat.div" | "Nat.mod" | "Int.add" | "Int.mul"
                | "Int.sub" | "And" | "Or",
                &[x, y],
            ) => (x, y),
            ("Nat.pow", _) => bail!(
                "unsupported integer theorem operation Nat.pow in local apply. Pass the power as a Nat parameter and prove its value with a bounded shift in the caller."
            ),
            _ => bail!("unsupported integer theorem operation {op}"),
        };
        let a = self.expression(x, depth + 1)?;
        let b = self.expression(y, depth + 1)?;
        Ok(match op.as_str() {
            "Eq" => a.eqv(b),
            "LE.le" => a.le(b),
            "LT.lt" => a.lt(b),
            "And" => a.and(b),
            "Or" => a.or(b),
            "Nat.add" | "Int.add" => a.plus(b),
            "Nat.mul" | "Int.mul" => a.times(b),
            "Int.sub" => a.minus(b),
            "Nat.sub" => {
                // Natural subtraction truncates at zero. Only use ordinary
                // subtraction when the caller can rule out truncation.
                self.obligations.push(b.le(&a));
                a.minus(b)
            }
            "Nat.div" | "Nat.mod" => {
                self.obligations.push(V::from(0).lt(&b));
                let (q, r) = match b.node() {
                    crate::vc::Node::Int(n)
                        if let Ok(width) = u32::try_from(*n)
                            && let Some(width) = std::num::NonZeroU32::new(width) =>
                    {
                        a.div_rem_positive(width)
                    }
                    _ => a.div_rem(&b),
                };
                if op == "Nat.div" { q } else { r }
            }
            _ => unreachable!(),
        })
    }
}
