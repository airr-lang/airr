//! Specialize an ordinary AirR function as a transparent lambda. The theorem
//! contains its real body, with no imported definition or extra axiom.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub enum FunctionType {
    Param(usize),
    Pair(usize, usize),
}

#[derive(Clone, serde::Serialize)]
pub enum FunctionParameter {
    Value(FunctionType),
    Callback(Vec<FunctionType>, FunctionType),
}

#[derive(Clone, Copy, serde::Serialize)]
pub enum FunctionOp {
    Arg(usize),
    Fst,
    Snd,
    Pair,
    Apply(usize),
}

#[derive(Clone, serde::Serialize)]
pub struct SourceFunction {
    pub generics: Vec<String>,
    pub parameters: Vec<FunctionParameter>,
    pub result: FunctionType,
    pub body: Vec<FunctionOp>,
}

impl SourceFunction {
    // In a pointwise body there is only one possible source of an index.
    // All callbacks take it first, and none can produce a different one.
    // Thus their other types may vary with that index, even if the value
    // argument comes after a callback in the ordinary function.
    fn pointwise_index(&self) -> Option<usize> {
        use FunctionParameter::{Callback, Value};
        use FunctionType::Param;
        let mut index = None;
        for (i, parameter) in self.parameters.iter().enumerate() {
            match parameter {
                Value(Param(0)) if index.is_none() => index = Some(i),
                Callback(inputs, Param(output))
                    if *output != 0
                        && matches!(inputs.as_slice(), [Param(0), rest @ ..]
                            if rest.iter().all(|t| matches!(t, Param(j) if *j != 0))) => {}
                _ => return None,
            }
        }
        index.filter(|_| self.parameters.len() > 1)
    }
}

#[derive(Clone)]
pub(super) struct Template {
    pub ty: ExprId,
    pub params: Vec<NameId>,
    // Open over the implicit type arguments only.
    pub value: ExprId,
    pub pointwise: Option<(ExprId, ExprId)>,
}

impl Builder {
    pub(super) fn source_function(&mut self, f: &SourceFunction) -> Result<Template> {
        let params: Vec<_> = (0..f.generics.len())
            .map(|i| self.name(NameId(0), &format!("u_fn_{i}")))
            .collect();
        let levels: Vec<_> = params
            .iter()
            .map(|&u| self.level(Level::Param(u)))
            .collect();
        let (ty, value) = self.source_lambda(f, &levels, None)?;
        let pointwise = f
            .pointwise_index()
            .map(|index| self.source_lambda(f, &levels, Some(index)))
            .transpose()?;
        Ok(Template {
            ty,
            params,
            value,
            pointwise,
        })
    }

    fn source_lambda(
        &mut self,
        f: &SourceFunction,
        levels: &[LevelId],
        index: Option<usize>,
    ) -> Result<(ExprId, ExprId)> {
        use FunctionParameter::{Callback, Value};
        use FunctionType::{Pair, Param};
        let n = f.generics.len();
        let m = f.parameters.len();
        let mut data = vec![false; n];
        let var = |b: &mut Self, k: usize, i: usize, at: Option<usize>| -> Result<_> {
            ensure!(i < n, "invalid source type parameter");
            let ty = b.node(Expr::BVar((n + k - 1 - i) as u64));
            if let Some(at) = at
                && i != 0
            {
                ensure!(at < k, "unbound source function index");
                let arg = b.node(Expr::BVar((k - 1 - at) as u64));
                return Ok(b.node(Expr::App(ty, arg)));
            }
            Ok(ty)
        };
        let mut product =
            |b: &mut Self, k, name: &str, a: usize, c: usize, fields: &[ExprId]| -> Result<_> {
                let types = [var(b, k, a, index)?, var(b, k, c, index)?];
                data[a] = true;
                data[c] = true;
                let name = b.path(name)?;
                let op = b.node(Expr::Const(name, Box::new([levels[a], levels[c]])));
                let op = b.apply(op, &types);
                Ok(b.apply(op, fields))
            };
        let arg = |b: &mut Self, i: usize| -> Result<_> {
            let ty = f.parameters.get(i).context("invalid source argument")?;
            Ok((ty, b.node(Expr::BVar((m - 1 - i) as u64))))
        };
        let mut stack = Vec::new();
        for &op in &f.body {
            use FunctionOp as Op;
            let term = match op {
                Op::Arg(i) => {
                    let (Value(ty), x) = arg(self, i)? else {
                        anyhow::bail!("expected a data argument")
                    };
                    (*ty, x)
                }
                Op::Pair => {
                    let (Some((Param(c), y)), Some((Param(a), x))) = (stack.pop(), stack.pop())
                    else {
                        anyhow::bail!("expected two type parameters for the pair")
                    };
                    (Pair(a, c), product(self, m, "Prod.mk", a, c, &[x, y])?)
                }
                Op::Fst | Op::Snd => {
                    let Some((Pair(a, c), p)) = stack.pop() else {
                        anyhow::bail!("expected a pair for projection")
                    };
                    let (key, i) = if matches!(op, Op::Fst) {
                        ("Prod.fst", a)
                    } else {
                        ("Prod.snd", c)
                    };
                    (Param(i), product(self, m, key, a, c, &[p])?)
                }
                Op::Apply(i) => {
                    let (Callback(inputs, result), mut fun) = arg(self, i)? else {
                        anyhow::bail!("expected a function argument")
                    };
                    let start = stack
                        .len()
                        .checked_sub(inputs.len())
                        .context("missing function input")?;
                    for (&expected, (ty, x)) in inputs.iter().zip(stack.drain(start..)) {
                        ensure!(ty == expected, "source function input type mismatch");
                        fun = self.node(Expr::App(fun, x));
                    }
                    (*result, fun)
                }
            };
            stack.push(term);
        }
        let (ty, mut value) = stack.pop().context("missing source body")?;
        ensure!(
            stack.is_empty() && ty == f.result,
            "source function result type mismatch"
        );
        let marker = self.name(NameId(0), ProofPath::FUNCTION);
        let mut domain = |b: &mut Self, k, ty, at| match ty {
            Param(i) => var(b, k, i, at),
            Pair(a, c) => product(b, k, "Prod", a, c, &[]),
        };
        let mut ty = domain(self, m, f.result, index)?;
        for (i, param) in f.parameters.iter().enumerate().rev() {
            let input = match param {
                Value(t) => domain(self, i, *t, None)?,
                Callback(inputs, result) => {
                    // Inside a callback, use its own first binder. The
                    // outer index need not even have been introduced yet.
                    let at = index.map(|_| i);
                    let mut callback = domain(self, i + inputs.len(), *result, at)?;
                    for (j, &input) in inputs.iter().enumerate().rev() {
                        let input = domain(self, i + j, input, at)?;
                        callback = self.pi(marker, input, callback);
                    }
                    callback
                }
            };
            ty = self.pi(marker, input, ty);
            value = self.binder(marker, input, value, BinderInfo::Default, true);
        }
        // Only a type used as a product component requires a successor universe.
        for (i, name) in f.generics.iter().enumerate().rev() {
            let key = self.name(NameId(0), name);
            let u = if data[i] {
                self.level(Level::Succ(levels[i]))
            } else {
                levels[i]
            };
            let mut sort = self.node(Expr::Sort(u));
            if index.is_some() && i != 0 {
                let input = self.node(Expr::BVar((i - 1) as u64));
                sort = self.pi(NameId(0), input, sort);
            }
            ty = self.binder(key, sort, ty, BinderInfo::Implicit, false);
        }
        Ok((ty, value))
    }
}
