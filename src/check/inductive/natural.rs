//! Recognize a pure unary match once for the interpreter, AOT and proofs.
//! Each recursive call must take exactly the predecessor bound by this arm.
use super::{FunctionId, Operator, Position, Project, Ty};
use crate::modules::Item;
use crate::parser::{Access, BindingKind, Expr, Statement, TypeName};
use airr_proof_ir::{NatFold, NatStep};

pub(super) fn plain(statement: &Statement<'_>) -> bool {
    statement.binding.is_none()
        && statement.pattern.is_none()
        && statement.destination.is_empty()
        && statement.annotation.is_none()
}

pub(super) fn digits(s: &str) -> Option<String> {
    if s.is_empty() || !s.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let s = s.trim_start_matches('0');
    Some(if s.is_empty() { "0" } else { s }.into())
}

pub(crate) struct Recursion<'a> {
    pub fold: NatFold,
    input: &'a str,
    predecessor: &'a str,
    base: Position,
    positions: Vec<Position>,
    pos: Position,
}

pub(crate) fn recursion<'a>(project: &Project<'a>, id: FunctionId) -> Option<Recursion<'a>> {
    let FunctionId::Free(owner, index) = id else {
        return None;
    };
    let f = &project.modules[owner].file.functions[index];
    let ([param], [body]) = (f.parameters.as_slice(), f.body.as_slice()) else {
        return None;
    };
    let [(Expr::Name(n), _), (Expr::Match(arms), _)] = body.expression.as_slice() else {
        return None;
    };
    if n != param.name
        || !plain(body)
        || arms.len() != 2
        || f.is_generic()
        || f.is_async
        || f.const_only
        || f.allow_panic
        || f.tile
        || f.contract.active()
        || param.mutable
        || param.reference
        || f.return_origins.is_reference()
        || f.raises.is_some()
        || f.infer_raises
        || !param.ty.as_ref()?.is_nat()
        || !f.returns.as_ref()?.is_nat()
        || project
            .resolve_type(owner, param.ty.as_ref()?, f.pos, None)
            .ok()?
            != Ty::Nat
    {
        return None;
    }
    let zero = arms.iter().position(|a| a.variant == "Nat::zero")?;
    let (base, step) = (&arms[zero], &arms[1 - zero]);
    let [k] = step.bindings.as_slice() else {
        return None;
    };
    if !base.bindings.is_empty()
        || step.variant != "Nat::succ"
        || !step.references.is_empty()
        || !step.null_fields.is_empty()
        || *k == "_"
        || *k == param.name
        || *k == f.name
        || n == f.name
    {
        return None;
    }
    let ([initial], [next]) = (base.body.as_slice(), step.body.as_slice()) else {
        return None;
    };
    if !plain(initial) || !plain(next) {
        return None;
    }
    let base = match initial.expression.as_slice() {
        [(Expr::Name(s), _)] if s == "Nat::zero" => "0".into(),
        [
            (
                Expr::Number {
                    digits: s,
                    negative: false,
                },
                _,
            ),
        ] => digits(s)?,
        _ => return None,
    };
    let mut fold = NatFold { base, step: vec![] };
    let mut positions = vec![];
    let mut calls = vec![];
    let mut depth = 0usize;
    let mut recursive = false;
    for (i, (node, pos)) in next.expression.iter().enumerate() {
        let op = match node {
            Expr::Name(s) if s == k => NatStep::Predecessor,
            // In this arm the original argument denotes succ(k) at each
            // iteration. It is never a valid recursive argument.
            Expr::Name(s) if s == n => {
                fold.step.push(NatStep::Predecessor);
                positions.push(*pos);
                NatStep::Succ
            }
            Expr::Name(s) if s == "Nat::zero" => NatStep::Literal("0".into()),
            Expr::Number {
                digits: s,
                negative: false,
            } => NatStep::Literal(digits(s)?),
            Expr::Binary(Operator::Add) => NatStep::Add,
            Expr::Binary(Operator::Mul) => NatStep::Mul,
            Expr::Callee {
                name,
                dotted: false,
            } => {
                calls.push((name, i, depth));
                continue;
            }
            Expr::ArgumentValue(_) => continue,
            Expr::Call {
                name,
                dotted: false,
                arguments,
                types,
                ..
            } => {
                let (callee, start, before) = calls.pop()?;
                let [arg] = arguments.as_slice() else {
                    return None;
                };
                let (Expr::ArgumentValue(size), _) = next.expression.get(i - 1)? else {
                    return None;
                };
                if name != callee
                    || depth != before + 1
                    || start + size + 2 != i
                    || !types.is_empty()
                    || arg.label.is_some()
                    || arg.access != Access::Read
                {
                    return None;
                }
                if name.as_ref() == "Nat::succ" {
                    positions.push(*pos);
                    fold.step.push(NatStep::Succ);
                } else {
                    if *size != 1
                        || fold.step.last() != Some(&NatStep::Predecessor)
                        || project.resolve_item(owner, name, *pos, None).ok()?
                            != Some(Item::Function(owner, index))
                    {
                        return None;
                    }
                    *fold.step.last_mut()? = NatStep::Previous;
                    *positions.last_mut()? = *pos;
                    recursive = true;
                }
                continue;
            }
            _ => return None,
        };
        if matches!(op, NatStep::Add | NatStep::Mul) {
            if depth < 2 {
                return None;
            }
            depth -= 1;
        } else {
            depth += 1;
        }
        fold.step.push(op);
        positions.push(*pos);
    }
    if !recursive || depth != 1 || !calls.is_empty() {
        return None;
    }
    Some(Recursion {
        fold,
        input: param.name,
        predecessor: k,
        base: initial.expression[0].1,
        positions,
        pos: f.pos,
    })
}

impl<'a> Recursion<'a> {
    // At loop entry acc = f(k). Build the next value before increasing k.
    pub(in crate::check) fn statements(self, project: &Project<'a>) -> Vec<Statement<'a>> {
        use super::iteration::assign;
        let pos = self.pos;
        let k = self.predecessor;
        // Only the input and predecessor are in scope. Four names leave
        // two fresh locals even if the source already uses two of them.
        let mut fresh = ["__airr_acc", "__airr_next", "__airr_acc1", "__airr_next1"]
            .into_iter()
            .filter(|s| *s != self.input && *s != k);
        let (acc, next) = (fresh.next().unwrap(), fresh.next().unwrap());
        let name = |s: &str| (Expr::Name(s.into()), pos);
        let declare = |s, value| {
            let mut statement = assign(s, BindingKind::Declare, value);
            statement.annotation = Some(TypeName::Named("Nat".into()));
            statement
        };
        let number = |s| Expr::Number {
            digits: project.keep_source(s),
            negative: false,
        };
        let one = || Expr::Number {
            digits: "1",
            negative: false,
        };
        let mut step = Vec::new();
        for (op, at) in self.fold.step.into_iter().zip(self.positions) {
            let node = match op {
                NatStep::Predecessor => Expr::Name(k.into()),
                NatStep::Previous => Expr::Name(acc.into()),
                NatStep::Literal(n) => number(n),
                NatStep::Succ => {
                    step.push((one(), at));
                    Expr::Binary(Operator::Add)
                }
                NatStep::Add => Expr::Binary(Operator::Add),
                NatStep::Mul => Expr::Binary(Operator::Mul),
            };
            step.push((node, at));
        }
        let repeat = Expr::While {
            condition: vec![name(k), name(self.input), (Expr::Binary(Operator::Lt), pos)],
            body: vec![
                declare(next, step),
                assign(acc, BindingKind::Update, vec![name(next)]),
                assign(
                    k,
                    BindingKind::Update,
                    vec![name(k), (one(), pos), (Expr::Binary(Operator::Add), pos)],
                ),
            ],
        };
        vec![
            declare(k, vec![name("Nat::zero")]),
            declare(acc, vec![(number(self.fold.base), self.base)]),
            Statement::from_expression(vec![(repeat, pos)]),
            Statement::from_expression(vec![name(acc)]),
        ]
    }
}
