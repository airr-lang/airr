//! Compile the direct successor-of-recursive-call pattern as a loop.
//! The checker for the original function has already established that its
//! only work per cell is one successor and one descent to the direct tail.
use super::{FunctionId, Position, Project, Ty, UnaryTerm, list};
use crate::modules::Item;
use crate::parser::{BindingKind, Expr, Statement};
use airr_proof_ir::ListBody;

type Nodes<'a> = [(Expr<'a>, Position)];

fn argument<'s, 'a>(expr: &'s Nodes<'a>) -> Option<(&'s str, &'s Nodes<'a>)> {
    let [
        (
            Expr::Callee {
                name,
                dotted: false,
            },
            _,
        ),
        inner @ ..,
        (Expr::ArgumentValue(n), _),
        (
            Expr::Call {
                arguments, types, ..
            },
            _,
        ),
    ] = expr
    else {
        return None;
    };
    (inner.len() == *n && arguments.len() == 1 && types.is_empty()).then_some((name, inner))
}

fn apply<'a>(expr: &Nodes<'a>, mut value: Vec<(Expr<'a>, Position)>) -> Vec<(Expr<'a>, Position)> {
    let pos = expr[0].1;
    let size = value.len();
    value.insert(0, expr[0].clone());
    value.push((Expr::ArgumentValue(size), pos));
    value.push(expr[expr.len() - 1].clone());
    value
}

pub(super) fn assign<'a>(
    name: &'a str,
    kind: BindingKind,
    value: Vec<(Expr<'a>, Position)>,
) -> Statement<'a> {
    let pos = value[0].1;
    let mut statement = Statement::from_expression(value);
    statement.binding = Some((name, pos));
    statement.binding_kind = kind;
    statement
}

pub(crate) fn count_loop<'a>(
    project: &Project<'a>,
    id: FunctionId,
    input: &Ty,
) -> Option<Vec<Statement<'a>>> {
    let FunctionId::Free(owner, index) = id else {
        return None;
    };
    let f = &project.modules[owner].file.functions[index];
    let ([param], [stmt]) = (f.parameters.as_slice(), f.body.as_slice()) else {
        return None;
    };
    let [(Expr::Move(xs), _), (Expr::Match(arms), pos)] = stmt.expression.as_slice() else {
        return None;
    };
    if *xs != param.name || arms.len() != 2 {
        return None;
    }
    let Ty::Enum(data) = input else { return None };
    let [element] = data.0.arguments.as_slice() else {
        return None;
    };
    // The loop can drop an element earlier than recursion would. Skip
    // it for elements whose resource or loan lifetime might be observable.
    if element.owns_resources() || element.carries_borrow() {
        return None;
    }
    let nil = arms.iter().position(|a| a.bindings.is_empty())?;
    let cons = 1 - nil;
    let [zero] = arms[nil].body.as_slice() else {
        return None;
    };
    let [step] = arms[cons].body.as_slice() else {
        return None;
    };
    let ["_", rest] = arms[cons].bindings.as_slice() else {
        return None;
    };
    let [(Expr::Name(_), _)] = zero.expression.as_slice() else {
        return None;
    };
    let (_, inner) = argument(&step.expression)?;
    let (outer, argument_nodes) = argument(inner)?;
    let (callee, tail, boxed) = if project
        .resolve_item(owner, outer, *pos, None)
        .ok()
        .flatten()
        == Some(Item::Function(owner, index))
    {
        (outer, argument_nodes, false)
    } else {
        let (callee, tail) = argument(argument_nodes)?;
        (callee, tail, true)
    };
    let t = match tail {
        [(Expr::Move(t), _)] if project.is_std_list(data) => t,
        [
            (Expr::Move(t), _),
            (Expr::ArgumentValue(_), _),
            (
                Expr::Method {
                    name: "into_inner", ..
                },
                _,
            ),
        ] => t,
        _ => return None,
    };
    if t != rest
        || project.resolve_item(owner, callee, *pos, None).ok()?
            != Some(Item::Function(owner, index))
    {
        return None;
    }
    let checked = list::definition(project, owner, index, element).ok()?;
    if &checked.list != data
        || !matches!(
            checked.body,
            ListBody::Count {
                base: 0,
                step: UnaryTerm::Open(1)
            }
        )
    {
        return None;
    }

    // Use identifiers accepted by both the checker and Rust emitter.
    // Avoid collisions with either binding visible in the rewritten arm.
    let mut names = [
        "__airr_rest",
        "__airr_count",
        "__airr_rest_1",
        "__airr_count_1",
    ]
    .into_iter()
    .filter(|name| name != xs && name != rest);
    let cursor = names.next()?;
    let count = names.next()?;
    let moved = |name| vec![(Expr::Move(name), stmt.expression[0].1)];
    let counter = || {
        if boxed {
            moved(count)
        } else {
            vec![(Expr::Name(count.into()), f.pos)]
        }
    };
    let mut branches = arms.clone();
    branches[nil].body = vec![Statement::from_expression(vec![(
        Expr::Break,
        arms[nil].pos,
    )])];
    branches[cons].body = vec![
        assign(cursor, BindingKind::Update, tail.to_vec()),
        assign(
            count,
            BindingKind::Update,
            apply(
                &step.expression,
                if boxed {
                    apply(inner, counter())
                } else {
                    counter()
                },
            ),
        ),
    ];
    let mut next = moved(cursor);
    next.push((Expr::Match(branches), *pos));
    let repeat = Expr::While {
        condition: vec![(Expr::Name("true".into()), inner[0].1)],
        body: vec![Statement::from_expression(next)],
    };
    Some(vec![
        assign(cursor, BindingKind::Declare, moved(xs)),
        assign(count, BindingKind::Declare, zero.expression.clone()),
        Statement::from_expression(vec![(repeat, f.pos)]),
        Statement::from_expression(counter()),
    ])
}
