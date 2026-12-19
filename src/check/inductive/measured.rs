//! Check the guard and each recursive argument before making a definition
//! available to either the program or the logic.
use super::natural::{digits, plain};
use super::{Diagnostic, Operator, Position, Project, Ty};
use crate::modules::Item;
use crate::parser::{BindingKind, DirectCall, Expr, Function, Statement, TypeName};
use airr_proof_ir::{NatDefinition, NatTail, NatTerm};

pub(crate) fn measured(project: &Project<'_>, owner: usize, f: &Function<'_>) -> Option<NatTail> {
    f.contract.decreases?;
    project
        .contracts
        .borrow()
        .verified(owner, f)?
        .tail
        .as_deref()
        .cloned()
}

// Both the recursive and non-recursive translations need ordinary Nat values.
fn binary_parameters<'a>(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'a>,
    at: Position,
) -> Result<Option<[&'a str; 2]>, Diagnostic> {
    let [a, b] = f.parameters.as_slice() else {
        return Ok(None);
    };
    if f.is_generic()
        || f.const_only
        || f.return_origins.is_reference()
        || f.contract.implicit.is_some()
        || a.name == b.name
        || f.parameters.iter().any(|p| {
            p.name == f.name || p.name == "_" || p.mutable || p.reference || p.default.is_some()
        })
    {
        return Ok(None);
    }
    for ty in [&a.ty, &b.ty, &f.returns] {
        let Some(ty) = ty else { return Ok(None) };
        if !ty.is_nat() || project.resolve_type(owner, ty, at, None)? != Ty::Nat {
            return Ok(None);
        }
    }
    Ok(Some([a.name, b.name]))
}

pub(crate) fn binary_definition(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Option<NatDefinition> {
    if f.contract.decreases.is_some() {
        return measured(project, owner, f).map(NatDefinition::Tail);
    }
    // Only lift a single pure expression, using the same translation as a
    // decreasing function's base case. The first parameter occupies Measure.
    let [body] = f.body.as_slice() else {
        return None;
    };
    if !plain(body)
        || f.is_async
        || f.allow_panic
        || f.tile
        || f.contract.active()
        || f.raises.is_some()
        || f.infer_raises
    {
        return None;
    }
    let [a, b] = binary_parameters(project, owner, f, f.pos).ok()??;
    Some(NatDefinition::Binary {
        parameters: [a.into(), b.into()],
        body: expression(&body.expression, a, b).ok()?,
    })
}

fn error(at: Position, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new("VerificationError", at, message)
}

fn expression(
    nodes: &[(Expr<'_>, Position)],
    measure: &str,
    other: &str,
) -> Result<Vec<NatTerm>, Diagnostic> {
    let mut terms = Vec::new();
    for (node, pos) in nodes {
        let term = match node {
            Expr::Name(s) if s == measure => NatTerm::Measure,
            Expr::Name(s) if s == other => NatTerm::Other,
            Expr::Name(s) if s == "Nat::zero" => NatTerm::Literal("0".into()),
            Expr::Number {
                digits: s,
                negative: false,
            } if let Some(n) = digits(s) => NatTerm::Literal(n),
            Expr::Binary(Operator::Add) => NatTerm::Add,
            Expr::Binary(Operator::Mul) => NatTerm::Mul,
            Expr::Binary(Operator::Sub) => NatTerm::Sub,
            Expr::Binary(Operator::Rem) => NatTerm::Rem,
            _ => {
                return Err(error(
                    *pos,
                    "expected pure Nat arithmetic in a decreasing tail call or its base case",
                ));
            }
        };
        terms.push(term);
    }
    Ok(terms)
}

fn branches<'s, 'a>(
    body: &'s [Statement<'a>],
    measure: &str,
) -> Option<(&'s Statement<'a>, &'s Statement<'a>)> {
    let [body] = body else {
        return None;
    };
    let [
        left,
        right,
        (Expr::Binary(op), _),
        (Expr::If { yes, no: Some(no) }, _),
    ] = body.expression.as_slice()
    else {
        return None;
    };
    let is_measure = |node: &Expr<'_>| matches!(node, Expr::Name(s) if s == measure);
    let zero = |node: &Expr<'_>| match node {
        Expr::Name(s) => s == "Nat::zero",
        Expr::Number {
            digits: s,
            negative: false,
        } => digits(s).as_deref() == Some("0"),
        _ => false,
    };
    let forward = is_measure(&left.0) && zero(&right.0);
    if !forward && !(zero(&left.0) && is_measure(&right.0)) {
        return None;
    }
    let ([yes], [no]) = (yes.as_slice(), no.as_slice()) else {
        return None;
    };
    if !plain(body) || !plain(yes) || !plain(no) {
        return None;
    }
    Some(match op {
        Operator::Eq => (yes, no),
        Operator::Ne => (no, yes),
        Operator::Gt if forward => (no, yes),
        Operator::Lt if !forward => (no, yes),
        _ => return None,
    })
}

fn recursive_call<'s, 'a>(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
    step: &'s Statement<'a>,
    names: [&str; 2],
) -> Result<[&'s [(Expr<'a>, Position)]; 2], Diagnostic> {
    let pos = step.position().unwrap_or(f.pos);
    let invalid_call = || {
        error(
            pos,
            format!(
                "expected a direct tail call to {} with two Nat arguments",
                f.name
            ),
        )
    };
    let call = DirectCall::exact(&step.expression).ok_or_else(invalid_call)?;
    let Some(Item::Function(m, i)) = project.resolve_item(owner, call.name, pos, None)? else {
        return Err(invalid_call());
    };
    if m != owner || !std::ptr::eq(f, &project.modules[m].file.functions[i]) {
        return Err(invalid_call());
    }
    let [(_, left), (_, right)] = call.args.as_slice() else {
        return Err(invalid_call());
    };
    let Some((Expr::Call { arguments, .. }, _)) = step.expression.last() else {
        return Err(invalid_call());
    };
    let args = crate::check::bind_arguments(call.name, &names, arguments, &[*left, *right], pos)?;
    Ok([args[0], args[1]])
}

pub(crate) fn verify_measure(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
    measure: &str,
    at: Position,
) -> Result<NatTail, Diagnostic> {
    let invalid = || {
        error(
            at,
            "decreases requires a binary Nat function with two distinct value parameters",
        )
    };
    if f.contract.has_conditions() {
        return Err(error(
            at,
            "decreases on a function cannot yet be combined with other contracts",
        ));
    }
    let [a, b] = binary_parameters(project, owner, f, at)?.ok_or_else(invalid)?;
    let other = if measure == a {
        b
    } else if measure == b {
        a
    } else {
        return Err(error(at, format!("unknown decreases parameter {measure}")));
    };
    let (base, step) = branches(&f.body, measure).ok_or_else(|| {
        error(at, format!("expected an if testing {measure} against zero and one tail call in the nonzero branch"))
    })?;
    let base = expression(&base.expression, measure, other)?;
    let args = recursive_call(project, owner, f, step, [a, b])?;
    let measure_first = measure == a;
    let index = usize::from(!measure_first);
    let (arg, next) = (args[index], args[1 - index]);
    let mut terms = expression(arg, measure, other)?;
    let dividend = match terms.as_slice() {
        [NatTerm::Literal(n)] if n == "0" => None,
        [_, .., NatTerm::Measure, NatTerm::Rem] => {
            terms.truncate(terms.len() - 2);
            Some(terms)
        }
        _ => {
            return Err(error(
                arg[0].1,
                format!(
                    "cannot prove strict decrease of {measure} in {}: expected 0 or a remainder modulo {measure}",
                    f.name
                ),
            ));
        }
    };
    let tail = NatTail {
        parameters: [a.into(), b.into()],
        measure_first,
        base,
        next: expression(next, measure, other)?,
        dividend,
    };
    let pos = step.position().unwrap_or(at);
    let name = project.proof_name(owner, f.name);
    let report = tail.check(&name, project.proof_options()).map_err(|why| {
        project.rejected_proof(&name, &why);
        super::error(project, owner, pos, f.name, why)
    })?;
    project.report_axioms(&report);
    Ok(tail)
}

pub(in crate::check) fn tail_statements<'a>(
    project: &Project<'a>,
    f: &Function<'a>,
    tail: NatTail,
) -> Vec<Statement<'a>> {
    use super::iteration::assign;
    let pos = f.pos;
    let index = usize::from(!tail.measure_first);
    let mut fresh = [
        "__airr_n",
        "__airr_x",
        "__airr_next_n",
        "__airr_next_x",
        "__airr_n1",
        "__airr_x1",
    ]
    .into_iter()
    .filter(|s| f.parameters.iter().all(|p| p.name != *s));
    let [n, x, nn, nx] = std::array::from_fn(|_| fresh.next().unwrap());
    let name = |s: &str| (Expr::Name(s.into()), pos);
    let declare = |s, value| {
        let mut statement = assign(s, BindingKind::Declare, value);
        statement.annotation = Some(TypeName::Named("Nat".into()));
        statement
    };
    let nodes = |terms: Vec<NatTerm>| {
        terms
            .into_iter()
            .map(|term| {
                let node = match term {
                    NatTerm::Measure => return name(n),
                    NatTerm::Other => return name(x),
                    NatTerm::Literal(s) => Expr::Number {
                        digits: project.keep_source(s),
                        negative: false,
                    },
                    NatTerm::Add => Expr::Binary(Operator::Add),
                    NatTerm::Mul => Expr::Binary(Operator::Mul),
                    NatTerm::Sub => Expr::Binary(Operator::Sub),
                    NatTerm::Rem => Expr::Binary(Operator::Rem),
                };
                (node, pos)
            })
            .collect::<Vec<_>>()
    };
    let measure = if let Some(dividend) = tail.dividend {
        let mut value = nodes(dividend);
        value.extend([name(n), (Expr::Binary(Operator::Rem), pos)]);
        value
    } else {
        vec![name("Nat::zero")]
    };
    // Both arguments see the old state, including when their order is swapped.
    let repeat = Expr::While {
        condition: vec![
            name(n),
            name("Nat::zero"),
            (Expr::Binary(Operator::Ne), pos),
        ],
        body: vec![
            declare(nn, measure),
            declare(nx, nodes(tail.next)),
            assign(n, BindingKind::Update, vec![name(nn)]),
            assign(x, BindingKind::Update, vec![name(nx)]),
        ],
    };
    vec![
        declare(n, vec![name(f.parameters[index].name)]),
        declare(x, vec![name(f.parameters[1 - index].name)]),
        Statement::from_expression(vec![(repeat, pos)]),
        Statement::from_expression(nodes(tail.base)),
    ]
}
