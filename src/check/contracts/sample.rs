//! Each row is a separate concrete call. Its facts and element identities
//! live only in this verifier, never in the proof of the function.
use super::*;
use crate::parser::samples::{Float, Literal, Row, types};

#[derive(Default)]
pub(super) struct Cells {
    ids: HashMap<Literal, usize>,
    arrays: HashMap<V, Vec<Term>>,
}

impl Cells {
    pub(super) fn read(&self, seq: &Seq, index: &V) -> Option<Term> {
        let airr_proof_ir::vc::Node::Int(i) = index.node() else {
            return None;
        };
        self.arrays
            .get(&seq.data)?
            .get(usize::try_from(*i).ok()?)
            .cloned()
    }
}

fn materialize(
    v: &mut Verifier<'_, '_>,
    s: &mut State,
    value: &Literal,
    expected: &mut Term,
    at: Position,
) -> Result<(), Diagnostic> {
    let bad = || {
        error(
            at,
            "unsupported plan result or argument in a verified contract",
        )
    };
    match (value, &mut *expected) {
        (Literal::Bool(b), Term::Bool(x)) => *x = V::boolean(*b),
        (Literal::Float(n), Term::Float(_, _, nan_bits)) => {
            let (fmt, bits) = match n {
                Float::F32(bits) => (Format::F32, u64::from(*bits)),
                Float::F64(bits) => (Format::F64, *bits),
            };
            // A NaN in the table denotes any payload.
            let concrete = Term::Float(fmt, V::from(fmt.rank(bits)), nan_bits.clone());
            expected.same_sort(&concrete, at)?;
            *expected = concrete;
        }
        (Literal::Integer(ty, n), target) => {
            let concrete = machine::result(ty, V::from(*n));
            target.same_sort(&concrete, at)?;
            *target = concrete;
        }
        (Literal::Unit, Term::Unit) => (),
        (Literal::Tuple(values), Term::Tuple(fields)) if values.len() == fields.len() => {
            for (field, item) in fields.iter_mut().zip(values) {
                materialize(v, s, item, field, at)?;
            }
        }
        (Literal::Record { .. } | Literal::Positional { .. }, Term::Record(r)) => {
            let def = &v.project.modules[r.decl.0].file.structs[r.decl.1];
            for (i, (name, _, _)) in def.fields.iter().enumerate() {
                let field = match value {
                    Literal::Record { fields, .. } => &fields[i].1,
                    Literal::Positional { fields, .. } => &fields[i],
                    _ => unreachable!(),
                };
                materialize(v, s, field, r.fields.get_mut(name).ok_or_else(bad)?, at)?;
            }
            v.invariants(s, expected, Some(at))?;
        }
        (Literal::Variant { tag, fields, .. }, Term::Enum(e)) => {
            let def = &v.project.modules[e.decl.0].file.enums[e.decl.1];
            let i = def
                .variants
                .iter()
                .position(|(name, _)| name == tag)
                .ok_or_else(bad)?;
            e.tag = V::from(i);
            for (field, item) in e.variants[i].iter_mut().zip(fields) {
                materialize(v, s, item, field, at)?;
            }
        }
        (Literal::Array(xs) | Literal::Vector(xs), Term::Seq(seq)) => {
            let mut items = Vec::with_capacity(xs.len());
            let mut snapshots = Vec::new();
            let layout = v.solver.views.layout(&seq.element).cloned();
            for x in xs {
                if let Some(ty) = &layout {
                    let mut term = v.data_input(&mut State::default(), ty, at)?;
                    materialize(v, s, x, &mut term, at)?;
                    // Sequence equality uses one identity per distinct
                    // value across inputs, output and write-backs.
                    let cells = v.sample_cells.get_or_insert_default();
                    let next = cells.ids.len();
                    let id = *cells.ids.entry(x.clone()).or_insert(next);
                    items.push(Term::Element(seq.element.clone(), V::from(id)));
                    snapshots.push(term);
                } else {
                    items.push(scalar(x, at)?);
                }
            }
            let output = v.sequence_literal(&items, &seq.element, at)?;
            if !snapshots.is_empty() {
                v.sample_cells
                    .get_or_insert_default()
                    .arrays
                    .insert(output.seq(at)?.data.clone(), snapshots);
            }
            *expected = output;
        }
        _ => {
            let mut concrete = match value {
                Literal::None => v.variant("std::option::Option::None", None, at)?,
                Literal::Some(x) => {
                    v.variant("std::option::Option::Some", Some(&scalar(x, at)?), at)?
                }
                Literal::Ok(x) => {
                    v.variant("std::result::Result::Ok", Some(&scalar(x, at)?), at)?
                }
                Literal::Err(x) => {
                    v.variant("std::result::Result::Err", Some(&scalar(x, at)?), at)?
                }
                _ => return Err(bad()),
            };
            concrete.resolve_constructor(Some(expected), &None, at)?;
            expected.same_sort(&concrete, at)?;
            *expected = concrete;
        }
    }
    Ok(())
}
fn scalar(value: &Literal, at: Position) -> Result<Term, Diagnostic> {
    match value {
        Literal::Bool(b) => Ok(Term::Bool(V::boolean(*b))),
        Literal::Integer(ty, n) => Ok(machine::result(ty, V::from(*n))),
        _ => Err(error(at, "expected a scalar contract element")),
    }
}
fn term(
    v: &mut Verifier<'_, '_>,
    s: &mut State,
    value: &Literal,
    ty: Option<&TypeName>,
    at: Position,
) -> Result<Term, Diagnostic> {
    if matches!(value, Literal::Text(_)) {
        return Err(error(
            at,
            "unsupported plan result or argument in a verified contract",
        ));
    }
    let ty = match ty {
        Some(ty) => v.project.resolve_type(v.owner, ty, at, None)?,
        None => Ty::Null,
    };
    // Build a fully instantiated template without assuming anything
    // about its fresh symbols. Materialize only the selected variant.
    let mut result = v.data_input(&mut State::default(), &ty, at)?;
    materialize(v, s, value, &mut result, at)?;
    Ok(result)
}

fn number(n: i128) -> String {
    let sign = if n < 0 { "-" } else { "" };
    format!("{n} ({sign}{:#x})", n.unsigned_abs())
}

// Show an interval only when the two inequalities actually share
// their middle operand. Keep the original proof goal for symbolic bounds.
pub(super) fn comparison(vc: &Conditions, goal: &V) -> Option<String> {
    use airr_proof_ir::vc::Node::{And, Eq, Le, Lt};
    let value = |x: &V| counterexample::closed_integer(vc, x).map(number);
    fn sides(x: &V) -> Option<(&V, &'static str, &V)> {
        match x.node() {
            Le(a, b) => Some((a, "<=", b)),
            Lt(a, b) => Some((a, "<", b)),
            Eq(a, b) => Some((a, "==", b)),
            _ => None,
        }
    }
    let goal = vc.unfold_alias(goal);
    if let And(left, right) = goal.node() {
        let (lo, l, mid) = sides(vc.unfold_alias(left))?;
        let (other, r, hi) = sides(vc.unfold_alias(right))?;
        if mid == other && l != "==" && r != "==" {
            return Some(format!(
                "{} {l} {} {r} {}",
                value(lo)?,
                value(mid)?,
                value(hi)?
            ));
        }
        return None;
    }
    let (a, op, b) = sides(goal)?;
    Some(format!("{} {op} {}", value(a)?, value(b)?))
}

pub(super) fn check_rows(
    project: &crate::modules::Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<(), Diagnostic> {
    use std::fmt::Write;
    // Rows use independent verifiers. Preserve the first failure and its
    // proof state, then report a bounded number of additional bad rows.
    let mut first: Option<Diagnostic> = None;
    let mut failures = 0;
    for (i, row) in f.contract.samples.iter().enumerate() {
        let Err(mut e) = check(project, owner, f, row) else {
            continue;
        };
        let mut message = format!(
            "{} sample {} on line {}: {}",
            f.name,
            i + 1,
            row.pos.line,
            e.message
        );
        let args = f
            .parameters
            .iter()
            .zip(&row.inputs)
            .filter_map(|(p, arg)| {
                if let Literal::Integer(_, n) = arg {
                    Some(format!("{} = {}", p.name, number(*n)))
                } else {
                    None
                }
            })
            .take(8)
            .collect::<Vec<_>>();
        if !args.is_empty() {
            let _ = write!(message, "\n  inputs: {}", args.join(", "));
        }
        if let Literal::Integer(_, n) = &row.output {
            let _ = write!(message, "\n  sample result: {}", number(*n));
        }
        if let Some(original) = &mut first {
            let _ = write!(original.message, "\n  {message}");
        } else {
            e.message = message;
            first = Some(e);
        }
        failures += 1;
        if failures == 4 {
            break;
        }
    }
    first.map_or(Ok(()), Err)
}

// The first failed row already prevents publication. Check a few more
// independent placeholder tables, never executable bodies or a dependency
// reached recursively. The original error always leaves the outer check.
pub(super) fn other_tables(
    project: &crate::modules::Project<'_>,
    owner: usize,
    f: &Function<'_>,
    mut error: Diagnostic,
) -> Diagnostic {
    if owner != 0
        || !project.cfg.planned(owner, f)
        || error.file.is_some()
        || !f.contract.samples.iter().any(|r| r.pos == error.pos)
    {
        return error;
    }
    let functions = &project.modules[owner].file.functions;
    let mut remaining = 32;
    for peer in functions
        .iter()
        .skip_while(|p| p.pos != f.pos)
        .skip(1)
        .filter(|p| !p.contract.samples.is_empty() && project.cfg.planned(owner, p))
        .take(3)
    {
        if peer.contract.samples.len() > remaining {
            continue;
        }
        remaining -= peer.contract.samples.len();
        if let Err(e) = verify(project, owner, peer)
            && e.file.is_none()
            && peer.contract.samples.iter().any(|r| r.pos == e.pos)
        {
            let summary = e
                .message
                .split("\n  Verification stopped")
                .next()
                .unwrap_or_default();
            error.message.push_str("\n  ");
            error.message.push_str(summary);
        }
    }
    error
}

fn check(
    project: &crate::modules::Project<'_>,
    owner: usize,
    f: &Function<'_>,
    row: &Row,
) -> Result<(), Diagnostic> {
    let mut v = Verifier::new(project, owner);
    v.sample = true;
    v.solver.sample_at = Some(row.pos);
    let signature = types::Signature::new(f, &row.types)?;
    if let Some(ty) = &signature.output {
        v.output = v.choice_type(owner, ty, row.pos)?;
    }
    let mut s = State::default();
    v.bind_types(&mut s, f, &row.types, &HashMap::new(), row.pos)?;
    v.declare_bounds(&mut s, f)?;
    let params = || f.parameters.iter().zip(&signature.inputs);
    for ((p, ty), arg) in params().zip(&row.inputs) {
        let value = term(&mut v, &mut s, arg, Some(ty), row.pos)?;
        s.vars.insert(p.name.into(), value);
    }
    // This is a concrete call. Prove requires before using it as a fact,
    // so an out-of-domain example cannot pass vacuously.
    v.conditions(f, &mut s, Some(row.pos))?;
    // conditions saved the input bindings for old(...). Only the
    // postcondition sees the values written back by this sample.
    for ((_, ty), (name, value)) in params().filter(|(p, _)| p.mutable).zip(&row.updates) {
        let value = term(&mut v, &mut s, value, Some(ty), row.pos)?;
        s.vars.insert(name.clone(), value);
    }
    let result = term(
        &mut v,
        &mut s,
        &row.output,
        signature.output.as_ref(),
        row.pos,
    )?;
    v.postconditions(f, &mut s, result)?;
    v.solver.check(project, owner, f, None)?;
    Ok(())
}
