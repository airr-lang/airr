//! Translate only a direct projection from the successor constructor.
//! Neither the function name nor a particular element type selects this rule.
use crate::parser::Enum;
#[cfg(feature = "compiler")]
use super::{Diagnostic, Project, error};
#[cfg(feature = "compiler")]
use crate::{
    modules::Item,
    parser::{ConstLiteral, DefaultArgument, Expr, Function, Statement, TypeName},
};
use airr_proof_ir::ListConstructor::{self, Cons, Nil};

pub(super) fn constructors<'a>(decl: &Enum<'a>, cons: usize) -> [ListConstructor<'a>; 2] {
    [0, 1].map(|i| {
        let label = decl.variants[i].0;
        if i == cons { Cons(label) } else { Nil(label) }
    })
}

#[cfg(feature = "compiler")]
fn single(body: &[Statement<'_>]) -> bool {
    matches!(body,[s] if s.binding.is_none() && s.pattern.is_none() && s.destination.is_empty() && s.annotation.is_none() && !s.reference)
}

#[cfg(feature = "compiler")]
pub(super) fn head(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<String, Diagnostic> {
    let invalid = || {
        error(
            project,
            owner,
            f.pos,
            f.name,
            "expected a pure head projection at length n + 1",
        )
    };
    let ([param], [n, xs]) = (f.generics.as_slice(), f.parameters.as_slice()) else {
        return Err(invalid());
    };
    if f.is_async
        || f.const_only
        || f.allow_panic
        || f.tile
        || f.return_origins.is_reference()
        || f.raises.is_some()
        || f.infer_raises
        || !f.const_parameters.is_empty()
        || !f.bounds.is_empty()
        || f.parameters.iter().any(|p| p.mutable || p.reference)
        || xs.default.is_some()
        || !n.ty.as_ref().is_some_and(TypeName::is_nat)
        || !single(&f.body)
    {
        return Err(invalid());
    }
    let Some((
        name,
        item,
        TypeName::Applied {
            constructor,
            arguments,
        },
    )) = xs.ty.as_ref().and_then(TypeName::indexed_parts)
    else {
        return Err(invalid());
    };
    if item != &TypeName::Named(param.to_string())
        || f.returns.as_ref() != Some(item)
        || constructor != "#sum"
        || !matches!(arguments.as_slice(),[TypeName::Named(k),TypeName::Const(ConstLiteral::Integer(1))] if k==n.name)
    {
        return Err(invalid());
    }
    let Some(Item::Enum(m, i)) = project.type_item(owner, name, f.pos, None)? else {
        return Err(invalid());
    };
    let decl = &project.modules[m].file.enums[i];
    let cons = decl.successor.ok_or_else(invalid)?;
    let [(source, _), (Expr::Match(arms), _)] = f.body[0].expression.as_slice() else {
        return Err(invalid());
    };
    let [arm] = arms.as_slice() else {
        return Err(invalid());
    };
    let [_, head, _] = arm.bindings.as_slice() else {
        return Err(invalid());
    };
    let refers = |e: &Expr<'_>, s: &str| {
        matches!(e,Expr::Name(n) if n==s) || matches!(e,Expr::Move(n) if *n==s)
    };
    if !refers(source, xs.name)
        || *head == "_"
        || !single(&arm.body)
        || project.resolve_item(owner, &arm.variant, arm.pos, None)?
            != Some(Item::Variant(m, i, cons))
        || !matches!(arm.body[0].expression.as_slice(),[(value,_)] if refers(value,head))
    {
        return Err(invalid());
    }
    let emit = match n.default.as_deref() {
        None => airr_proof_ir::emit_vector_head,
        Some(DefaultArgument::VectorLength {
            vector: 1,
            offset: 1,
        }) => airr_proof_ir::emit_vector_head_implicit,
        _ => return Err(invalid()),
    };
    emit(
        &project.proof_name(m, decl.name),
        constructors(decl, cons),
        &project.proof_name(owner, f.name),
    )
    .map_err(|why| error(project, owner, f.pos, f.name, why))
}
