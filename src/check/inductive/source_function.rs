//! Translate the closed expression fragment of an ordinary generic function.
//! A call may target only an Fn parameter, never another source item.
use crate::parser::{Access, Expr, Function, TypeName};
use airr_proof_ir::{
    FunctionOp as Op,
    FunctionParameter::{Callback, Value},
    FunctionType as Ty, SourceFunction,
};
use std::collections::BTreeMap;

pub(crate) fn source_function(f: &Function<'_>) -> Option<SourceFunction> {
    let [body] = f.body.as_slice() else {
        return None;
    };
    if f.generics.is_empty()
        || !f.const_parameters.is_empty()
        || f.parameters.is_empty()
        || f.is_async
        || f.const_only
        || f.allow_panic
        || f.tile
        || f.contract.active()
        || f.return_origins.is_reference()
        || f.raises.is_some()
        || f.infer_raises
        || !super::natural::plain(body)
    {
        return None;
    }
    let mut callbacks = BTreeMap::new();
    for (name, bound) in &f.bounds {
        if bound.name != "Fn"
            || !bound.call_signature
            || !bound.equalities.is_empty()
            || !f.generics.contains(name)
            || callbacks.insert(*name, bound).is_some()
        {
            return None;
        }
    }
    let mut generics = vec![];
    for (i, &name) in f.generics.iter().enumerate() {
        if f.generics[..i].contains(&name) {
            return None;
        }
        if !callbacks.contains_key(name) {
            generics.push(name.to_owned());
        }
    }
    let index = |ty: &TypeName| {
        let TypeName::Named(name) = ty else {
            return None;
        };
        generics.iter().position(|t| t == name)
    };
    let data = |ty: &TypeName| {
        if let TypeName::Tuple(items) = ty {
            let [a, b] = items.as_slice() else {
                return None;
            };
            Some(Ty::Pair(index(a)?, index(b)?))
        } else {
            index(ty).map(Ty::Param)
        }
    };
    let result = data(f.returns.as_ref()?)?;
    let mut names = BTreeMap::new();
    let mut parameters = vec![];
    for (i, p) in f.parameters.iter().enumerate() {
        if p.mutable
            || p.reference
            || p.default.is_some()
            || p.name == "_"
            || names.insert(p.name, i).is_some()
        {
            return None;
        }
        let ty = p.ty.as_ref()?;
        parameters.push(
            if let TypeName::Named(n) = ty
                && let Some(bound) = callbacks.get(n.as_str())
            {
                let [TypeName::Tuple(input), output] = bound.arguments.as_slice() else {
                    return None;
                };
                if input.is_empty() {
                    return None;
                }
                Callback(
                    input.iter().map(data).collect::<Option<_>>()?,
                    data(output)?,
                )
            } else {
                Value(data(ty)?)
            },
        );
    }
    let mut ops = Vec::new();
    let mut calls = vec![];
    for (expr, _) in &body.expression {
        ops.push(match expr {
            Expr::Name(n) => Op::Arg(*names.get(n.as_str())?),
            Expr::Field("0") => Op::Fst,
            Expr::Field("1") => Op::Snd,
            Expr::Tuple(2) => Op::Pair,
            Expr::Callee {
                name,
                dotted: false,
            } => {
                calls.push(name);
                continue;
            }
            Expr::ArgumentValue(_) => continue,
            // A tail call can carry a result type hint from the parser.
            // The IR builder checks the callback's output against the body.
            Expr::Call {
                name,
                dotted: false,
                arguments,
                types,
                ..
            } if types.is_empty() && calls.pop()? == name => {
                let &i = names.get(name.as_ref())?;
                let Callback(inputs, _) = &parameters[i] else {
                    return None;
                };
                if inputs.len() != arguments.len()
                    || arguments
                        .iter()
                        .any(|arg| arg.label.is_some() || arg.access != Access::Read)
                {
                    return None;
                }
                Op::Apply(i)
            }
            _ => return None,
        });
    }
    calls.is_empty().then_some(SourceFunction {
        generics,
        parameters,
        result,
        body: ops,
    })
}
