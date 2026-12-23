//! Specialize sample types without evaluating expressions from the attribute.
use super::{Diagnostic, Function, Position, Samples, SourceFile, TypeName, error, value};
use crate::parser::{ConstLiteral, Grammar};

pub(crate) fn parameters<'a>(f: &Function<'a>) -> Vec<&'a str> {
    let mut names = f.generics.clone();
    for p in &f.const_parameters {
        names.insert(p.index, p.name);
    }
    names
}

pub(super) fn substitute(ty: &TypeName, names: &[&str], args: &[TypeName]) -> TypeName {
    let field = |ty| substitute(ty, names, args);
    match ty {
        TypeName::Named(n) if let Some(i) = names.iter().position(|name| name == n) => {
            args[i].clone()
        }
        TypeName::Tuple(xs) => TypeName::Tuple(xs.iter().map(field).collect()),
        TypeName::Applied {
            constructor,
            arguments,
        } => TypeName::Applied {
            constructor: constructor.clone(),
            arguments: arguments.iter().map(field).collect(),
        },
        _ => ty.clone(),
    }
}

#[cfg(feature = "compiler")]
pub(crate) fn suffix(args: &[TypeName]) -> String {
    if args.is_empty() {
        return String::new();
    }
    let args = args.iter().map(ToString::to_string).collect::<Vec<_>>();
    format!("::<{}>", args.join(", "))
}

pub(crate) struct Signature {
    pub inputs: Vec<TypeName>,
    pub output: Option<TypeName>,
}

impl Signature {
    pub(crate) fn new(f: &Function<'_>, args: &[TypeName]) -> Result<Self, Diagnostic> {
        let names = parameters(f);
        if names.len() != args.len() {
            return Err(error(
                f.pos,
                format!(
                    "{} expects {} explicit plan type arguments, e.g. ::<u64>(2) => 2",
                    f.name,
                    names.len()
                ),
            ));
        }
        let apply = |ty| substitute(ty, &names, args);
        let inputs = f
            .parameters
            .iter()
            .map(|p| {
                p.ty.as_ref()
                    .map(apply)
                    .ok_or_else(|| error(f.pos, "plan requires explicit parameter types"))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            inputs,
            output: f.returns.as_ref().map(apply),
        })
    }

    pub(super) fn check(&self, scope: &SourceFile<'_>, at: Position) -> Result<(), Diagnostic> {
        for ty in &self.inputs {
            if !value::supported(scope, ty) {
                return Err(error(at, format!("unsupported plan input type {ty}")));
            }
        }
        Ok(())
    }
}

impl Samples<'_, '_> {
    pub(super) fn arguments(&mut self, f: &Function<'_>) -> Result<Vec<TypeName>, Diagnostic> {
        if !f.is_generic() {
            return Ok(vec![]);
        }
        let mut grammar = Grammar::new(self.source, self.tokens, self.cfg, false);
        let args = grammar.call_type_arguments().map_err(|e| e.diagnostic)?;
        self.tokens = grammar.rest;
        for (i, ty) in args.iter().enumerate() {
            if let Some(p) = f.const_parameters.iter().find(|p| p.index == i) {
                let valid = match (p.ty, ty) {
                    ("usize", TypeName::Const(ConstLiteral::Integer(n))) => {
                        usize::try_from(*n).is_ok()
                    }
                    ("i64", TypeName::Const(ConstLiteral::Integer(n))) => i64::try_from(*n).is_ok(),
                    ("bool", TypeName::Const(ConstLiteral::Bool(_))) => true,
                    _ => false,
                };
                if !valid {
                    return Err(error(
                        self.at,
                        format!("expected a {} constant for {}", p.ty, p.name),
                    ));
                }
            } else if !value::supported(self.scope, ty) {
                return Err(error(
                    self.at,
                    format!("unsupported plan type argument {ty}"),
                ));
            }
        }
        Ok(args)
    }
}
