//! Sample keys compare every field, including for types without PartialEq.
use super::{Function, Literal, Row, TypeName, scalar, types};

fn structural(ty: &TypeName) -> bool {
    match ty {
        TypeName::Named(n) => {
            matches!(n.as_str(), "f32" | "f64")
                || scalar(n).is_none() && !matches!(n.as_str(), "String" | "Null")
        }
        TypeName::Tuple(xs) => xs.iter().any(structural),
        TypeName::Applied {
            constructor,
            arguments,
        } => {
            !matches!(constructor.as_str(), "Vec" | "Array" | "Option" | "Result")
                || arguments.iter().any(structural)
        }
        _ => false,
    }
}

fn all(terms: impl Iterator<Item = String>) -> String {
    let terms = terms.collect::<Vec<_>>();
    if terms.is_empty() {
        "true".into()
    } else {
        terms.join(" && ")
    }
}

impl Row {
    pub(crate) fn condition(&self, f: &Function<'_>) -> String {
        let names = types::parameters(f);
        all(f.parameters.iter().zip(&self.inputs).map(|(p, value)| {
            let ty = types::substitute(p.ty.as_ref().unwrap(), &names, &self.types);
            match value {
                _ if structural(&ty) => value.compare(p.name, 0),
                // Vector == is elementwise. Lookup needs whole-value equality.
                Literal::Vector(xs) if xs.is_empty() => format!("std::vec::is_empty({})", p.name),
                Literal::Vector(xs) => format!(
                    "std::vec::len({0}) == {1} && std::cmp::PartialEq::eq({0}, {2})",
                    p.name,
                    xs.len(),
                    value.code()
                ),
                _ => format!("{} == {}", p.name, value.code()),
            }
        }))
    }
}

impl Literal {
    pub(super) fn assert_value(&self, expr: &str, ty: Option<&TypeName>) -> String {
        // Keep the native assertion's actual and expected numbers in the
        // failure message whenever plain equality has the desired meaning.
        let pattern = match self {
            Self::Float(x) => x.needs_pattern(),
            _ => ty.is_some_and(structural),
        };
        if pattern {
            // Evaluate a call with side effects exactly once.
            let test = self.compare("plan_result", 0);
            format!("if true {{ plan_result := {expr}; assert_eq({test}, true) }}")
        } else {
            format!("assert_eq({expr}, {})", self.code())
        }
    }

    fn compare(&self, place: &str, depth: usize) -> String {
        let variant = |tag: &str, fields: &[Self], single: bool| {
            let vars = (0..fields.len())
                .map(|i| format!("plan_field_{depth}_{i}"))
                .collect::<Vec<_>>();
            let payload = if vars.is_empty() {
                String::new()
            } else {
                format!("({})", vars.join(", "))
            };
            let test = all(fields
                .iter()
                .zip(&vars)
                .map(|(v, var)| v.compare(var, depth + 1)));
            let rest = if single { "" } else { ", _ => false" };
            format!("(match {place} {{ {tag}{payload} => {test}{rest} }})")
        };
        match self {
            Self::Float(x) => x.compare(place),
            Self::Record { fields, .. } => all(fields
                .iter()
                .map(|(name, v)| v.compare(&format!("{place}.{name}"), depth))),
            Self::Positional { fields, .. } | Self::Tuple(fields) => all(fields
                .iter()
                .enumerate()
                .map(|(i, v)| v.compare(&format!("{place}.{i}"), depth))),
            Self::Array(xs) | Self::Vector(xs) => {
                let len = matches!(self, Self::Vector(_))
                    .then(|| format!("std::vec::len({place}) == {}", xs.len()));
                all(len.into_iter().chain(
                    xs.iter()
                        .enumerate()
                        .map(|(i, v)| v.compare(&format!("{place}[{i}]"), depth)),
                ))
            }
            Self::Variant {
                name,
                tag,
                fields,
                single,
                ..
            } => variant(&format!("{name}::{tag}"), fields, *single),
            Self::Some(x) => variant("std::option::Option::Some", std::slice::from_ref(x), false),
            Self::None => variant("std::option::Option::None", &[], false),
            Self::Ok(x) => variant("std::result::Result::Ok", std::slice::from_ref(x), false),
            Self::Err(x) => variant("std::result::Result::Err", std::slice::from_ref(x), false),
            _ => format!("{place} == {}", self.code()),
        }
    }
}
