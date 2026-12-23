//! Parse only data constructors. Lookup bodies and test assertions are
//! rendered from these values, never from an unchecked source expression.
#[cfg(feature = "compiler")]
use super::spelling;
use super::{Diagnostic, Kind, Samples, SourceFile, Ty, TypeName, error, scalar, types};
use crate::parser::{ConstLiteral, Enum, Position, Struct, unescape_text};

// Check even the element types of empty collections and absent variants.
pub(super) fn supported(scope: &SourceFile<'_>, ty: &TypeName) -> bool {
    let supported = |ty| supported(scope, ty);
    match ty {
        TypeName::Named(n) => {
            matches!(n.as_str(), "String" | "Null") || scalar(n).is_some() || declared(scope, n, 0)
        }
        TypeName::Tuple(fields) => fields.iter().all(supported),
        TypeName::Applied {
            constructor,
            arguments,
        } => match (constructor.as_str(), arguments.as_slice()) {
            ("Array", [item, TypeName::Const(ConstLiteral::Integer(n))]) => {
                *n >= 0 && supported(item)
            }
            ("Vec" | "Option", [item]) => supported(item),
            ("Result", [ok, err]) => supported(ok) && supported(err),
            _ => declared(scope, constructor, arguments.len()) && arguments.iter().all(supported),
        },
        _ => false,
    }
}

fn declared(scope: &SourceFile<'_>, name: &str, arity: usize) -> bool {
    record(scope, name, arity).is_some() || enumeration(scope, name, arity).is_some()
}

fn record<'s>(scope: &'s SourceFile<'s>, name: &str, arity: usize) -> Option<&'s Struct<'s>> {
    scope.structs.iter().find(|s| {
        s.name == name
            && s.parameters.len() == arity
            && s.refinement.is_none()
            && s.proof_field.is_none()
    })
}

fn enumeration<'s>(scope: &'s SourceFile<'s>, name: &str, arity: usize) -> Option<&'s Enum<'s>> {
    scope
        .enums
        .iter()
        .find(|e| e.name == name && e.parameters.len() == arity && e.successor.is_none())
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Literal {
    Bool(bool),
    Integer(&'static Ty, i128),
    Float(super::float::Float),
    Unit,
    Text(String),
    Tuple(Vec<Self>),
    Array(Vec<Self>),
    Vector(Vec<Self>),
    Record {
        name: String,
        args: Vec<TypeName>,
        fields: Vec<(String, Self)>,
    },
    Positional {
        name: String,
        args: Vec<TypeName>,
        fields: Vec<Self>,
    },
    Variant {
        name: String,
        args: Vec<TypeName>,
        tag: String,
        fields: Vec<Self>,
        single: bool,
    },
    Some(Box<Self>),
    None,
    Ok(Box<Self>),
    Err(Box<Self>),
}

impl Samples<'_, '_> {
    pub(super) fn value(&mut self, ty: Option<&TypeName>) -> Result<Literal, Diagnostic> {
        let at = self.tokens.first().map_or(self.at, |t| t.pos);
        match ty {
            None => self.unit(),
            Some(TypeName::Named(n)) if n == "Null" => self.unit(),
            Some(TypeName::Named(n)) if n == "String" => {
                if let [prefix, t, ..] = self.tokens
                    && prefix.text == "s"
                    && t.start == prefix.start + 1
                {
                    self.tokens = &self.tokens[1..];
                }
                if let Some((t, rest)) = self.tokens.split_first()
                    && t.kind == Kind::Text
                    && let Some(raw) = t.text.strip_prefix('"').and_then(|s| s.strip_suffix('"'))
                {
                    self.tokens = rest;
                    return Ok(Literal::Text(
                        unescape_text(raw, self.diagnostic).map_err(|why| error(at, why))?,
                    ));
                }
                Err(error(at, "expected a String sample literal"))
            }
            Some(TypeName::Named(n)) if let Some(t) = scalar(n) => self.literal(t),
            Some(TypeName::Named(n)) => self.user_value(n, &[], at),
            Some(TypeName::Tuple(types)) => {
                self.need("(")?;
                let mut fields = Vec::new();
                for (i, ty) in types.iter().enumerate() {
                    if i != 0 {
                        self.need(",")?;
                    }
                    fields.push(self.value(Some(ty))?);
                }
                if fields.len() == 1 {
                    self.need(",")?;
                } else {
                    self.eat(",");
                }
                self.need(")")?;
                Ok(Literal::Tuple(fields))
            }
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) => match (constructor.as_str(), arguments.as_slice()) {
                ("Array", [item, TypeName::Const(ConstLiteral::Integer(n))]) => {
                    self.need("[")?;
                    let values = self.items(item, "]")?;
                    if values.len() as i128 != *n {
                        return Err(error(
                            at,
                            format!(
                                "expected {n} array elements in plan sample, got {}",
                                values.len()
                            ),
                        ));
                    }
                    Ok(Literal::Array(values))
                }
                ("Vec", [item]) => {
                    let end = if self.eat("c") {
                        self.need("(")?;
                        ")"
                    } else if self.eat("vec") {
                        self.need("!")?;
                        self.need("[")?;
                        "]"
                    } else if self.diagnostic && self.eat("[") {
                        // Diagnostics print vectors as lists, like arrays.
                        "]"
                    } else {
                        return Err(error(at, "expected c(...) or vec![...] in plan sample"));
                    };
                    Ok(Literal::Vector(self.items(item, end)?))
                }
                ("Option", [item]) if self.eat("Some") => Ok(Literal::Some(self.payload(item)?)),
                ("Option", [_]) if self.eat("None") => Ok(Literal::None),
                ("Option", [_]) => Err(error(at, "expected Some(...) or None in plan sample")),
                ("Result", [ok, _]) if self.eat("Ok") => Ok(Literal::Ok(self.payload(ok)?)),
                ("Result", [_, err]) if self.eat("Err") => Ok(Literal::Err(self.payload(err)?)),
                ("Result", [_, _]) => Err(error(at, "expected Ok(...) or Err(...) in plan sample")),
                _ => self.user_value(constructor, arguments, at),
            },
            Some(ty) => Err(error(at, format!("unsupported plan sample type {ty}"))),
        }
    }

    fn user_value(
        &mut self,
        name: &str,
        args: &[TypeName],
        at: Position,
    ) -> Result<Literal, Diagnostic> {
        if let Some(record) = record(self.scope, name, args.len()) {
            self.need(name)?;
            let ty = |i: usize| types::substitute(&record.fields[i].1, &record.parameters, args);
            if record.positional && !self.diagnostic {
                let fields = self.positional((0..record.fields.len()).map(ty))?;
                return Ok(Literal::Positional {
                    name: name.into(),
                    args: args.to_vec(),
                    fields,
                });
            }
            // Both Point { x: 1 } and Point(x = 1) normalize to declaration
            // order. The latter is also the runtime diagnostic spelling.
            let (sep, end) = if self.eat("{") {
                (":", "}")
            } else {
                self.need("(")?;
                ("=", ")")
            };
            let mut values = vec![None; record.fields.len()];
            while !self.eat(end) {
                let key = self
                    .tokens
                    .first()
                    .ok_or_else(|| error(at, "missing plan sample field"))?;
                let Some(i) = record.fields.iter().position(|(n, _, _)| n == key.text) else {
                    return Err(error(
                        key.pos,
                        format!("unknown {name} field '{}'", key.text),
                    ));
                };
                if values[i].is_some() {
                    return Err(error(
                        key.pos,
                        format!("duplicate {name} field '{}'", key.text),
                    ));
                }
                self.tokens = &self.tokens[1..];
                self.need(sep)?;
                values[i] = Some(self.value(Some(&ty(i)))?);
                if !self.eat(",") {
                    self.need(end)?;
                    break;
                }
            }
            let fields = record
                .fields
                .iter()
                .zip(values)
                .map(|((n, _, _), v)| {
                    let value =
                        v.ok_or_else(|| error(at, format!("missing {name} field '{n}'")))?;
                    Ok((n.clone(), value))
                })
                .collect::<Result<Vec<_>, Diagnostic>>()?;
            return Ok(if record.positional {
                Literal::Positional {
                    name: name.into(),
                    args: args.to_vec(),
                    fields: fields.into_iter().map(|(_, v)| v).collect(),
                }
            } else {
                Literal::Record {
                    name: name.into(),
                    args: args.to_vec(),
                    fields,
                }
            });
        }
        let en = enumeration(self.scope, name, args.len())
            .ok_or_else(|| error(at, format!("unsupported plan sample type {name}")))?;
        if !self.diagnostic {
            self.need(name)?;
            self.need("::")?;
        }
        let Some((tag, fields)) = en
            .variants
            .iter()
            .find(|(tag, _)| self.tokens.first().is_some_and(|t| t.text == *tag))
        else {
            return Err(error(at, format!("expected a variant of {name}")));
        };
        self.tokens = &self.tokens[1..];
        let fields = if fields.is_empty() {
            vec![]
        } else {
            self.positional(
                fields
                    .iter()
                    .map(|ty| types::substitute(ty, &en.parameters, args)),
            )?
        };
        Ok(Literal::Variant {
            name: name.into(),
            args: args.to_vec(),
            tag: (*tag).into(),
            fields,
            single: en.variants.len() == 1,
        })
    }

    fn positional(
        &mut self,
        types: impl Iterator<Item = TypeName>,
    ) -> Result<Vec<Literal>, Diagnostic> {
        self.need("(")?;
        let mut fields = vec![];
        for ty in types {
            if !fields.is_empty() {
                self.need(",")?;
            }
            fields.push(self.value(Some(&ty))?);
        }
        self.eat(",");
        self.need(")")?;
        Ok(fields)
    }

    fn unit(&mut self) -> Result<Literal, Diagnostic> {
        if self.eat("(") {
            self.need(")")?;
        } else if !self.eat("NULL") {
            return Err(error(self.at, "expected NULL or () for a unit plan sample"));
        }
        Ok(Literal::Unit)
    }

    fn items(&mut self, item: &TypeName, end: &str) -> Result<Vec<Literal>, Diagnostic> {
        let mut values = Vec::new();
        while !self.eat(end) {
            values.push(self.value(Some(item))?);
            if !self.eat(",") {
                self.need(end)?;
                break;
            }
        }
        Ok(values)
    }

    fn payload(&mut self, ty: &TypeName) -> Result<Box<Literal>, Diagnostic> {
        self.need("(")?;
        let value = self.value(Some(ty))?;
        self.eat(",");
        self.need(")")?;
        Ok(Box::new(value))
    }
}

#[cfg(feature = "compiler")]
impl Literal {
    pub(crate) fn json(&self) -> serde_json::Value {
        use serde_json::json;
        match self {
            Self::Bool(b) => json!(b),
            Self::Integer(_, n) => json!(n),
            Self::Float(x) => x.json(),
            Self::Unit => json!(null),
            Self::Text(s) => json!(s),
            Self::Tuple(xs)
            | Self::Array(xs)
            | Self::Vector(xs)
            | Self::Positional { fields: xs, .. } => xs.iter().map(Self::json).collect(),
            Self::Record { fields, .. } => {
                fields.iter().map(|(k, v)| (k.clone(), v.json())).collect()
            }
            Self::Variant { tag, fields, .. } => match fields.as_slice() {
                [] => json!(tag),
                [x] => json!({(tag): x.json()}),
                xs => json!({(tag): xs.iter().map(Self::json).collect::<Vec<_>>()}),
            },
            Self::Some(x) => json!({"Some": x.json()}),
            Self::None => json!("None"),
            Self::Ok(x) => json!({"Ok": x.json()}),
            Self::Err(x) => json!({"Err": x.json()}),
        }
    }

    pub(crate) fn code(&self) -> String {
        let list = |xs: &[Self]| xs.iter().map(Self::code).collect::<Vec<_>>().join(", ");
        match self {
            Self::Bool(b) => b.to_string(),
            Self::Float(x) => x.code(),
            Self::Integer(t, n) if **t == Ty::I64 => n.to_string(),
            Self::Integer(t, n) => format!("{n}{}", spelling(t)),
            Self::Unit => "NULL".into(),
            Self::Text(s) => {
                let escaped = s
                    .replace('\\', "\\\\")
                    .replace('"', "\\\"")
                    .replace('\n', "\\n")
                    .replace('\r', "\\r")
                    .replace('\t', "\\t");
                format!("s\"{escaped}\"")
            }
            Self::Tuple(xs) => format!("({},)", list(xs)),
            Self::Array(xs) => format!("[{}]", list(xs)),
            Self::Vector(xs) => format!("std::vec![{}]", list(xs)),
            Self::Record { name, args, fields } => {
                let values = fields
                    .iter()
                    .map(|(k, v)| format!("{k} = {}", v.code()))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{name}{}({values})", types::suffix(args))
            }
            Self::Positional { name, args, fields } => {
                format!("{name}{}({})", types::suffix(args), list(fields))
            }
            Self::Variant {
                name,
                args,
                tag,
                fields,
                ..
            } => {
                let constructor = format!("{name}::{tag}{}", types::suffix(args));
                if fields.is_empty() {
                    constructor
                } else {
                    format!("{constructor}({})", list(fields))
                }
            }
            Self::Some(x) => format!("std::option::Option::Some({})", x.code()),
            Self::None => "std::option::Option::None".into(),
            Self::Ok(x) => format!("std::result::Result::Ok({})", x.code()),
            Self::Err(x) => format!("std::result::Result::Err({})", x.code()),
        }
    }
}
