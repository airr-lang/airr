use super::*;
use crate::value::EnumType;
use std::collections::{BTreeMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};

use super::airr::identifier::valid_identifier;

fn enum_path(layout: &EnumType) -> String {
    // Declarations with the same AirR name in different modules are distinct.
    let mut hash = DefaultHasher::new();
    layout.0.module.hash(&mut hash);
    // REPL submissions may first use different enums from one AirR module.
    // Publish their definitions independently so prior TypeIds stay valid.
    layout.0.name.hash(&mut hash);
    format!("types_{:x}::r#{}", hash.finish(), layout.0.name)
}

fn fields(layout: &EnumType) -> impl Iterator<Item = &Ty> {
    layout.0.variants.iter().flat_map(|v| &v.fields)
}

pub(super) fn enum_type(layout: &EnumType, vector: VectorStorage) -> Option<String> {
    if !valid_identifier(&layout.0.name)
        || layout.0.variants.iter().any(|v| !valid_identifier(&v.name))
    {
        return None;
    }
    let params = fields(layout)
        .map(|t| local_type(t, vector))
        .collect::<Option<Vec<_>>>()?;
    let path = enum_path(layout);
    Some(if params.is_empty() {
        path
    } else {
        format!("{path}<{}>", params.join(", "))
    })
}

pub(super) fn declarations(
    program: &Checked,
    rust: &mut String,
    features: &mut BTreeSet<&'static str>,
    mut published: Option<&mut BTreeSet<String>>,
) {
    fn visit(
        ty: &Ty,
        defs: &mut BTreeMap<String, BTreeMap<String, EnumType>>,
        seen: &mut HashSet<EnumType>,
        features: &mut BTreeSet<&'static str>,
    ) {
        match ty {
            Ty::Future(future) => visit(&future.0.output, defs, seen, features),
            Ty::Regex => {
                features.insert("regex");
            }
            Ty::BigInt | Ty::Nat => {
                features.insert("num-bigint");
            }
            Ty::Enum(e) => {
                if !seen.insert(e.clone()) {
                    return;
                }
                if option_item(ty).is_none() && result_items(ty).is_none() {
                    let path = enum_path(e);
                    let (module, name) = path.split_once("::").unwrap();
                    defs.entry(module.into())
                        .or_default()
                        .entry(name.into())
                        .or_insert_with(|| e.clone());
                }
                for child in fields(e) {
                    visit(child, defs, seen, features);
                }
            }
            Ty::Struct(s) => {
                for f in &s.0.fields {
                    visit(&f.ty, defs, seen, features);
                }
            }
            Ty::Vector(e) => visit(&e.ty(), defs, seen, features),
            Ty::Hash(t) => {
                for t in &t.0 {
                    visit(t, defs, seen, features);
                }
            }
            Ty::Closure(c) => {
                for f in &c.0.captures {
                    visit(&f.ty, defs, seen, features);
                }
            }
            _ => {}
        }
    }
    let mut defs = BTreeMap::new();
    let mut seen = HashSet::new();
    for frame in program.frames() {
        for step in &frame.steps {
            visit(&step.ty, &mut defs, &mut seen, features);
        }
    }
    for (module, enums) in defs {
        if let Some(names) = published.as_deref_mut() {
            if !names.insert(module.clone()) {
                continue;
            }
            rust.push_str("pub ");
        }
        writeln!(rust, "mod {module} {{").unwrap();
        for (name, e) in enums {
            if !valid_identifier(&e.0.name)
                || e.0.variants.iter().any(|v| !valid_identifier(&v.name))
            {
                continue;
            }
            let params: Vec<_> = (0..fields(&e).count()).map(|i| format!("T{i}")).collect();
            let generics = |p: &[String]| {
                if p.is_empty() {
                    String::new()
                } else {
                    format!("<{}>", p.join(", "))
                }
            };
            let args = generics(&params);
            writeln!(
                rust,
                "    #[derive(Clone, PartialEq)]\n    pub enum {name}{args} {{"
            )
            .unwrap();
            let mut off = 0;
            for v in &e.0.variants {
                let end = off + v.fields.len();
                let payload = if end == off {
                    String::new()
                } else {
                    format!("({})", params[off..end].join(", "))
                };
                writeln!(rust, "        r#{}{payload},", v.name).unwrap();
                off = end;
            }
            rust.push_str("    }\n");
            if let Some(first) = e.0.variants.first() {
                let n = first.fields.len();
                let constraints = generics(
                    &params
                        .iter()
                        .enumerate()
                        .map(|(i, p)| {
                            if i < n {
                                format!("{p}: Default")
                            } else {
                                p.clone()
                            }
                        })
                        .collect::<Vec<_>>(),
                );
                let payload = if n == 0 {
                    String::new()
                } else {
                    format!("({})", vec!["Default::default()"; n].join(", "))
                };
                writeln!(rust, "    impl{constraints} Default for {name}{args} {{ fn default() -> Self {{ Self::r#{}{payload} }} }}", first.name).unwrap();
            }
        }
        rust.push_str("}\n");
    }
}

pub(in crate::aot) fn variant(ty: &Ty, tag: usize) -> Option<String> {
    let Ty::Enum(e) = ty else { return None };
    let v = e.0.variants.get(tag)?;
    if option_item(ty).is_some() || result_items(ty).is_some() {
        return Some(v.name.clone());
    }
    valid_identifier(&v.name).then(|| format!("{}::r#{}", enum_path(e), v.name))
}

pub(super) fn enum_op(op: &Operator, args: &[usize], steps: &[Step]) -> Option<String> {
    let (id, rest) = args.split_first()?;
    let ty = &steps[*id].ty;
    let Ty::Enum(e) = ty else { return None };
    if !rest.is_empty() {
        return None;
    }
    match op {
        Operator::Discriminant => {
            let arms =
                e.0.variants
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        Some(format!(
                            "{}{} => {i}_i64",
                            variant(ty, i)?,
                            if v.fields.is_empty() { "" } else { "(..)" }
                        ))
                    })
                    .collect::<Option<Vec<_>>>()?;
            Some(format!("match &_value{id} {{ {} }}", arms.join(", ")))
        }
        Operator::Payload(tag, field) => {
            let mut params = vec!["_"; e.0.variants.get(*tag)?.fields.len()];
            *params.get_mut(*field)? = "item";
            Some(format!(
                "match &_value{id} {{ {}({}) => item.clone(), _ => unreachable!() }}",
                variant(ty, *tag)?,
                params.join(", ")
            ))
        }
        _ => None,
    }
}

/// Render only at observation sites. Scalar arithmetic and enum access keep their native types.
pub(super) fn display(ty: &Ty, value: &str, vector: VectorStorage) -> Option<String> {
    fn joined(
        ty: &Ty,
        names: &[String],
        fields: &[Ty],
        vector: VectorStorage,
        start: &str,
        end: &str,
    ) -> Option<String> {
        let mut template = start.to_string();
        let mut args = Vec::new();
        for (i, (name, field)) in names.iter().zip(fields).enumerate() {
            if i > 0 {
                template.push_str(", ");
            }
            if let Ty::Struct(s) = ty
                && !s.is_tuple()
                && !s.is_array()
            {
                write!(template, "{} = ", s.0.fields[i].name).ok()?;
            }
            template.push_str("{}");
            args.push(display(field, name, vector)?);
        }
        template.push_str(end);
        Some(format!("format!({template:?}, {})", args.join(", ")))
    }
    Some(match ty {
        ty if ty.tensor_parts().is_some() || ty.is_symbolic_shape() || ty.is_dimension() => value.into(),
        ty if ty.float16().is_some() => format!("format_args!(\"{{:?}}\", {value})"),
        Ty::I64 | Ty::Usize | Ty::RustNumber(_) | Ty::U8 | Ty::Bool | Ty::BigInt | Ty::Nat | Ty::Regex | Ty::Type => value.into(),
        Ty::Struct(s) if s.is_native_join_handle() => format!("format_args!(\"{{:?}}\", ({value}).get().thread())"),
        Ty::RustObject(_) => format!("format_args!(\"{{:?}}\", {value})"),
        Ty::Struct(s) if s.opaque_path().is_some() => format!("\"<{}>\"", s.0.name),
        Ty::Struct(s) if s.is_native_handle() => format!("format_args!(\"{{:?}}\", {value})"),
        Ty::F64 => format!("airr_std::FloatText(*({value}))"),
        Ty::Char | Ty::String => format!("format_args!(\"{{:?}}\", {value})"),
        Ty::Struct(s) if s.is_borrow() => {
            let item = display(&s.0.fields[0].ty, value, vector)?;
            format!("format_args!(\"ref {{}}\", {item})")
        }
        Ty::Null => "\"NULL\"".into(),
        Ty::Vector(el) => {
            let items = if scalar_vector(ty)
                && matches!(vector, VectorStorage::Owned | VectorStorage::Snapshot)
            {
                format!("({value}).iter()")
            } else if scalar_vector(ty) && vector == VectorStorage::FixedView {
                format!("({value}).iter_from(0)")
            } else {
                format!("({value}).as_slice().iter()")
            };
            let item = if scalar_vector(ty) && vector == VectorStorage::FixedView {
                "&item"
            } else {
                "item"
            };
            let show = display(&el.ty(), item, vector)?;
            format!(
                "format!(\"[{{}}]\", {items}.map(|item| format!(\"{{}}\", {show})).collect::<Vec<_>>().join(\", \"))"
            )
        }
        // An empty enum such as Infallible has no value to format. Match
        // the enum itself, since a reference is always considered inhabited.
        Ty::Enum(e) if e.0.variants.is_empty() => {
            format!("{{ let text: String = match *({value}) {{}}; text }}")
        }
        Ty::Enum(e) => {
            let arms =
                e.0.variants
                    .iter()
                    .enumerate()
                    .map(|(i, v)| {
                        let path = variant(ty, i)?;
                        let names: Vec<_> = (0..v.fields.len()).map(|i| format!("p{i}")).collect();
                        if names.is_empty() {
                            return Some(format!("{path} => {:?}.to_owned()", v.name));
                        }
                        let formatted =
                            joined(ty, &names, &v.fields, vector, &format!("{}(", v.name), ")")?;
                        Some(format!("{path}({}) => {formatted}", names.join(", ")))
                    })
                    .collect::<Option<Vec<_>>>()?;
            format!("match {value} {{ {} }}", arms.join(", "))
        }
        Ty::Struct(s) if s.is_array() => {
            let names = (0..s.0.fields.len())
                .map(|i| format!("&({value})[{i}]"))
                .collect::<Vec<_>>();
            joined(
                ty,
                &names,
                &vec![s.0.arguments[0].clone(); names.len()],
                vector,
                "[",
                "]",
            )?
        }
        Ty::Struct(s) if s.is_tuple() || s.0.module != "<builtin>" => {
            let fields: Vec<_> = s.0.fields.iter().map(|f| f.ty.clone()).collect();
            let names: Vec<_> = (0..fields.len())
                .map(|i| format!("&({value}).{i}"))
                .collect();
            let start = if s.is_tuple() {
                "(".into()
            } else {
                format!("{}(", s.0.name)
            };
            joined(
                ty,
                &names,
                &fields,
                vector,
                &start,
                if s.is_tuple() && fields.len() == 1 {
                    ",)"
                } else {
                    ")"
                },
            )?
        }
        _ => return None,
    })
}
