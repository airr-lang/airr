//! Represent checked table versions directly. A write moves the last-use owner,
//! or detaches a snapshot before changing a table that is still observable.
use super::*;
use crate::modules::BorrowProjection;
use crate::value::{Element, HashType};

fn borrow_expression(projection: &BorrowProjection) -> String {
    let field = |path: &[(crate::value::RecordType, usize)]| {
        let mut code = String::from("self");
        for (s, i) in path {
            write!(code, ".{}", aggregates::field(s, *i)).unwrap();
        }
        code
    };
    match projection {
        BorrowProjection::Field(path) => format!("&{}", field(path)),
        BorrowProjection::Select(test, yes, no) => format!(
            "if {} {{ {} }} else {{ {} }}",
            field(test),
            borrow_expression(yes),
            borrow_expression(no)
        ),
    }
}

// Inline direct field reads after type checking. Retain the checked body
// for calculated values, control flow and calls with observable effects.
fn projection(steps: &[Step], mut id: usize) -> Option<String> {
    let mut fields = Vec::new();
    while let Instruction::Apply(Operator::Field(name), args) = &steps[id].instruction {
        let [base] = args[..] else { return None };
        let Ty::Struct(s) = &steps[base].ty else {
            return None;
        };
        if !s.named_layout() && !s.is_tuple() {
            return None;
        }
        let i = s.0.fields.iter().position(|f| &f.name == name)?;
        fields.push(aggregates::field(s, i));
        id = base;
    }
    let Instruction::BlockArgument(slot) = steps[id].instruction else {
        return None;
    };
    if fields.is_empty() {
        return None;
    }
    fields.push(["self", "other"].get(slot)?.to_string());
    fields.reverse();
    Some(fields.join("."))
}

fn field_comparison(checked: &Checked) -> Option<String> {
    let steps = &checked.steps;
    let (result, prefix) = steps.split_last()?;
    if checked.outputs != [prefix.len()]
        || !prefix.iter().all(|step| {
            matches!(
                step.instruction,
                Instruction::BlockArgument(_) | Instruction::Apply(Operator::Field(_), _)
            )
        })
    {
        return None;
    }
    let Instruction::Apply(Operator::Eq, args) = &result.instruction else {
        return None;
    };
    let [a, b] = args[..] else { return None };
    Some(format!(
        "{} == {}",
        projection(steps, a)?,
        projection(steps, b)?
    ))
}

fn field_hash(project: &Project<'_>, ty: &Ty, checked: &Checked) -> Option<String> {
    use crate::{modules::Item, parser::Expr};
    let pos = crate::diagnostic::Position::START;
    let Item::Trait(id) = project.std_item(&["hash", "Hash"], pos).ok()? else { return None };
    let candidates = project.candidates(id, ty, Some(&[]), pos).ok()?;
    let [index] = candidates.as_slice() else { return None };
    let implementation = project.instance(*index);
    let [method] = implementation.methods.as_slice() else { return None };
    let (_, f) = project.function(*method);
    let [line] = f.body.as_slice() else { return None };
    let [receiver @ .., (Expr::ArgumentValue(_), _), (Expr::Name(state), _),
        (Expr::ArgumentValue(1), _), (Expr::Method { name: "hash", .. }, _)] = line.expression.as_slice()
        else { return None };
    if state != f.parameters[1].name || !matches!(receiver,
        [(Expr::DottedName { .. } | Expr::Name(_), _), fields @ ..]
        if fields.iter().all(|(node, _)| matches!(node, Expr::Field(_)))) { return None }
    let mut inputs = checked.steps.iter().filter_map(|s| match &s.instruction {
        Instruction::Apply(Operator::Hash(HashOp::Bytes), args) => args.first(),
        _ => None,
    });
    let field = projection(&checked.steps, *inputs.next()?)?;
    inputs.next().is_none().then_some(field)
}

// Rust owns the equality, hashing and collision handling of native tables.
// Only user-written impls need a method body. Derives stay on the type.
pub(super) fn implementations(
    project: &Project<'_>, ty: &Ty, path: &str, rust: &mut String,
    register: &mut impl FnMut(&Checked),
) -> Result<(), Diagnostic> {
    let derived = project.structural_derives(ty);
    let explicit = |name| project.implements_key_trait(ty, name, crate::diagnostic::Position::START);
    if !derived.partial_eq && explicit("PartialEq")? {
        let checked = crate::check::key_method(project, ty, true)?;
        writeln!(rust, "impl PartialEq for {path} {{\n    fn eq(&self, other: &Self) -> bool {{").unwrap();
        if let Some(eq) = field_comparison(&checked) {
            writeln!(rust, "        {eq}").unwrap();
        } else {
            register(&checked);
            body(rust, &checked, "compare", true, false, project, Context::Program(None))?;
            rust.push_str("        compare(&std::cell::Cell::new(0), self.clone(), other.clone()).unwrap()\n");
        }
        rust.push_str("    }\n}\n");
    }
    if !derived.eq && explicit("Eq")? {
        writeln!(rust, "impl Eq for {path} {{}}").unwrap();
    }
    if !derived.hash && explicit("Hash")? {
        let checked = crate::check::key_method(project, ty, false)?;
        writeln!(rust, "impl std::hash::Hash for {path} {{\n    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {{").unwrap();
        if let Some(field) = field_hash(project, ty, &checked) {
            writeln!(rust, "        std::hash::Hash::hash(&{field}, state);").unwrap();
        } else {
            register(&checked);
            body(rust, &checked, "hash_input", true, false, project, Context::Program(None))?;
            rust.push_str("        state.write(hash_input(&std::cell::Cell::new(0), self.clone()).unwrap().as_slice());\n");
        }
        rust.push_str("    }\n}\n");
    }
    for (query, projection) in project.borrowed_projections(ty) {
        let query = rust_type(&query).ok_or_else(|| Diagnostic::compiler("unsupported borrowed key type"))?;
        let expression = borrow_expression(&projection);
        writeln!(rust, "impl std::borrow::Borrow<{query}> for {path} {{\n    fn borrow(&self) -> &{query} {{ {expression} }}\n}}").unwrap();
    }
    Ok(())
}

pub(super) fn table_type(map: &HashType, vector: VectorStorage) -> Option<String> {
    let key = if matches!(map.key(), Ty::Vector(Element::U8)) {
        "Vec<u8>".into()
    } else {
        local_type(map.key(), vector)?
    };
    let table = if let Some(item) = map.value() {
        format!(
            "std::collections::HashMap<{key}, {}>",
            local_type(item, vector)?
        )
    } else {
        format!("std::collections::HashSet<{key}>")
    };
    Some(table)
}

pub(super) fn operation(
    op: &HashOp,
    args: &[usize],
    steps: &[Step],
    vector: VectorStorage,
    owner: Option<String>,
    previous: Option<usize>,
) -> Option<String> {
    if matches!(op, HashOp::New(_)) {
        return Some("Default::default()".into());
    }
    let id = args[0];
    if matches!(op, HashOp::Finish) {
        return Some(format!("airr_std::hash_finish(_value{id}.as_slice())"));
    }
    if matches!(op, HashOp::Bytes) {
        let bytes = format!("airr_std::hash_bytes(&_value{id})");
        return Some(match vector {
            VectorStorage::Owned | VectorStorage::Snapshot => bytes,
            VectorStorage::SharedView => format!("airr_std::ScalarVector::from_vec({bytes})"),
            VectorStorage::FixedView => return None,
        });
    }
    let Ty::Hash(map) = &steps[id].ty else {
        return None;
    };
    let save = previous
        .map(|id| format!("_value{id} = "))
        .unwrap_or_default();
    let owner = owner.unwrap_or_else(|| value(steps, id));
    let table = format!("_value{id}");
    if matches!(op, HashOp::Keys) {
        let keys = if map.value().is_some() { "keys" } else { "iter" };
        return Some(format!("airr_std::SharedVector::from_vec({table}.{keys}().cloned().collect())"));
    }
    if matches!(op, HashOp::Len) {
        return Some(format!("{table}.len() as i64"));
    }
    if matches!(op, HashOp::Rebind) {
        return Some(owner);
    }
    if matches!(op, HashOp::Entries) {
        let key = if matches!(map.key(), Ty::Vector(Element::U8)) {
            match vector {
                VectorStorage::Snapshot | VectorStorage::Owned => "key.clone()",
                VectorStorage::SharedView => "airr_std::ScalarVector::from_vec(key.clone())",
                VectorStorage::FixedView => return None,
            }
        } else {
            "key.clone()"
        };
        let pair = if map.value().is_some() {
            format!("|(key, item)| ({key}, item.clone())")
        } else {
            format!("|key| ({key}, ())")
        };
        return Some(format!(
            "airr_std::SharedVector::from_vec({table}.iter().map({pair}).collect())"
        ));
    }
    let key = args[1];
    if matches!(op, HashOp::Entry(..)) {
        return Some(value(steps, key));
    }
    let query_ty = &steps[key].ty;
    let slice = match query_ty {
        Ty::String | Ty::ByteView => format!("_value{key}.as_bytes()"),
        Ty::Vector(_) if scalar_vector(query_ty) && vector == VectorStorage::FixedView => {
            format!("_value{key}.iter_from(0).collect::<Vec<_>>().as_slice()")
        }
        Ty::Vector(_) => format!("_value{key}.as_slice()"),
        _ => String::new(),
    };
    if matches!(op, HashOp::Put | HashOp::Ensure | HashOp::Replace | HashOp::SetInsert) {
        let key = if matches!(map.key(), Ty::Vector(Element::U8)) {
            format!("({slice}).to_vec()")
        } else {
            value(steps, key)
        };
        let action = if map.value().is_some() {
            let item = value(steps, args[2]);
            if matches!(op, HashOp::Ensure) {
                format!("table.entry({key}).or_insert({item})")
            } else {
                format!("table.insert({key}, {item})")
            }
        } else {
            format!("table.insert({key})")
        };
        if matches!(op, HashOp::SetInsert) {
            return Some(format!("{{ let mut table = {owner}; ({action}, table) }}"));
        }
        return Some(format!(
            "{{ let mut next = {owner}; let table = &mut next; {save}{action}; next }}"
        ));
    }

    // String keys accept arbitrary byte queries, including invalid UTF-8.
    let utf8 = *map.key() == Ty::String && *query_ty != Ty::String;
    let key_ref = match map.key() {
        Ty::String if utf8 => "text".into(),
        Ty::String => format!("_value{key}.as_str()"),
        Ty::ByteView | Ty::Vector(Element::U8) => slice.clone(),
        Ty::Struct(s) if s.is_array() && map.key() != query_ty => slice.clone(),
        _ => format!("&_value{key}"),
    };
    let lookup = |source: &str, method: &str| {
        let call = format!("{source}.{method}({key_ref})");
        if utf8 {
            format!("std::str::from_utf8({slice}).ok().and_then(|text| {call})")
        } else {
            call
        }
    };
    Some(match op {
        HashOp::Contains => {
            let method = if map.value().is_some() {
                "contains_key"
            } else {
                "contains"
            };
            let call = format!("{table}.{method}({key_ref})");
            if utf8 {
                format!("std::str::from_utf8({slice}).is_ok_and(|text| {call})")
            } else {
                call
            }
        }
        HashOp::Get(..) | HashOp::Previous(_) | HashOp::GetOrDefault | HashOp::SlotValue => {
            let get = lookup("table", "get");
            let result = match op {
                HashOp::GetOrDefault => {
                    format!("{get}.cloned().unwrap_or({})", value(steps, args[2]))
                }
                HashOp::SlotValue => format!("{get}.expect(\"checked entry exists\").clone()"),
                _ => format!("{get}.cloned()"),
            };
            format!("{{ let table = &{table}; {result} }}")
        }
        HashOp::Remove | HashOp::SetRemove => {
            let remove = if utf8 && map.value().is_none() {
                format!("std::str::from_utf8({slice}).is_ok_and(|text| table.remove(text))")
            } else {
                lookup("table", "remove")
            };
            if matches!(op, HashOp::SetRemove) {
                format!("{{ let mut table = {owner}; ({remove}, table) }}")
            } else {
                format!("{{ let mut next = {owner}; let table = &mut next; {save}{remove}; next }}")
            }
        }
        _ => return None,
    })
}
