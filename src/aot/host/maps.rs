//! Represent checked table versions directly. A write moves the last-use owner,
//! or detaches a snapshot before changing a table that is still observable.
use super::*;
use crate::value::{Element, HashType};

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
) -> Option<String> {
    if matches!(op, HashOp::New(_)) {
        return Some("Default::default()".into());
    }
    let id = args[0];
    let Ty::Hash(map) = &steps[id].ty else {
        return None;
    };
    let owner = owner.unwrap_or_else(|| value(steps, id));
    let table = format!("_value{id}");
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
    let bytes = match query_ty {
        Ty::String | Ty::ByteView => format!("_value{key}.as_bytes()"),
        Ty::Vector(Element::U8) if vector == VectorStorage::FixedView => {
            format!("&_value{key}.iter_from(0).collect::<Vec<_>>()")
        }
        Ty::Vector(Element::U8) => format!("&_value{key}.as_slice()[..]"),
        _ => String::new(),
    };
    if matches!(op, HashOp::Put | HashOp::Ensure | HashOp::Replace) {
        let key = if matches!(map.key(), Ty::Vector(Element::U8)) {
            format!("({bytes}).to_vec()")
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
        return Some(format!(
            "{{ let mut next = {owner}; let table = &mut next; {action}; next }}"
        ));
    }

    // String keys accept arbitrary byte queries, including invalid UTF-8.
    let utf8 = *map.key() == Ty::String && *query_ty != Ty::String;
    let key_ref = match map.key() {
        Ty::String if utf8 => "text".into(),
        Ty::String => format!("_value{key}.as_str()"),
        Ty::ByteView | Ty::Vector(Element::U8) => bytes.clone(),
        _ => format!("&_value{key}"),
    };
    let lookup = |source: &str, method: &str| {
        let call = format!("{source}.{method}({key_ref})");
        if utf8 {
            format!("std::str::from_utf8({bytes}).ok().and_then(|text| {call})")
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
                format!("std::str::from_utf8({bytes}).is_ok_and(|text| {call})")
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
        HashOp::Remove => {
            let remove = if utf8 {
                format!("if let Ok(text) = std::str::from_utf8({bytes}) {{ table.remove(text); }}")
            } else {
                format!("table.remove({key_ref});")
            };
            format!("{{ let mut next = {owner}; let table = &mut next; {remove} next }}")
        }
        _ => return None,
    })
}
