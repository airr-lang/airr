#[cfg(feature = "compiler")]
use super::{Json, read_signature, text};
use super::{RustType, Signature, Ty};
use crate::value::HashType;

#[derive(Clone, Copy, PartialEq, Eq, serde::Deserialize, serde::Serialize)]
pub(crate) enum Container {
    Vec,
    Map,
    Set,
}

impl Container {
    // AirR stores nullable primitive vectors with Rust's Option layout.
    pub(super) fn supports_element(self, ty: &RustType, unresolved: bool) -> bool {
        let value = match ty {
            RustType::Option(inner) if self == Self::Vec => inner.as_ref(),
            _ => ty,
        };
        match value {
            RustType::Slot(_) => unresolved,
            RustType::String => true,
            RustType::Scalar(t) => {
                unresolved
                    || matches!(
                        t,
                        Ty::I64
                            | Ty::Usize
                            | Ty::RustNumber(_)
                            | Ty::U8
                            | Ty::Char
                            | Ty::Bool
                            | Ty::F64
                            | Ty::Null
                    )
            }
            _ => false,
        }
    }

    fn hash_key(self, ty: &RustType) -> bool {
        matches!(self, Self::Map | Self::Set)
            && (matches!(ty, RustType::Scalar(t) if HashType::structural(t, true, &|_| true))
                || matches!(ty, RustType::Collection(Self::Vec, args)
                    if matches!(args.as_slice(), [RustType::Scalar(Ty::U8)])))
    }

    #[cfg(feature = "compiler")]
    pub fn from_path(path: &str) -> Option<Self> {
        match path {
            "alloc::vec::Vec" => Some(Self::Vec),
            "std::collections::hash::map::HashMap" => Some(Self::Map),
            "std::collections::hash::set::HashSet" => Some(Self::Set),
            _ => None,
        }
    }
    #[cfg(feature = "compiler")]
    pub fn arity(self) -> usize {
        if self == Self::Map { 2 } else { 1 }
    }
    pub fn path(self) -> &'static str {
        match self {
            Self::Vec => "::std::vec::Vec",
            Self::Map => "::std::collections::HashMap",
            Self::Set => "::std::collections::HashSet",
        }
    }
    pub fn ty(self, args: &[Ty]) -> Option<Ty> {
        match (self, args) {
            (Self::Vec, [item]) => Ty::vector_of(item),
            (Self::Map, [_, _]) | (Self::Set, [_]) => {
                Some(Ty::Hash(HashType(args.to_vec())))
            }
            _ => None,
        }
    }
}

#[cfg(feature = "compiler")]
pub(in crate::rust_crates) fn slots(v: &mut Json, names: &[&str]) {
    if let Some(i) = v["generic"]
        .as_str()
        .and_then(|n| names.iter().position(|&s| s == n))
    {
        *v = serde_json::json!({"airr_type_slot": i});
    } else {
        match v {
            Json::Object(obj) => obj.values_mut().for_each(|v| slots(v, names)),
            Json::Array(items) => items.iter_mut().for_each(|v| slots(v, names)),
            _ => {}
        }
    }
}

#[cfg(feature = "compiler")]
fn mark_default(value: &mut Json, name: &str) {
    if value["generic"] == name {
        *value = serde_json::json!({"airr_storage_default":true});
    } else {
        match value {
            Json::Object(fields) => fields.values_mut().for_each(|v| mark_default(v, name)),
            Json::Array(items) => items.iter_mut().for_each(|v| mark_default(v, name)),
            _ => {}
        }
    }
}

/// Start with the reflexive Borrow impl. At instantiation an actual slice
/// query may instead select Borrow<[T]> for a vector or array.
#[cfg(feature = "compiler")]
fn bind_query(doc: &Json, function: &mut Json, key: &str) -> Option<()> {
    let generics = &function["generics"];
    let [param] = generics["params"].as_array()?.as_slice() else {
        return None;
    };
    let query = param["name"].as_str()?;
    if !param["kind"]["type"]["bounds"].as_array()?.is_empty() {
        return None;
    }
    let mut borrowed = false;
    for pred in generics["where_predicates"].as_array()? {
        let p = &pred["bound_predicate"];
        if !p["generic_params"].as_array()?.is_empty() {
            return None;
        }
        for b in p["bounds"].as_array()? {
            let b = &b["trait_bound"];
            let tr = &b["trait"];
            if !b["generic_params"].as_array()?.is_empty() {
                return None;
            }
            match (
                p["type"]["generic"].as_str()?,
                text::path(doc, tr).join("::").as_str(),
                b["modifier"].as_str()?,
            ) {
                (k, "core::borrow::Borrow", "none")
                    if k == key
                        && tr["args"]["angle_bracketed"]["args"][0]["type"]["generic"] == query =>
                {
                    borrowed = true
                }
                (q, "core::hash::Hash" | "core::cmp::Eq", "none")
                | (q, "core::marker::Sized", "maybe")
                    if q == query =>
                {
                    ()
                }
                _ => return None,
            }
        }
    }
    if !borrowed {
        return None;
    }
    let query = query.to_owned();
    slots(&mut function["sig"], &[&query]);
    function["generics"] = serde_json::json!({"params":[],"where_predicates":[]});
    Some(())
}

/// Instantiate the default allocator and hasher, leaving the data types for
/// the AirR call site. Other impl predicates must be checked before admitting
/// a method. In particular a bound on a callback cannot be discarded here.
#[cfg(feature = "compiler")]
pub(in crate::rust_crates) fn method(
    doc: &Json,
    f: &Json,
    receiver: &Json,
    parent: &Json,
) -> Option<Result<Signature, String>> {
    let recv = &receiver["resolved_path"];
    let path = text::path(doc, recv).join("::");
    let arity = match path.as_str() {
        "core::result::Result" => 2,
        _ if crate::value::NativeGeneric::lookup(&path).is_some() => 1,
        _ => Container::from_path(&path)?.arity(),
    };
    let args = recv["args"]["angle_bracketed"]["args"].as_array()?;
    let names = args
        .get(..arity)?
        .iter()
        .map(|a| a["type"]["generic"].as_str())
        .collect::<Option<Vec<_>>>()?;
    let bound_ok = |name: &str, v: &Json| {
        let b = &v["trait_bound"];
        if !b["generic_params"].as_array().is_some_and(Vec::is_empty) {
            return false;
        }
        let tr = text::path(doc, &b["trait"]).join("::");
        if tr == "core::marker::Sized" && b["modifier"] == "maybe" {
            return true;
        }
        if !matches!(b["modifier"].as_str(), Some("none" | "maybe_const")) {
            return false;
        }
        if names.contains(&name) {
            return matches!(
                Container::from_path(&path),
                Some(Container::Map | Container::Set)
            ) && name == names[0]
                && matches!(tr.as_str(), "core::hash::Hash" | "core::cmp::Eq");
        }
        args.iter()
            .skip(arity)
            .any(|arg| arg["type"]["generic"] == name)
            && matches!(
                tr.as_str(),
                "core::alloc::Allocator"
                    | "core::alloc::alloc::Allocator"
                    | "core::alloc::AllocatorClone"
                    | "core::alloc::alloc::AllocatorClone"
                    | "core::hash::BuildHasher"
            )
    };
    for p in parent["params"].as_array()? {
        let name = p["name"].as_str()?;
        if !p["kind"]["type"]["bounds"]
            .as_array()?
            .iter()
            .all(|b| bound_ok(name, b))
        {
            return None;
        }
    }
    for p in parent["where_predicates"].as_array()? {
        let q = &p["bound_predicate"];
        let name = q["type"]["generic"].as_str()?;
        if !q["generic_params"].as_array()?.is_empty()
            || !q["bounds"].as_array()?.iter().all(|b| bound_ok(name, b))
        {
            return None;
        }
    }
    let mut f = f.clone();
    if let Some(preds) = f["generics"]["where_predicates"].as_array_mut() {
        preds.retain(|p| {
            let q = &p["bound_predicate"];
            !(q["generic_params"].as_array().is_some_and(Vec::is_empty)
                && q["type"]["generic"].as_str().is_some_and(|name| {
                    args.iter()
                        .skip(arity)
                        .any(|arg| arg["type"]["generic"] == name)
                        && q["bounds"]
                            .as_array()
                            .is_some_and(|bounds| bounds.iter().all(|b| bound_ok(name, b)))
                }))
        });
    }
    if matches!(
        Container::from_path(&path),
        Some(Container::Map | Container::Set)
    ) {
        bind_query(doc, &mut f, names[0]);
    }

    // Mark only the allocator/hasher variables belonging to this impl.
    // The same names in an unrelated crate may denote a custom storage type.
    for arg in args.iter().skip(arity) {
        if let Some(name) = arg["type"]["generic"].as_str() {
            mark_default(&mut f["sig"], name);
        }
    }
    slots(&mut f["sig"], &names);
    let mut sig = read_signature(doc, &f, &[], false, &Default::default());
    if let Ok(sig) = &mut sig {
        sig.slots = names.len();
    }
    Some(sig)
}

impl RustType {
    fn infer(&self, actual: &Ty, slots: &mut [Option<Ty>]) -> Result<(), String> {
        match self {
            Self::Generic(kind, item) => {
                if let Ty::Struct(s) = actual
                    && s.native_generic() == Some(*kind)
                {
                    item.infer(&s.0.arguments[0], slots)?;
                }
            }
            Self::Slot(i) => {
                let v = &mut slots[*i];
                if v.as_ref().is_some_and(|t| t != actual) {
                    return Err(format!(
                        "conflicting Rust type arguments {:?} and {actual:?}",
                        v.as_ref().unwrap()
                    ));
                }
                *v = Some(actual.clone());
            }
            Self::Shared(t) | Self::Mutable(t) => t.infer(actual, slots)?,
            Self::Collection(Container::Vec, args) => {
                if let Ty::Vector(el) = actual {
                    args[0].infer(&el.ty(), slots)?
                }
            }
            Self::Collection(_, args) => {
                if let Ty::Hash(map) = actual {
                    for (a, t) in args.iter().zip(&map.0) {
                        a.infer(t, slots)?
                    }
                }
            }
            Self::Option(t) => {
                if let Ty::Enum(e) = actual
                    && e.0.name == "Option"
                    && let [item] = e.0.arguments.as_slice()
                {
                    t.infer(item, slots)?
                }
            }
            Self::Result(t, e) => {
                if let Ty::Enum(v) = actual
                    && v.0.name == "Result"
                    && let [ok, err] = v.0.arguments.as_slice()
                {
                    t.infer(ok, slots)?;
                    e.infer(err, slots)?
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn resolve_slots(
        &mut self,
        slots: &[Option<Ty>],
        receiver: Option<&super::NativeImpl>,
        hash_container: bool,
    ) -> Result<(), String> {
        match self {
            Self::IteratorItem => {
                *self = receiver
                    .and_then(|r| r.iterator_item.clone())
                    .ok_or("unsupported Rust Iterator::Item for this receiver")?;
            }
            Self::Slot(i) => {
                let t = slots[*i]
                    .as_ref()
                    .ok_or("supply the Rust container type arguments with ::<...>")?;
                // Only admit element types whose AirR and Rust representations agree.
                *self = match t {
                    Ty::String => Self::String,
                    // The generic std methods operate directly on the same
                    // concrete key representation as the generated Rust map.
                    Ty::Vector(crate::value::Element::U8) if hash_container && *i == 0 => Self::data_type(t),
                    _ if hash_container && *i == 0 && HashType::structural(t, true, &|_| true) =>
                        Self::Scalar(t.clone()),
                    Ty::I64
                    | Ty::Usize
                    | Ty::RustNumber(_)
                    | Ty::U8
                    | Ty::Char
                    | Ty::Bool
                    | Ty::F64
                    | Ty::Null => Self::Scalar(t.clone()),
                    Ty::Vector(e) if !e.is_aggregate() => Self::data_type(t),
                    Ty::Struct(s) if s.native_generic() == Some(crate::value::NativeGeneric::Mutex) =>
                        Self::Generic(crate::value::NativeGeneric::Mutex, Box::new(Self::data_type(&s.0.arguments[0]))),
                    Ty::RustObject(kind) if receiver.is_some() => Self::Object(*kind),
                    Ty::RustObject(_) => Self::Scalar(t.clone()),
                    _ => return Err(format!("unsupported native container element {t:?}")),
                };
            }
            Self::Cloned(t) => {
                let key = hash_container && matches!(**t, Self::Slot(0));
                t.resolve_slots(slots, receiver, hash_container)?;
                // HashSet::get returns a reference to the stored key. Its
                // structural representation contains no native loan.
                if key && Container::Set.hash_key(t) {
                    return Ok(());
                }
                if !matches!(
                    &**t,
                    Self::String
                        | Self::Collection(Container::Vec, _)
                        | Self::Scalar(
                            Ty::I64
                                | Ty::Usize
                                | Ty::RustNumber(_)
                                | Ty::U8
                                | Ty::Char
                                | Ty::Bool
                                | Ty::F64
                                | Ty::Null
                        )
                ) {
                    return Err("this borrowed native value requires a tracked loan".into());
                }
            }
            Self::SliceSnapshot(t) => {
                t.resolve_slots(slots, receiver, hash_container)?;
                if matches!(**t, Self::Scalar(Ty::U8)) {
                    *self = Self::ByteView;
                } else if !matches!(&**t, Self::String)
                    && !matches!(&**t, Self::Scalar(ty) if ty.element().is_some())
                {
                    return Err("unsupported native slice element representation".into());
                }
            }
            Self::Generic(_, t)
            | Self::Shared(t)
            | Self::Mutable(t)
            | Self::Slice(t)
            | Self::Option(t) => t.resolve_slots(slots, receiver, hash_container)?,
            Self::Result(t, e) => {
                t.resolve_slots(slots, receiver, hash_container)?;
                e.resolve_slots(slots, receiver, hash_container)?;
            }
            Self::Collection(kind, args) => {
                for (i, t) in args.iter_mut().enumerate() {
                    t.resolve_slots(slots, receiver, hash_container)?;
                    if !kind.supports_element(t, false) && !(hash_container && i == 0 && kind.hash_key(t)) {
                        return Err("unsupported native collection element representation".into());
                    }
                }
            }
            Self::Tuple(args) => {
                for t in args {
                    t.resolve_slots(slots, receiver, hash_container)?
                }
            }
            _ => {}
        }
        Ok(())
    }
}
impl Signature {
    // Rustdoc normalizes the key of a map or set to type slot zero. Only
    // methods taking K or &Q need a key check, not constructors or len().
    pub(crate) fn hash_query(&self) -> Option<bool> {
        let [
            (_, RustType::Shared(owner) | RustType::Mutable(owner)),
            (_, key),
            ..,
        ] = self.inputs.as_slice()
        else {
            return None;
        };
        if !matches!(
            **owner,
            RustType::Collection(Container::Map | Container::Set, _)
        ) {
            return None;
        }
        match key {
            RustType::Slot(0) => Some(false),
            RustType::Shared(t) if matches!(**t, RustType::Slot(0)) => Some(true),
            _ => None,
        }
    }

    pub fn instantiate(
        &self,
        types: &[Ty],
        explicit: &[Ty],
        expected: Option<&Ty>,
    ) -> Result<Self, String> {
        if !explicit.is_empty() && explicit.len() != self.slots {
            return Err(format!(
                "expected {} Rust container type arguments",
                self.slots
            ));
        }
        let mut slots = vec![None; self.slots];
        for (s, t) in slots.iter_mut().zip(explicit) {
            *s = Some(t.clone());
        }
        let mut result = self.clone();
        if self.hash_query() == Some(true)
            && let [Ty::Hash(map), query, ..] = types
            && let Some(element) = match query {
                Ty::Vector(e) => Some(e.ty()),
                Ty::ByteView => Some(Ty::U8),
                _ => None,
            }
            && map.accepts_query(query)
            && (matches!(map.key(), Ty::Vector(_)) || map.key().array_parts().is_some())
        {
            result.inputs[1].1 = RustType::Slice(Box::new(RustType::data_type(&element)));
        }
        for ((_, t), actual) in result.inputs.iter().zip(types) {
            t.infer(actual, &mut slots)?;
        }
        if let Some(t) = expected {
            self.output.infer(t, &mut slots)?;
        }
        let receiver = self
            .receivers
            .as_ref()
            .map(|allowed| {
                let ty = slots[0]
                    .as_ref()
                    .ok_or("specify the concrete Rust Self type with ::<...>")?;
                allowed.iter().find(|r| &r.ty == ty).ok_or_else(|| {
                    format!("Rust trait has no matching concrete implementation for {ty:?}")
                })
            })
            .transpose()?;
        result.receivers = receiver.map(|r| vec![r.clone()]);
        let hash_container = matches!(types.first(), Some(Ty::Hash(_)))
            || matches!(
                self.output,
                RustType::Collection(Container::Map | Container::Set, _)
            );
        for (_, t) in &mut result.inputs {
            t.resolve_slots(&slots, receiver, hash_container)?;
        }
        result
            .output
            .resolve_slots(&slots, receiver, hash_container)?;
        result.slots = 0;
        Ok(result)
    }
}
