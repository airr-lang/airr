//! Concrete input types for standard traits that accept text, paths and bytes.
#[cfg(feature = "compiler")]
use super::Json;
use super::RustType;
use crate::value::{Element, RustObject, Ty};
#[cfg(feature = "compiler")]
use std::collections::BTreeMap;

#[derive(Clone, Copy, serde::Deserialize, serde::Serialize)]
pub(crate) enum OsView {
    Path,
    OsStr,
}

impl OsView {
    #[cfg(feature = "compiler")]
    pub fn from_path(name: &str) -> Option<Self> {
        match name {
            "std::path::Path" => Some(Self::Path),
            "std::ffi::os_str::OsStr" => Some(Self::OsStr),
            _ => None,
        }
    }

    pub fn path(self) -> &'static str {
        match self {
            Self::Path => "::std::path::Path",
            Self::OsStr => "::std::ffi::OsStr",
        }
    }

    pub fn owner(self) -> RustObject {
        match self {
            Self::Path => RustObject::PathBuf,
            Self::OsStr => RustObject::OsString,
        }
    }
}

#[cfg(feature = "compiler")]
pub(super) fn path(doc: &Json, ty: &Json) -> Vec<String> {
    ty["id"]
        .as_u64()
        .and_then(|id| doc["paths"][id.to_string()]["path"].as_array())
        .into_iter()
        .flatten()
        .filter_map(|s| s.as_str().map(str::to_owned))
        .collect()
}

#[derive(Clone, Copy, serde::Deserialize, serde::Serialize)]
pub(crate) enum TextBound {
    Str,
    Path,
    OsStr,
    Pattern,
    Address,
    Bytes,
}

impl TextBound {
    #[cfg(feature = "compiler")]
    fn read(doc: &Json, bounds: &[Json]) -> Option<Self> {
        let mut required = bounds.iter().filter(|b| !maybe_unsized(doc, b));
        let b = required.next()?;
        if required.next().is_some() {
            return None;
        }
        let b = &b["trait_bound"];
        if !matches!(b["modifier"].as_str(), Some("none" | "maybe_const"))
            || !b["generic_params"].as_array()?.is_empty()
        {
            return None;
        }
        let tr = &b["trait"];
        match path(doc, tr).join("::").as_str() {
            "core::str::pattern::Pattern" => Some(Self::Pattern),
            "std::net::socket_addr::ToSocketAddrs" => Some(Self::Address),
            "core::convert::AsRef" => {
                let t = &tr["args"]["angle_bracketed"]["args"][0]["type"];
                if t["primitive"] == "str" {
                    Some(Self::Str)
                } else if t["slice"]["primitive"] == "u8" {
                    Some(Self::Bytes)
                } else {
                    match path(doc, &t["resolved_path"]).join("::").as_str() {
                        "std::path::Path" => Some(Self::Path),
                        "std::ffi::os_str::OsStr" => Some(Self::OsStr),
                        _ => None,
                    }
                }
            }
            _ => None,
        }
    }

    pub(in crate::rust_crates) fn argument(self, ty: &Ty) -> Option<RustType> {
        match (self, ty) {
            (Self::Bytes, Ty::ByteView | Ty::Vector(Element::U8)) => {
                Some(RustType::Slice(Box::new(RustType::Scalar(Ty::U8))))
            }
            (
                Self::Path | Self::OsStr,
                Ty::RustObject(obj @ (RustObject::PathBuf | RustObject::OsString)),
            )
            | (Self::Address, Ty::RustObject(obj @ RustObject::SocketAddr)) => {
                Some(RustType::Shared(Box::new(RustType::Object(*obj))))
            }
            // A char implements Pattern directly (e.g. str::contains).
            (Self::Pattern, Ty::Char) => Some(RustType::Scalar(Ty::Char)),
            _ => None,
        }
    }
}

#[cfg(feature = "compiler")]
fn maybe_unsized(doc: &Json, b: &Json) -> bool {
    let b = &b["trait_bound"];
    b["modifier"] == "maybe"
        && b["generic_params"].as_array().is_some_and(Vec::is_empty)
        && path(doc, &b["trait"]).join("::") == "core::marker::Sized"
}

#[cfg(feature = "compiler")]
pub(super) fn specialize(doc: &Json, function: &Json) -> Option<Json> {
    let generics = &function["generics"];
    let mut available = BTreeMap::new();
    for p in generics["params"].as_array()? {
        if let Some(bounds) = p["kind"]["type"]["bounds"].as_array() {
            available.insert(p["name"].as_str()?, bounds.clone());
        }
    }
    for p in generics["where_predicates"].as_array()? {
        let b = &p["bound_predicate"];
        if b["generic_params"].as_array().is_some_and(Vec::is_empty)
            && let Some(n) = b["type"]["generic"].as_str()
            && let Some(bounds) = available.get_mut(n)
        {
            bounds.extend_from_slice(b["bounds"].as_array()?);
        }
    }
    let chosen = available
        .iter()
        .filter_map(|(&n, b)| Some((n, TextBound::read(doc, b)?)))
        .collect::<BTreeMap<_, _>>();
    if chosen.is_empty() {
        return None;
    }
    // &[String] implements IntoIterator<Item=&String>. Check both the iterator
    // predicate and its item constraint before removing either type variable.
    let string_lists = available
        .iter()
        .filter_map(|(&name, bounds)| {
            let [b] = bounds.as_slice() else { return None };
            let bound = &b["trait_bound"];
            let tr = &bound["trait"];
            let angle = &tr["args"]["angle_bracketed"];
            if bound["modifier"] != "none"
                || !bound["generic_params"].as_array()?.is_empty()
                || path(doc, tr).join("::") != "core::iter::traits::collect::IntoIterator"
                || !angle["args"].as_array()?.is_empty()
            {
                return None;
            }
            let [item] = angle["constraints"].as_array()?.as_slice() else {
                return None;
            };
            let element = item["binding"]["equality"]["type"]["generic"].as_str()?;
            (item["name"] == "Item"
                && item["args"].is_null()
                && matches!(
                    chosen.get(element),
                    Some(TextBound::OsStr | TextBound::Path | TextBound::Str)
                )
                && !mentions_type(&function["sig"], element))
            .then_some(name)
        })
        .collect::<std::collections::BTreeSet<_>>();
    let selected = |n: &str| chosen.contains_key(n) || string_lists.contains(n);
    let mut result = function.clone();
    result["generics"]["params"]
        .as_array_mut()?
        .retain(|p| !p["name"].as_str().is_some_and(selected));
    result["generics"]["where_predicates"]
        .as_array_mut()?
        .retain(|p| {
            let b = &p["bound_predicate"];
            !(b["generic_params"].as_array().is_some_and(Vec::is_empty)
                && b["type"]["generic"].as_str().is_some_and(selected))
        });
    for param in result["sig"]["inputs"].as_array_mut()? {
        if param[1]["generic"]
            .as_str()
            .is_some_and(|s| string_lists.contains(s))
        {
            param[1] = serde_json::json!({"airr_string_list": true});
        } else if let Some(bound) = param[1]["generic"].as_str().and_then(|s| chosen.get(s)) {
            param[1] = serde_json::json!({"airr_text_argument": bound});
        } else {
            let r = &param[1]["borrowed_ref"];
            if r["is_mutable"] == false
                && r["lifetime"] != "'static"
                && let Some(n) = r["type"]["generic"].as_str()
                && available
                    .get(n)
                    .is_some_and(|bounds| bounds.iter().any(|b| maybe_unsized(doc, b)))
                && let Some(bound @ (TextBound::OsStr | TextBound::Path | TextBound::Str)) =
                    chosen.get(n)
            {
                param[1]["airr_text_argument"] = serde_json::json!(bound);
            }
        }
    }
    Some(result)
}

#[cfg(feature = "compiler")]
fn mentions_type(value: &Json, name: &str) -> bool {
    match value {
        Json::Object(fields) => {
            value["generic"] == name || fields.values().any(|v| mentions_type(v, name))
        }
        Json::Array(values) => values.iter().any(|v| mentions_type(v, name)),
        _ => false,
    }
}
