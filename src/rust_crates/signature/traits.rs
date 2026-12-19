use super::Ty;
#[cfg(feature = "compiler")]
use super::{Json, RustType, Signature, containers, read_signature, text};
#[cfg(feature = "compiler")]
use std::collections::BTreeMap;

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) enum RustTrait {
    Display,
    Debug,
    FormatWrite,
    IoWrite,
    Declared { path: String, implementors: Vec<Ty> },
}

impl RustTrait {
    pub(crate) fn path(&self) -> &str {
        match self {
            Self::Display => "std::fmt::Display",
            Self::Debug => "std::fmt::Debug",
            Self::FormatWrite => "std::fmt::Write",
            Self::IoWrite => "std::io::Write",
            Self::Declared { path, .. } => path,
        }
    }

    pub(crate) fn accepts(&self, ty: &Ty) -> bool {
        match self {
            Self::Display | Self::Debug => matches!(
                ty,
                Ty::I64 | Ty::U8 | Ty::F64 | Ty::Char | Ty::Bool | Ty::String
            ),
            Self::Declared { implementors, .. } => implementors.contains(ty),
            Self::FormatWrite => ty == &Ty::String,
            Self::IoWrite => matches!(ty, Ty::Vector(crate::value::Element::U8)),
        }
    }

    pub(crate) fn rust_parameter(&self) -> Option<String> {
        // A re-export can expose a function without exposing a path to its trait.
        // rustc still checks the coercion at the call.
        match self {
            Self::Declared { .. } => None,
            _ => Some(format!("&dyn {}", self.path())),
        }
    }

    #[cfg(feature = "compiler")]
    pub(super) fn read(doc: &Json, reference: &Json, writable: bool) -> Option<Self> {
        let object = &reference["type"]["dyn_trait"];
        let [bound] = object["traits"].as_array()?.as_slice() else {
            return None;
        };
        if object["lifetime"]
            .as_str()
            .is_some_and(|l| l != "'_" && Some(l) != reference["lifetime"].as_str())
            || !bound["generic_params"].as_array()?.is_empty()
            || !bound["trait"]["args"].is_null()
        {
            return None;
        }
        let id = bound["trait"]["id"].as_u64()?.to_string();
        let path = &doc["paths"][&id]["path"];
        if writable && path == &serde_json::json!(["core", "fmt", "Write"]) {
            return Some(Self::FormatWrite);
        }
        if writable
            && (path == &serde_json::json!(["std", "io", "Write"])
                || path == &serde_json::json!(["core", "io", "write", "Write"]))
        {
            return Some(Self::IoWrite);
        }
        if path == &serde_json::json!(["core", "fmt", "Display"]) {
            return Some(Self::Display);
        }
        if path == &serde_json::json!(["core", "fmt", "Debug"]) {
            return Some(Self::Debug);
        }
        let decl = &doc["index"][&id]["inner"]["trait"];
        if decl["is_dyn_compatible"] != true {
            return None;
        }
        let mut implementors = Vec::new();
        for implementation in decl["implementations"].as_array()? {
            let imp = &doc["index"][implementation.to_string()]["inner"]["impl"];
            if imp["is_negative"] == false
                && imp["generics"]["params"]
                    .as_array()
                    .is_some_and(Vec::is_empty)
                && imp["generics"]["where_predicates"]
                    .as_array()
                    .is_some_and(Vec::is_empty)
                && imp["for"]["primitive"].is_string()
                && let Ok(RustType::Scalar(ty)) = RustType::read(doc, &imp["for"], true, 0, None)
            {
                implementors.push(ty);
            }
        }
        let path = path
            .as_array()?
            .iter()
            .map(Json::as_str)
            .collect::<Option<Vec<_>>>()?
            .join("::");
        Some(Self::Declared { path, implementors })
    }
}

#[cfg(feature = "compiler")]
pub(in crate::rust_crates) fn trait_method(
    doc: &Json,
    function: &Json,
    decl: &Json,
) -> Result<Signature, String> {
    let mut function = function.clone();
    let params = decl["generics"]["params"]
        .as_array()
        .ok_or("missing trait parameters")?;
    let mut names = vec!["Self"];
    if let [rhs] = params.as_slice()
        && rhs["kind"]["type"]["default"]["generic"] == "Self"
        && rhs["kind"]["type"]["bounds"]
            .as_array()
            .is_some_and(|bounds| {
                bounds.iter().all(|b| {
                    matches!(
                        text::path(doc, &b["trait_bound"]["trait"])
                            .join("::")
                            .as_str(),
                        "core::marker::PointeeSized" | "core::marker::Sized"
                    )
                })
            })
    {
        names.push(rhs["name"].as_str().ok_or("missing trait rhs")?);
    } else if !params.is_empty() {
        return Err("trait type parameters require an adapter".into());
    }
    for name in names {
        containers::slots(&mut function["sig"], &[name]);
    }
    let params = &function["generics"]["params"];
    let collection_item = params
        .as_array()
        .and_then(|params| match params.as_slice() {
            [p] if function["sig"]["output"]["generic"] == p["name"] => {
                let [b] = p["kind"]["type"]["bounds"].as_array()?.as_slice() else {
                    return None;
                };
                let tr = &b["trait_bound"]["trait"];
                if text::path(doc, tr).join("::") != "core::iter::traits::collect::FromIterator" {
                    return None;
                }
                let item = &tr["args"]["angle_bracketed"]["args"][0]["type"]["qualified_path"];
                (item["name"] == "Item" && item["self_type"]["generic"] == "Self").then_some(())
            }
            _ => None,
        });
    if collection_item.is_some() {
        function["sig"]["output"] = serde_json::json!({"airr_collect_vec":true});
        function["generics"]["params"] = serde_json::json!([]);
    }
    if let Some(preds) = function["generics"]["where_predicates"].as_array_mut() {
        preds.retain(|p| {
            let b = &p["bound_predicate"];
            !(b["type"]["generic"] == "Self"
                && b["bounds"].as_array().is_some_and(|bounds| {
                    bounds.iter().all(|t| {
                        text::path(doc, &t["trait_bound"]["trait"]).join("::")
                            == "core::marker::Sized"
                            && t["trait_bound"]["modifier"] == "none"
                    })
                }))
        });
    }
    let mut sig = read_signature(doc, &function, &[], false, &BTreeMap::new())?;
    sig.slots = 1;
    sig.receivers = Some(Vec::new());
    Ok(sig)
}

#[cfg(feature = "compiler")]
pub(in crate::rust_crates) fn concrete_receiver(doc: &Json, ty: &Json) -> Option<Ty> {
    match RustType::read(doc, ty, true, 0, None).ok()? {
        RustType::Object(o) => Some(Ty::RustObject(o)),
        RustType::Scalar(t) => Some(t),
        RustType::String => Some(Ty::String),
        _ => None,
    }
}
