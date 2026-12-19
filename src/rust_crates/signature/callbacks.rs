//! Import synchronous callables whose arguments and result cross by value.
#[cfg(feature = "compiler")]
use super::{Json, RustType, Signature, text};
use super::Ty;

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum Permission {
    Fn,
    FnMut,
    FnOnce,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct Callback {
    pub slot: usize,
    pub permission: Permission,
    pub inputs: Vec<Ty>,
    pub output: Ty,
}

#[cfg(feature = "compiler")]
pub(super) fn signature(doc: &Json, function: &Json) -> Option<Signature> {
    let generics = &function["generics"];
    let [param] = generics["params"].as_array()?.as_slice() else {
        return None;
    };
    let name = param["name"].as_str()?;
    let decl = &param["kind"]["type"];
    let mut bounds = decl["bounds"].as_array()?.clone();
    for pred in generics["where_predicates"].as_array()? {
        let p = &pred["bound_predicate"];
        if p["type"]["generic"] != name || !p["generic_params"].as_array()?.is_empty() {
            return None;
        }
        bounds.extend_from_slice(p["bounds"].as_array()?);
    }
    let [b] = bounds.as_slice() else { return None };
    let bound = &b["trait_bound"];
    if bound["modifier"] != "none" || !bound["generic_params"].as_array()?.is_empty() {
        return None;
    }
    let tr = &bound["trait"];
    let permission = match text::path(doc, tr).join("::").as_str() {
        "core::ops::function::Fn" => Permission::Fn,
        "core::ops::function::FnMut" => Permission::FnMut,
        "core::ops::function::FnOnce" => Permission::FnOnce,
        _ => return None,
    };
    let scalar = |t: &Json| {
        if t.is_null() || t["tuple"].as_array().is_some_and(Vec::is_empty) {
            return Some(Ty::Null);
        }
        match RustType::read(doc, t, false, 0, None).ok()? {
            RustType::Scalar(t) => Some(t),
            _ => None,
        }
    };
    let args = &tr["args"]["parenthesized"];
    let inputs = args["inputs"]
        .as_array()?
        .iter()
        .map(scalar)
        .collect::<Option<_>>()?;
    let output = scalar(&args["output"])?;
    let mut slot = None;
    let mut parameters = Vec::new();
    for (i, p) in function["sig"]["inputs"].as_array()?.iter().enumerate() {
        let ty = if p[1]["generic"] == name {
            if slot.replace(i).is_some() {
                return None;
            }
            // The checker replaces this slot with the concrete closure type.
            Ty::Null
        } else {
            scalar(&p[1])?
        };
        parameters.push((p[0].as_str()?.to_owned(), RustType::Scalar(ty)));
    }
    let mut sig = Signature::concrete(
        parameters,
        RustType::Scalar(scalar(&function["sig"]["output"])?),
    );
    sig.callable = Some(Callback {
        slot: slot?,
        permission,
        inputs,
        output,
    });
    Some(sig)
}
