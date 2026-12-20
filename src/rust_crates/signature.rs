mod traits;
pub(crate) use traits::RustTrait;
#[cfg(feature = "compiler")]
pub(super) use traits::{concrete_receiver, trait_method};
mod callbacks;
mod containers;
pub(crate) use callbacks::{Callback, Permission};
mod text;
pub(crate) use containers::Container;
#[cfg(feature = "compiler")]
pub(super) use containers::method as container_method;

use crate::value::{RecordType, Ty};
#[cfg(feature = "compiler")]
use serde_json::Value as Json;
#[cfg(feature = "compiler")]
use std::collections::BTreeMap;

/// Guarantees for this Rust item. An unaudited item cannot establish a guarantee.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum Guarantee {
    Verified,
    MayViolate,
    #[default]
    Unknown,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct Effects {
    pub(crate) no_panic: Guarantee,
    pub(crate) no_alloc: Guarantee,
    pub(crate) pure: Guarantee,
}

impl Effects {
    pub(crate) const PURE_NO_ALLOC_NO_PANIC: Self = Self {
        no_panic: Guarantee::Verified,
        no_alloc: Guarantee::Verified,
        pure: Guarantee::Verified,
    };
}

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum RustMap {
    Option,
    Result,
    Error,
}

#[cfg(feature = "compiler")]
impl RustMap {
    pub fn from_origin(origin: &str) -> Option<Self> {
        match origin {
            "enum:core::option::Option::map" => Some(Self::Option),
            "enum:core::result::Result::map" => Some(Self::Result),
            "enum:core::result::Result::map_err" => Some(Self::Error),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) enum RustThread {
    Spawn,
    Join,
    IsFinished,
    Thread,
}

#[cfg(feature = "compiler")]
impl RustThread {
    pub fn from_origin(origin: &str) -> Option<Self> {
        match origin {
            "function:std::thread::functions::spawn" => Some(Self::Spawn),
            "struct:std::thread::join_handle::JoinHandle::join" => Some(Self::Join),
            "struct:std::thread::join_handle::JoinHandle::is_finished" => Some(Self::IsFinished),
            "struct:std::thread::join_handle::JoinHandle::thread" => Some(Self::Thread),
            _ => None,
        }
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct RustFunction {
    pub(crate) constant: bool,
    pub(crate) mapping: Option<RustMap>,
    pub(crate) thread: Option<RustThread>,
    pub(crate) callback: Option<(usize, crate::value::ErrorSet)>,
    pub(crate) constructor: bool,
    pub(crate) retain_str_inputs: bool,
    pub(crate) body: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) body_span: Option<(crate::diagnostic::Position, std::ops::Range<usize>)>,
    pub(crate) name: String,
    pub(crate) path: String,
    pub(crate) display: String,
    pub(crate) signature: Result<Signature, String>,
    pub(crate) effects: std::cell::Cell<Effects>,
}

impl RustFunction {
    /// These std methods return a view into the receiver, never the lookup key.
    pub(crate) fn borrows_receiver(&self) -> bool {
        self.path.starts_with("::std::")
            && [
                "::HashMap::get",
                "::Arc::as_ref",
                "::Path::parent",
                "::Path::file_name",
            ]
            .iter()
            .any(|suffix| self.path.ends_with(suffix))
    }

    pub(crate) fn record_constructor(&self) -> Option<&RecordType> {
        match &self.signature.as_ref().ok()?.output {
            RustType::StrRecord(record, _) if self.constructor => Some(record),
            _ => None,
        }
    }

    /// Conversions are part of the AirR call. In particular the typed CFG may
    /// materialize an owned string even when the Rust function only returns a view.
    pub(crate) fn call_effects(&self) -> Effects {
        let mut effects = self.effects.get();
        if self.signature.as_ref().is_ok_and(|sig| {
            sig.output.allocates_on_return()
                || (!self.constructor && sig.output.record().is_some())
                || sig.inputs.iter().any(|(_, t)| {
                    t.writable()
                        || t.needs_storage()
                        || matches!(t, RustType::StringSlice | RustType::String)
                })
        }) {
            effects.no_alloc = Guarantee::MayViolate;
        }
        effects
    }
}
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct Signature {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) callable: Option<Callback>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) const_usizes: Vec<String>,
    #[serde(default)]
    pub(crate) slots: usize,
    #[serde(default)]
    pub(crate) explicit_type: bool,
    #[serde(default)]
    pub(crate) returns_receiver: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) receivers: Option<Vec<NativeImpl>>,
    pub(crate) inputs: Vec<(String, RustType)>,
    pub(crate) output: RustType,
    pub(crate) is_async: bool,
    pub(crate) lifetime_bounds: bool,
    /// Outer references to records which must also remain live for the returned record.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub(crate) borrowed_carriers: Vec<usize>,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) struct NativeImpl {
    pub ty: Ty,
    pub iterator_item: Option<RustType>,
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) enum ArrayLength {
    Fixed(usize),
    Parameter(usize),
}

impl ArrayLength {
    pub(crate) fn fixed(&self) -> Option<usize> {
        match self {
            Self::Fixed(n) => Some(*n),
            Self::Parameter(_) => None,
        }
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(crate) enum RustType {
    Slot(usize),
    IteratorItem,
    Collection(Container, Vec<RustType>),
    Generic(crate::value::NativeGeneric, Box<RustType>),
    Scalar(Ty),
    Str,
    Object(crate::value::RustObject),
    /// An owned, non-generic dependency type. Only Rust can inspect its fields.
    Opaque(RecordType),
    ByteView,
    OwnedStrView,
    OsView(text::OsView),
    Cloned(Box<RustType>),
    TextArgument(text::TextBound),
    StringSlice,
    Slice(Box<RustType>),
    SliceSnapshot(Box<RustType>),
    Array(Box<RustType>, ArrayLength),
    Mutable(Box<RustType>),
    /// Every input sharing the returned lifetime must remain live.
    BorrowedStr(Vec<usize>),
    /// A plain native record with one shared string field. Outputs name the inputs
    /// which can supply the lifetime of that field.
    StrRecord(RecordType, Vec<usize>),
    StaticStr,
    DynTrait(RustTrait),
    MutDynTrait(RustTrait),
    String,
    Shared(Box<RustType>),
    Option(Box<RustType>),
    /// The item type of a generic native Option method, inferred at the call site.
    Parameter,
    OrderedParameter,
    Tuple(Vec<RustType>),
    Result(Box<RustType>, Box<RustType>),
}

impl RustType {
    pub(crate) fn plain_native_data(ty: &Ty) -> bool {
        matches!(
            ty,
            Ty::String
                | Ty::I64
                | Ty::U8
                | Ty::F64
                | Ty::Char
                | Ty::Bool
                | Ty::Usize
                | Ty::RustNumber(_)
                | Ty::Null
        ) || matches!(ty,Ty::Vector(e) if !e.is_aggregate())
    }
    pub(crate) fn writable(&self) -> bool {
        matches!(self, Self::Mutable(_) | Self::MutDynTrait(_))
    }

    pub(crate) fn is_marker(&self) -> bool {
        matches!(self, Self::Generic(crate::value::NativeGeneric::PhantomData, _))
    }

    pub(crate) fn mutates_owner_slot(&self) -> bool {
        matches!(self, Self::Mutable(t) if matches!(**t, Self::Object(o) if !o.copyable())
            || matches!(**t, Self::Opaque(_) | Self::Generic(..)) && !t.is_marker())
    }

    #[cfg(feature = "compiler")]
    pub(crate) fn string_source(&self) -> bool {
        matches!(self, Self::Str) || matches!(self, Self::Shared(t) if matches!(**t, Self::String))
    }

    pub(crate) fn native_element(kind: crate::value::NativeGeneric, ty: &Ty) -> bool {
        Self::plain_native_data(ty)
            || matches!(
                kind,
                crate::value::NativeGeneric::Arc | crate::value::NativeGeneric::Weak
            ) && matches!(ty, Ty::Struct(s) if s.native_generic() == Some(crate::value::NativeGeneric::Mutex))
    }

    pub(crate) fn owned_slot(ty: &Ty) -> Option<Self> {
        match ty {
            Ty::RustObject(o) => Some(Self::Object(*o)),
            Ty::Struct(s) if s.opaque_path().is_some() => Some(Self::Opaque(s.clone())),
            Ty::Struct(s) if s.is_native_handle() => Some(Self::Generic(
                s.native_generic()?,
                Box::new(Self::data_type(&s.0.arguments[0])),
            )),
            _ => None,
        }
    }

    fn data_type(ty: &Ty) -> Self {
        match ty {
            Ty::String => Self::String,
            Ty::Vector(e) if !e.is_aggregate() => {
                Self::Collection(Container::Vec, vec![Self::data_type(&e.ty())])
            }
            _ => Self::Scalar(ty.clone()),
        }
    }

    pub(crate) fn record(&self) -> Option<&RecordType> {
        match self {
            Self::StrRecord(record, _) => Some(record),
            Self::Shared(ty) => ty.record(),
            _ => None,
        }
    }

    pub(crate) fn is_str_view(&self) -> bool {
        matches!(self, Self::BorrowedStr(_) | Self::StaticStr)
    }

    pub(crate) fn copies_view(&self) -> bool {
        match self {
            Self::SliceSnapshot(_)
            | Self::OsView(_)
            | Self::Cloned(_)
            | Self::Object(crate::value::RustObject::Chars)
            | Self::ByteView
            | Self::OwnedStrView => true,
            Self::Tuple(fields) => fields.iter().any(Self::copies_view),
            Self::Option(t) => t.copies_view(),
            Self::Result(t, e) => t.copies_view() || e.copies_view(),
            _ => false,
        }
    }

    pub(crate) fn needs_storage(&self) -> bool {
        match self {
            Self::Array(..)
            | Self::SliceSnapshot(_)
            | Self::OsView(_)
            | Self::Cloned(_)
            | Self::OwnedStrView
            | Self::ByteView
            | Self::Object(_)
            | Self::Opaque(_)
            | Self::Generic(..)
            | Self::Collection(..) => true,
            Self::Tuple(fields) => fields.iter().any(Self::needs_storage),
            Self::Option(t) => t.needs_storage(),
            Self::Result(t, e) => t.needs_storage() || e.needs_storage(),
            _ => false,
        }
    }

    fn allocates_on_return(&self) -> bool {
        match self {
            Self::Array(..)
            | Self::SliceSnapshot(_)
            | Self::OsView(_)
            | Self::Generic(..)
            | Self::Collection(..)
            | Self::Cloned(_)
            | Self::String
            | Self::BorrowedStr(_)
            | Self::StaticStr
            | Self::OwnedStrView
            | Self::ByteView
            | Self::Object(_) | Self::Opaque(_) => true,
            Self::Tuple(fields) => fields.iter().any(Self::allocates_on_return),
            Self::Option(inner) => inner.allocates_on_return(),
            Self::Result(ok, err) => ok.allocates_on_return() || err.allocates_on_return(),
            _ => false,
        }
    }

    pub(crate) fn airr(
        &self,
        project: &crate::modules::Project<'_>,
        pos: crate::diagnostic::Position,
    ) -> Result<Ty, crate::diagnostic::Diagnostic> {
        Ok(match self {
            Self::IteratorItem | Self::Slot(_) => {
                return Err(crate::diagnostic::Diagnostic::compiler(
                    "unbound Rust type argument",
                ));
            }
            Self::Generic(kind, item) => {
                let t = item.airr(project, pos)?;
                if !Self::native_element(*kind, &t) {
                    return Err(crate::diagnostic::Diagnostic::new(
                        "AbiError",
                        pos,
                        format!("unsupported native type argument {t:?}"),
                    ));
                }
                Ty::Struct(kind.layout(t))
            }
            Self::Collection(kind, args) => {
                let args = args
                    .iter()
                    .map(|a| a.airr(project, pos))
                    .collect::<Result<Vec<_>, _>>()?;
                kind.ty(&args).ok_or_else(|| {
                    crate::diagnostic::Diagnostic::new(
                        "AbiError",
                        pos,
                        format!("unsupported native collection elements {args:?}"),
                    )
                })?
            }
            Self::Scalar(ty) => ty.clone(),
            Self::StrRecord(record, _) | Self::Opaque(record) => Ty::Struct(record.clone()),
            Self::OwnedStrView
            | Self::Str
            | Self::TextArgument(_)
            | Self::BorrowedStr(_)
            | Self::StaticStr
            | Self::String => Ty::String,
            Self::Object(kind) => Ty::RustObject(*kind),
            Self::OsView(view) => Ty::RustObject(view.owner()),
            Self::ByteView => Ty::ByteView,
            Self::StringSlice => Ty::Vector(crate::value::Element::String),
            Self::DynTrait(_) | Self::MutDynTrait(_) => {
                return Err(crate::diagnostic::Diagnostic::compiler(
                    "a Rust trait object needs a concrete argument",
                ));
            }
            Self::Array(item, _) | Self::Slice(item) | Self::SliceSnapshot(item) => {
                Ty::vector_of(&item.airr(project, pos)?).ok_or_else(|| {
                    crate::diagnostic::Diagnostic::new(
                        "AbiError",
                        pos,
                        "unsupported native slice element",
                    )
                })?
            }
            Self::Cloned(ty) | Self::Shared(ty) | Self::Mutable(ty) => {
                return ty.airr(project, pos);
            }
            Self::Parameter | Self::OrderedParameter => {
                return Err(crate::diagnostic::Diagnostic::compiler(
                    "unbound Rust type parameter",
                ));
            }
            Self::Option(item) => {
                let crate::modules::Item::Enum(m, i) =
                    project.std_item(&["option", "Option"], pos)?
                else {
                    return Err(crate::diagnostic::Diagnostic::compiler(
                        "missing std::option::Option",
                    ));
                };
                Ty::Enum(project.enum_type(m, i, vec![item.airr(project, pos)?], &mut vec![])?)
            }
            Self::Tuple(fields) => Ty::Struct(RecordType::tuple(
                fields
                    .iter()
                    .map(|t| t.airr(project, pos))
                    .collect::<Result<_, _>>()?,
            )),
            Self::Result(ok, err) => {
                let crate::modules::Item::Enum(m, i) =
                    project.std_item(&["result", "Result"], pos)?
                else {
                    return Err(crate::diagnostic::Diagnostic::compiler(
                        "missing std::result::Result",
                    ));
                };
                Ty::Enum(project.enum_type(
                    m,
                    i,
                    vec![ok.airr(project, pos)?, err.airr(project, pos)?],
                    &mut vec![],
                )?)
            }
        })
    }

}

// Reading rustdoc data is a native loader concern. The checker only needs
// the resolved types and signatures above.
#[cfg(feature = "compiler")]
impl RustType {
    pub(in crate::rust_crates) fn read(
        doc: &Json,
        ty: &Json,
        input: bool,
        depth: usize,
        parameter: Option<(&str, bool)>,
    ) -> Result<Self, String> {
        Self::read_with_consts(doc, ty, input, depth, parameter, &[], &BTreeMap::new())
    }

    fn read_with_consts(
        doc: &Json,
        ty: &Json,
        input: bool,
        depth: usize,
        parameter: Option<(&str, bool)>,
        consts: &[String],
        records: &BTreeMap<u64, RecordType>,
    ) -> Result<Self, String> {
        let nested = |ty: &Json, input| {
            Self::read_with_consts(doc, ty, input, depth + 1, parameter, consts, records)
        };
        if ty["airr_collect_vec"] == true {
            return Ok(Self::Collection(Container::Vec, vec![Self::IteratorItem]));
        }
        if let Some(slot) = ty["airr_type_slot"].as_u64() {
            return Ok(Self::Slot(slot as usize));
        }
        let associated = &ty["qualified_path"];
        if associated["name"] == "Item"
            && associated["self_type"]["airr_type_slot"] == 0
            && associated["args"].is_null()
            && text::path(doc, &associated["trait"]).join("::")
                == "core::iter::traits::iterator::Iterator"
        {
            return Ok(Self::IteratorItem);
        }
        if input && let Some(bound) = ty.get("airr_text_argument") {
            return Ok(Self::TextArgument(
                serde_json::from_value(bound.clone()).map_err(|e| e.to_string())?,
            ));
        }
        if input && ty["airr_string_list"] == true {
            return Ok(Self::StringSlice);
        }
        if depth > 32 {
            return Err("nested Rust type exceeds the supported depth".into());
        }
        if let Some((name, ordered)) = parameter
            && ty["generic"] == name
        {
            return Ok(if ordered {
                Self::OrderedParameter
            } else {
                Self::Parameter
            });
        }
        if let Some(name) = ty["primitive"].as_str() {
            return Ok(Self::Scalar(match name {
                "bool" => Ty::Bool,
                "i64" => Ty::I64,
                "usize" => Ty::Usize,
                "f64" => Ty::F64,
                "char" => Ty::Char,
                "u8" => Ty::U8,
                _ => match crate::value::NativeType::named(name) {
                    Some(crate::value::NativeType::Scalar(t @ Ty::RustNumber(_))) => t.clone(),
                    _ => return Err(format!("Rust type {name}")),
                },
            }));
        }
        if let Some(array) = ty.get("array")
            && (!input || depth == 0)
        {
            let len = array["len"].as_str().ok_or("missing Rust array length")?;
            let count = if let Ok(n) = len.parse::<usize>() {
                ArrayLength::Fixed(n)
            } else {
                ArrayLength::Parameter(consts.iter().position(|p| p == len).ok_or("unsupported Rust array length")?)
            };
            let element = nested(&array["type"], input)?;
            if matches!(&element,Self::Scalar(t) if t.element().is_some()) {
                return Ok(Self::Array(Box::new(element), count));
            }
            return Err("unsupported Rust array element".into());
        }
        if let Some(reference) = ty.get("borrowed_ref") {
            if input && depth == 0 && reference["is_mutable"] == false
                && reference["lifetime"] == "'static" && reference["type"]["primitive"] == "str"
            {
                return Ok(Self::StaticStr);
            }
            if reference["is_mutable"] == false
                && (!input || depth == 0 && reference["lifetime"] != "'static")
                && let Some(view) = text::OsView::from_path(
                    &text::path(doc, &reference["type"]["resolved_path"]).join("::"),
                )
            {
                return Ok(Self::OsView(view));
            }
            if !input
                && reference["is_mutable"] == false
                && let Some(i) = reference["type"]["airr_type_slot"].as_u64()
            {
                return Ok(Self::Cloned(Box::new(Self::Slot(i as usize))));
            }
            if !input
                && depth > 0
                && reference["is_mutable"] == false
                && reference["type"]["primitive"] == "str"
            {
                return Ok(Self::OwnedStrView);
            }
            if !input
                && reference["is_mutable"] == false
                && reference["type"]["slice"]["primitive"] == "u8"
            {
                return Ok(Self::ByteView);
            }
            if !input
                && reference["is_mutable"] == false
                && let Some(el) = reference["type"].get("slice")
            {
                let t = nested(el, false)?;
                if matches!(t, Self::String | Self::Slot(_))
                    || matches!(&t, Self::Scalar(ty) if ty.element().is_some())
                {
                    return Ok(Self::SliceSnapshot(Box::new(t)));
                }
                return Err("unsupported native slice element representation".into());
            }
            if input
                && depth == 0
                && reference["lifetime"] != "'static"
                && reference["type"].get("dyn_trait").is_some()
            {
                let writable = reference["is_mutable"]
                    .as_bool()
                    .ok_or("missing Rust reference permissions")?;
                if let Some(tr) = RustTrait::read(doc, reference, writable) {
                    return Ok(if writable {
                        Self::MutDynTrait(tr)
                    } else {
                        Self::DynTrait(tr)
                    });
                }
            }
            if input && depth == 0 && reference["lifetime"] != "'static" {
                let inner = &reference["type"];
                if let Some(element) = inner.get("slice")
                    && let Ok(t @ Self::Scalar(_)) =
                        nested(element, true)
                    && matches!(&t, Self::Scalar(ty) if ty.element().is_some())
                {
                    let slice = Self::Slice(Box::new(t));
                    return Ok(if reference["is_mutable"] == true {
                        Self::Mutable(Box::new(slice))
                    } else {
                        slice
                    });
                }
                if reference["is_mutable"] == true
                    && let Ok(
                        t @ (Self::Scalar(_)
                        | Self::Slot(_)
                        | Self::Parameter
                        | Self::OrderedParameter
                        | Self::Object(_)
                        | Self::Opaque(_)
                        | Self::Generic(..)
                        | Self::Collection(..)
                        | Self::String),
                    ) = nested(inner, false)
                {
                    if matches!(t, Self::Generic(crate::value::NativeGeneric::SendError, _)) {
                        return Err("writable SendError requires field writeback".into());
                    }
                    return Ok(Self::Mutable(Box::new(t)));
                }
            }
            if depth == 0
                && input
                && reference["is_mutable"] == false
                && reference["lifetime"] != "'static"
            {
                if reference["type"]["primitive"] == "str" {
                    return Ok(Self::Str);
                }
                if let Some(id) = reference["type"]["slice"]["resolved_path"]["id"].as_u64()
                    && doc["paths"][id.to_string()]["path"]
                        == serde_json::json!(["alloc", "string", "String"])
                {
                    return Ok(Self::StringSlice);
                }
                if let Ok(
                    t @ (Self::Scalar(_)
                    | Self::Option(_)
                    | Self::String
                    | Self::Object(_)
                    | Self::Opaque(_)
                    | Self::Slot(_)
                    | Self::Generic(..)
                    | Self::Collection(..)
                    | Self::Result(..)
                    | Self::Parameter
                    | Self::OrderedParameter),
                ) = nested(&reference["type"], true)
                {
                    if matches!(t, Self::Option(_) | Self::Result(..)) && t.needs_storage() {
                        return Err("nested native storage cannot be borrowed directly".into());
                    }
                    if matches!(t, Self::Generic(crate::value::NativeGeneric::SendError, _)) {
                        return Err("borrowed SendError requires a native tuple view".into());
                    }
                    return Ok(Self::Shared(Box::new(t)));
                }
            }
            return Err(format!("Rust borrow {reference}"));
        }
        if let Some(id) = ty["resolved_path"]["id"].as_u64() {
            if let Some(record) = records.get(&id)
                && record.opaque_path().is_some()
            {
                return Ok(Self::Opaque(record.clone()));
            }
            let key = id.to_string();
            let path = &doc["paths"][&key]["path"];
            let resolved = &ty["resolved_path"];
            let origin = text::path(doc, resolved).join("::");
            if crate::value::RustObject::lookup(&origin) == Some(crate::value::RustObject::Chars) {
                return Ok(Self::Object(crate::value::RustObject::Chars));
            }
            if resolved["args"].is_null()
                && let Some(kind) = crate::value::RustObject::lookup(&origin)
            {
                return Ok(Self::Object(kind));
            }
            if origin == "core::io::error::Result"
                && let Some([item]) = resolved["args"]["angle_bracketed"]["args"]
                    .as_array()
                    .map(Vec::as_slice)
            {
                return Ok(Self::Result(
                    Box::new(nested(&item["type"], input)?),
                    Box::new(Self::Object(crate::value::RustObject::IoError)),
                ));
            }
            if let Some(kind) = crate::value::NativeGeneric::lookup(&origin) {
                let args = resolved["args"]["angle_bracketed"]["args"]
                    .as_array()
                    .ok_or("missing native type argument")?;
                let (item, extra) = args.split_first().ok_or("missing native type argument")?;
                for arg in extra {
                    if arg["type"]["airr_storage_default"] != true
                        && text::path(doc, &arg["type"]["resolved_path"]).join("::")
                            != "alloc::alloc::Global"
                    {
                        return Err("unsupported native allocator".into());
                    }
                }
                return Ok(Self::Generic(
                    kind,
                    Box::new(nested(&item["type"], input)?),
                ));
            }
            if let Some(kind) = Container::from_path(&origin) {
                let args = resolved["args"]["angle_bracketed"]["args"]
                    .as_array()
                    .and_then(|args| args.get(..kind.arity()))
                    .ok_or("missing native collection type arguments")?;
                let data = args
                    .iter()
                    .map(|arg| nested(&arg["type"], input))
                    .collect::<Result<Vec<_>, _>>()?;
                // Callers of ordinary Cargo libraries may name a custom allocator or hasher.
                let extra = resolved["args"]["angle_bracketed"]["args"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .skip(kind.arity());
                for arg in extra {
                    let t = &arg["type"];
                    let default = matches!(
                        text::path(doc, &t["resolved_path"]).join("::").as_str(),
                        "alloc::alloc::Global"
                            | "std::hash::random::RandomState"
                            | "std::hash::RandomState"
                    );
                    if !default && t["airr_storage_default"] != true {
                        return Err("unsupported native allocator or hasher".into());
                    }
                }
                if !data.iter().all(|t| kind.supports_element(t, true)) {
                    return Err("unsupported native collection element representation".into());
                }
                return Ok(Self::Collection(kind, data));
            }
            if path == &serde_json::json!(["alloc", "string", "String"]) {
                return Ok(Self::String);
            }
            if path == &serde_json::json!(["core", "option", "Option"])
                && let Some([item]) = ty["resolved_path"]["args"]["angle_bracketed"]["args"]
                    .as_array()
                    .map(Vec::as_slice)
            {
                return Ok(Self::Option(Box::new(nested(&item["type"], input)?)));
            }
            if path == &serde_json::json!(["core", "result", "Result"]) {
                let args = ty["resolved_path"]["args"]["angle_bracketed"]["args"].as_array();
                if let Some([ok, err]) = args.map(Vec::as_slice) {
                    return Ok(Self::Result(
                        Box::new(nested(&ok["type"], input)?),
                        Box::new(nested(&err["type"], input)?),
                    ));
                }
            }
            let alias = &doc["index"][&key]["inner"]["type_alias"];
            if alias["generics"]["params"]
                .as_array()
                .is_some_and(Vec::is_empty)
            {
                return nested(&alias["type"], input);
            }
        }
        if let Some(fields) = ty["tuple"].as_array() {
            if fields.is_empty() {
                return Ok(Self::Scalar(Ty::Null));
            }
            {
                return Ok(Self::Tuple(
                    fields
                        .iter()
                        .map(|t| nested(t, input))
                        .collect::<Result<_, _>>()?,
                ));
            }
        }
        Err(format!("Rust type {ty}"))
    }
}

impl Signature {
    pub(crate) fn concrete(inputs: Vec<(String, RustType)>, output: RustType) -> Self {
        Self {
            callable: None,
            const_usizes: Vec::new(),
            slots: 0,
            explicit_type: false,
            returns_receiver: false,
            receivers: None,
            inputs,
            output,
            borrowed_carriers: vec![],
            is_async: false,
            lifetime_bounds: false,
        }
    }

    pub(crate) fn bind_consts(&self, values: &[usize]) -> Self {
        fn bind(ty: &mut RustType, values: &[usize]) {
            use RustType::*;
            match ty {
                Array(_, len) => {
                    if let ArrayLength::Parameter(slot) = *len {
                        *len = ArrayLength::Fixed(values[slot]);
                    }
                }
                Tuple(items) | Collection(_, items) => {
                    for item in items {
                        bind(item, values);
                    }
                }
                Result(ok, err) => {
                    bind(ok, values);
                    bind(err, values);
                }
                Option(item)
                | Generic(_, item)
                | Shared(item)
                | Mutable(item)
                | Slice(item)
                | SliceSnapshot(item)
                | Cloned(item) => bind(item, values),
                _ => {}
            }
        }
        let mut result = self.clone();
        for (_, input) in &mut result.inputs {
            bind(input, values);
        }
        bind(&mut result.output, values);
        result.const_usizes.clear();
        result
    }

    pub(crate) fn collects_vec(&self) -> bool {
        matches!(&self.output,RustType::Collection(Container::Vec,args) if matches!(args.as_slice(),[RustType::IteratorItem]))
    }
    pub(crate) fn bind_text(&self, types: &[Ty]) -> Option<Self> {
        let mut result = None;
        for (i, ((_, input), ty)) in self.inputs.iter().zip(types).enumerate() {
            if let RustType::TextArgument(bound) = input
                && let Some(kind) = bound.argument(ty)
            {
                result.get_or_insert_with(|| self.clone()).inputs[i].1 = kind;
            }
        }
        result
    }

    pub(crate) fn has_writebacks(&self) -> bool {
        self.inputs.iter().any(|(_, t)| t.writable())
    }

    pub(crate) fn parameter(&self) -> Option<(usize, bool, bool)> {
        self.inputs.iter().enumerate().find_map(|(i, (_, t))| {
            let t = if let RustType::Shared(inner) | RustType::Mutable(inner) = t {
                inner.as_ref()
            } else {
                t
            };
            let (t, option) = if let RustType::Option(inner) = t {
                (inner.as_ref(), true)
            } else {
                (t, false)
            };
            match t {
                RustType::Parameter | RustType::OrderedParameter => {
                    Some((i, option, matches!(t, RustType::OrderedParameter)))
                }
                _ => None,
            }
        })
    }

    pub(crate) fn bind(&self, item: &Ty) -> Self {
        self.bind_native(&RustType::data_type(item))
    }

    pub(crate) fn bind_native(&self, item: &RustType) -> Self {
        fn bind_type(t: &RustType, item: &RustType) -> RustType {
            match t {
                RustType::Parameter | RustType::OrderedParameter => item.clone(),
                RustType::Generic(k, t) => RustType::Generic(*k, Box::new(bind_type(t, item))),
                RustType::Option(t) => RustType::Option(Box::new(bind_type(t, item))),
                RustType::Shared(t) => RustType::Shared(Box::new(bind_type(t, item))),
                RustType::Mutable(t) => RustType::Mutable(Box::new(bind_type(t, item))),
                RustType::Tuple(fields) => {
                    RustType::Tuple(fields.iter().map(|t| bind_type(t, item)).collect())
                }
                RustType::Result(ok, err) => RustType::Result(
                    Box::new(bind_type(ok, item)),
                    Box::new(bind_type(err, item)),
                ),
                t => t.clone(),
            }
        }
        Self {
            callable: self.callable.clone(),
            is_async: self.is_async,
            lifetime_bounds: self.lifetime_bounds,
            const_usizes: self.const_usizes.clone(),
            slots: self.slots,
            explicit_type: self.explicit_type,
            returns_receiver: self.returns_receiver,
            receivers: self.receivers.clone(),
            borrowed_carriers: self.borrowed_carriers.clone(),
            inputs: self
                .inputs
                .iter()
                .map(|(n, t)| (n.clone(), bind_type(t, item)))
                .collect(),
            output: bind_type(&self.output, item),
        }
    }
}

#[cfg(feature = "compiler")]
pub(super) fn constant(doc: &Json, ty: &Json) -> Result<Signature, String> {
    let r = &ty["borrowed_ref"];
    if r["is_mutable"] == false && r["type"]["primitive"] == "str" {
        return Ok(Signature::concrete(vec![], RustType::StaticStr));
    }
    let t = RustType::read(doc, ty, false, 0, None)?;
    if !matches!(t, RustType::Scalar(_)) {
        return Err("unsupported Rust constant type".into());
    }
    Ok(Signature::concrete(vec![], t))
}

#[cfg(feature = "compiler")]
pub(super) fn target_features(item: &Json) -> Option<String> {
    if item["inner"]["function"]["header"]["is_unsafe"] == true {
        return None;
    }
    let required = item["attrs"]
        .as_array()?
        .iter()
        .filter_map(|attr| attr["target_feature"]["enable"].as_array())
        .flatten()
        .filter_map(Json::as_str)
        .collect::<Vec<_>>();
    (!required.is_empty()).then(|| {
        format!(
            "call through unsafe rust or a Rust adapter that guarantees #[target_feature(enable = \"{}\")]",
            required.join(",")
        )
    })
}

#[cfg(feature = "compiler")]
pub(super) fn signature(
    doc: &Json,
    function: &Json,
    parent: &[Json],
    generic_types: bool,
) -> Result<Signature, String> {
    let specialization = generic_types
        .then(|| text::specialize(doc, function))
        .flatten();
    read_signature(
        doc,
        specialization.as_ref().unwrap_or(function),
        parent,
        generic_types,
        &BTreeMap::new(),
    )
}

#[cfg(feature = "compiler")]
fn record_use<'a, 'r>(
    ty: &'a Json,
    records: &'r BTreeMap<u64, RecordType>,
) -> Option<(&'r RecordType, &'a str)> {
    let path = &ty["resolved_path"];
    let record = records.get(&path["id"].as_u64()?)?;
    let [arg] = path["args"]["angle_bracketed"]["args"]
        .as_array()?
        .as_slice()
    else {
        return None;
    };
    Some((record, arg["lifetime"].as_str()?))
}

#[cfg(feature = "compiler")]
fn read_signature(
    doc: &Json,
    function: &Json,
    parent: &[Json],
    generic_types: bool,
    records: &BTreeMap<u64, RecordType>,
) -> Result<Signature, String> {
    let header = &function["header"];
    if header["is_unsafe"] != false {
        return Err("unsafe fn requires unsafe rust or a Rust adapter".into());
    }
    if header["abi"] != "Rust" || function["sig"]["is_c_variadic"] != false {
        return Err("external or variadic fn".into());
    }
    if parent.is_empty()
        && header["is_async"] == false
        && let Some(sig) = callbacks::signature(doc, function)
    {
        return Ok(sig);
    }
    let generics = &function["generics"];
    let mut outlives = Vec::new();
    let mut record_bounds = |long: &Json, bounds: &Json| -> Result<(), String> {
        let long = long.as_str().ok_or("missing Rust lifetime")?;
        for short in bounds.as_array().ok_or("missing Rust lifetime bounds")? {
            let short = short.as_str().ok_or("invalid Rust lifetime bound")?;
            if short == "'static" {
                return Err("a parameter constrained to 'static requires a static input".into());
            }
            outlives.push((long.to_owned(), short.to_owned()));
        }
        Ok(())
    };
    for p in generics["where_predicates"]
        .as_array()
        .ok_or("missing Rust where predicates")?
    {
        if let Some(pred) = p.get("lifetime_predicate") {
            record_bounds(&pred["lifetime"], &pred["outlives"])?;
        } else if !(p["bound_predicate"]["bounds"]
            .as_array()
            .is_some_and(Vec::is_empty)
            && p["bound_predicate"]["generic_params"]
                .as_array()
                .is_some_and(Vec::is_empty))
        {
            return Err(format!("generic signature {generics}"));
        }
    }
    let mut parameter = None;
    let mut const_usizes = Vec::new();
    for p in parent.iter().chain(
        generics["params"]
            .as_array()
            .ok_or("missing Rust generic parameters")?,
    ) {
        if let Some(lifetime) = p["kind"].get("lifetime") {
            record_bounds(&p["name"], &lifetime["outlives"])?;
            continue;
        }
        if let Some(decl) = p["kind"].get("const") {
            if !parent.is_empty() || decl["type"]["primitive"] != "usize" || parameter.is_some() {
                return Err("unsupported Rust const generic signature".into());
            }
            const_usizes.push(p["name"].as_str().ok_or("missing Rust const parameter name")?.to_owned());
            continue;
        }
        let bounds = p["kind"]["type"]["bounds"].as_array();
        let ordered = bounds.is_some_and(|b| {
            matches!(b.as_slice(), [t] if matches!(t["trait_bound"]["modifier"].as_str(), Some("none" | "maybe_const"))
            && t["trait_bound"]["generic_params"].as_array().is_some_and(Vec::is_empty) &&
            t["trait_bound"]["trait"]["id"].as_u64().is_some_and(|id|
                doc["paths"][id.to_string()]["path"] == serde_json::json!(["core","cmp","Ord"])))
        });
        let maybe_sized = bounds.is_some_and(|b| {
            matches!(b.as_slice(), [bound] if
            bound["trait_bound"]["modifier"] == "maybe" &&
            text::path(doc,&bound["trait_bound"]["trait"]).join("::") == "core::marker::Sized")
        });
        if generic_types
            && const_usizes.is_empty()
            && parameter.is_none()
            && (ordered || maybe_sized || bounds.is_some_and(Vec::is_empty))
        {
            parameter = Some((
                p["name"]
                    .as_str()
                    .ok_or("missing Rust type parameter name")?,
                ordered,
            ));
        } else {
            return Err(format!("generic signature {p}"));
        }
    }
    let sig = &function["sig"];
    let mut inputs = Vec::new();
    for arg in sig["inputs"]
        .as_array()
        .ok_or("missing Rust parameter list")?
    {
        let name = arg[0].as_str().ok_or("missing Rust parameter name")?;
        let ty = &arg[1];
        let reference = &ty["borrowed_ref"];
        let input = if let Some((record, lifetime)) = record_use(ty, records) {
            if lifetime == "'static" {
                return Err("a static record requires a static input".into());
            }
            RustType::StrRecord(record.clone(), vec![])
        } else if reference["is_mutable"] == false
            && reference["lifetime"] != "'static"
            && let Some((record, lifetime)) = record_use(&reference["type"], records)
        {
            if lifetime == "'static" {
                return Err("a static record requires a static input".into());
            }
            RustType::Shared(Box::new(RustType::StrRecord(record.clone(), vec![])))
        } else {
            RustType::read_with_consts(doc, ty, true, 0, parameter, &const_usizes, records)?
        };
        inputs.push((name.into(), input));
    }
    let str_result = sig["output"]
        .get("borrowed_ref")
        .filter(|view| view["is_mutable"] == false && view["type"]["primitive"] == "str");
    let record_result = record_use(&sig["output"], records);
    let mut borrowed_carriers = Vec::new();
    let output = if str_result.is_some_and(|view| view["lifetime"] == "'static") {
        RustType::StaticStr
    } else if str_result.is_some() && inputs.iter().any(|(_,t)| matches!(t,RustType::Shared(inner) if matches!(**inner,RustType::Object(crate::value::RustObject::Chars)))) {
        RustType::OwnedStrView
    } else if let Some((record, "'static")) = record_result {
        RustType::StrRecord(record.clone(), vec![])
    } else if str_result.is_some() || record_result.is_some() {
        let lifetime = record_result
            .map(|(_, l)| l)
            .or_else(|| str_result.and_then(|view| view["lifetime"].as_str()))
            .filter(|&l| l != "'_");
        let mut candidates: std::collections::HashSet<_> = lifetime.into_iter().collect();
        loop {
            let before = candidates.len();
            for (long, short) in &outlives {
                if candidates.contains(short.as_str()) {
                    candidates.insert(long.as_str());
                }
            }
            if candidates.len() == before {
                break;
            }
        }
        let sources: Vec<_> = sig["inputs"]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .filter(|(_, arg)| {
                let ty = &arg[1];
                let reference = &ty["borrowed_ref"];
                let inner =
                    record_use(ty, records).or_else(|| record_use(&reference["type"], records));
                (!reference.is_null() || inner.is_some()) && (lifetime.is_none()
                    || inner.is_some_and(|(_, l)| candidates.contains(l))
                    || reference["lifetime"]
                        .as_str()
                        .is_some_and(|l| candidates.contains(l)))
            })
            .map(|(i, _)| i)
            .collect();
        if record_result.is_some() {
            for &i in &sources {
                let reference = &sig["inputs"][i][1]["borrowed_ref"];
                if record_use(&reference["type"], records).is_some()
                    && (lifetime.is_none()
                        || reference["lifetime"]
                            .as_str()
                            .is_some_and(|l| candidates.contains(l)))
                {
                    borrowed_carriers.push(i);
                }
            }
        }
        if sources.is_empty()
            || !sources
                .iter()
                .all(|&i| inputs[i].1.string_source() || inputs[i].1.record().is_some())
        {
            return Err(
                "borrowed result requires identifiable string or record input lifetimes".into(),
            );
        }
        match record_result {
            Some((record, _)) => RustType::StrRecord(record.clone(), sources),
            None => RustType::BorrowedStr(sources),
        }
    } else if sig["output"].is_null() {
        RustType::Scalar(Ty::Null)
    } else {
        RustType::read_with_consts(doc, &sig["output"], false, 0, parameter, &const_usizes, records)?
    };
    let is_async = header["is_async"] == true;
    if is_async
        && (inputs
            .iter()
            .any(|(_, t)| !matches!(t, RustType::Scalar(_) | RustType::String | RustType::Str))
            || output.is_str_view()
            || output.record().is_some())
    {
        return Err(
            "async fn currently requires scalar, String or &str parameters and an owned result"
                .into(),
        );
    }
    let mut sig = Signature {
        callable: None,
        const_usizes,
        slots: 0,
        explicit_type: false,
        returns_receiver: false,
        receivers: None,
        inputs,
        output,
        borrowed_carriers,
        is_async,
        lifetime_bounds: !outlives.is_empty(),
    };
    if sig.has_writebacks() && (sig.output.is_str_view() || sig.output.record().is_some()) {
        return Err("writable trait calls currently require an owned result".into());
    }
    if parameter.is_some() && sig.parameter().is_none() {
        if parent.is_empty() && generic_types && parameter.is_some_and(|(_, ordered)| !ordered) {
            sig.explicit_type = true;
        } else {
            return Err("generic type cannot be inferred from a supported input".into());
        }
    }
    Ok(sig)
}

// Import only records we can construct and pass by value without running user
// code or losing any state. Use the public export path, including reexports.
#[cfg(feature = "compiler")]
fn str_record(doc: &Json, item: &Json, path: &str) -> Option<RecordType> {
    let data = item["inner"].get("struct")?;
    let plain = &data["kind"]["plain"];
    let generics = &data["generics"];
    let [lifetime] = generics["params"].as_array()?.as_slice() else {
        return None;
    };
    let [field] = plain["fields"].as_array()?.as_slice() else {
        return None;
    };
    let field = &doc["index"][field.to_string()];
    let reference = &field["inner"]["struct_field"]["borrowed_ref"];
    if plain["has_stripped_fields"] != false
        || !generics["where_predicates"].as_array()?.is_empty()
        || !lifetime["kind"]["lifetime"]["outlives"]
            .as_array()?
            .is_empty()
        || field["visibility"] != "public"
        || reference["lifetime"] != lifetime["name"]
        || reference["is_mutable"] != false
        || reference["type"]["primitive"] != "str"
        || item["attrs"]
            .as_array()?
            .iter()
            .any(|a| a == "non_exhaustive")
        || data["impls"].as_array()?.iter().any(|id| {
            let tr = &doc["index"][id.to_string()]["inner"]["impl"]["trait"];
            tr["id"].as_u64().is_some_and(|id| {
                doc["paths"][id.to_string()]["path"]
                    == serde_json::json!(["core", "ops", "drop", "Drop"])
            })
        })
    {
        return None;
    }
    let name = field["name"].as_str()?;
    Some(RecordType::rust_str_record(
        path,
        item["name"].as_str()?,
        name.trim_start_matches("r#"),
    ))
}

#[cfg(feature = "compiler")]
#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct Exports {
    pub functions: Vec<RustFunction>,
    pub types: BTreeMap<String, RecordType>,
}

#[cfg(feature = "compiler")]
pub(super) fn exports(
    doc: &Json,
    prefix_path: &str,
    target: &str,
) -> Result<Exports, String> {
    let root = doc["root"]
        .as_u64()
        .ok_or("unsupported rustdoc JSON root")?
        .to_string();
    let index = &doc["index"];
    let mut public = BTreeMap::new();
    let mut modules = vec![(root.clone(), String::new(), vec![root])];
    while let Some((module, prefix, parents)) = modules.pop() {
        let items = index[&module]["inner"]["module"]["items"]
            .as_array()
            .ok_or("unsupported rustdoc JSON module")?;
        for id in items {
            let mut item = &index[id.to_string()];
            if item["visibility"] != "public" {
                continue;
            }
            let name = if let Some(import) = item["inner"].get("use") {
                if import["is_glob"] != false {
                    continue;
                }
                item = &index[import["id"].to_string()];
                import["name"].as_str()
            } else {
                item["name"].as_str()
            };
            let Some(name) = name else { continue };
            let name = name.strip_prefix("r#").unwrap_or(name);
            let full = format!("{prefix}{name}");
            if item["inner"].get("module").is_some() {
                let key = item["id"].to_string();
                if !parents.contains(&key) {
                    let mut ancestors = parents.clone();
                    ancestors.push(key.clone());
                    modules.push((key, format!("{full}::"), ancestors));
                }
                continue;
            }
            if ["function", "struct", "enum"].iter().any(|key| item["inner"].get(*key).is_some()) {
                public.entry(full).or_insert_with(Vec::new).push(item);
            }
        }
    }
    let rust_path = |full: &str| {
        format!(
            "{prefix_path}::{}",
            full.split("::")
                .map(|p| format!("r#{p}"))
                .collect::<Vec<_>>()
                .join("::")
        )
    };
    let mut records = BTreeMap::new();
    for (name, items) in &public {
        for &item in items {
            let path = rust_path(name);
            let record = str_record(doc, item, &path).or_else(|| {
                let data = item["inner"].get("struct").or_else(|| item["inner"].get("enum"))?;
                let params = data["generics"]["params"].as_array()?;
                let name = item["name"].as_str()?;
                params.is_empty().then(|| RecordType::opaque(&path, name))
            });
            if let Some(record) = record {
                records
                    .entry(item["id"].as_u64().unwrap())
                    .or_insert(record);
            }
        }
    }
    let mut functions = Vec::new();
    let mut types = BTreeMap::new();
    for (full, items) in public {
        let native = items.iter().find(|i| i["inner"].get("function").is_some());
        let record = items.iter().find_map(|i| records.get(&i["id"].as_u64()?));
        let (constructor, signature) = if let Some(item) = native {
            let signature = match target_features(item) {
                Some(why) => Err(why),
                None => read_signature(doc, &item["inner"]["function"], &[], false, &records),
            };
            (false, signature)
        } else if let Some(record) = record {
            if record.opaque_path().is_some() {
                types.insert(full, record.clone());
                continue;
            }
            (
                true,
                Ok(Signature::concrete(
                    vec![(record.0.fields[0].name.clone(), RustType::Str)],
                    RustType::StrRecord(record.clone(), vec![0]),
                )),
            )
        } else {
            continue;
        };
        functions.push(RustFunction {
            constant: false,
            mapping: None,
            thread: None,
            callback: None,
            constructor,
            retain_str_inputs: false,
            body: None,
            body_span: None,
            name: full.clone(),
            path: rust_path(&full),
            display: format!("{target}::{full}"),
            signature,
            effects: if constructor {
                Effects::PURE_NO_ALLOC_NO_PANIC.into()
            } else {
                Default::default()
            },
        });
    }
    Ok(Exports { functions, types })
}
