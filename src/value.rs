mod format;
#[cfg(feature = "frontend")]
pub(crate) use format::LimitedText;
pub use format::{FormatPiece, FormatPlan, FormatSpec, PrintMacro};
mod hash;
mod proof;
pub use proof::{GoalOp, ProofOp};
mod scalars;
pub use scalars::{BigOp, CharOp, NatOp, NatResult, Pattern, RegexOp, UnicodeScalar, WideBits};
mod streams;
mod tensor;
pub use tensor::{
    CaptureNode, CapturePlan, CuteSignature, Fold, ParallelPlan, ParallelStep, Product, Reduction, SimtDomain, SimtSignature, TensorBackend,
    TensorKind, TensorNode, TensorOp, TensorPartition, TensorProgram, TileBins, TileFn, TileIndices, TileInput, TileNode,
    TileProgram, TileSignature, TileViews,
};
pub use hash::{HashOp, HashType};
#[cfg(feature = "compiler")]
use pliron::{
    combine::Parser,
    context::Context,
    derive::{format, pliron_attr},
    parsable::{Parsable, ParseResult, StateStream},
    printable::{Printable, State},
};
use std::{
    fmt,
    hash::{Hash, Hasher},
    sync::Arc,
};
pub use streams::{
    CloneOp, IoOp, OwnerAction, RegionStep, RegionWrite, RegionWrites, Stream, ThreadOp,
};

mod native;
pub use native::{MarkerKind, NativeGeneric, RustNumber, RustObject, native_type_argument};

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Element {
    RustNumber(RustNumber),
    U8,
    Char,
    I64,
    Usize,
    F64,
    Bool,
    String,
    Struct(RecordType),
    Enum(EnumType),
}

impl fmt::Debug for Element {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.ty(), f)
    }
}

impl Element {
    pub fn ty(&self) -> Ty {
        match self {
            Self::RustNumber(n) => Ty::RustNumber(*n),
            Self::U8 => Ty::U8,
            Self::Char => Ty::Char,
            Self::I64 => Ty::I64,
            Self::Usize => Ty::Usize,
            Self::F64 => Ty::F64,
            Self::Bool => Ty::Bool,
            Self::String => Ty::String,
            Self::Struct(s) => Ty::Struct(s.clone()),
            Self::Enum(e) => Ty::Enum(e.clone()),
        }
    }

    pub fn is_aggregate(&self) -> bool {
        matches!(self, Self::Struct(_) | Self::Enum(_))
    }

    pub fn uses_heap(&self) -> bool {
        matches!(self, Self::String) || self.is_aggregate()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NativeType {
    Tensor(TensorKind),
    Opaque(usize),
    Arena(usize),
    JoinHandle,
    Regex,
    BigInt,
    Boxed,
    Ref,
    HashMap,
    HashSet,
    Scalar(&'static Ty),
    Stream(Stream),
    Null,
    Vector,
    ByteView,
}

impl NativeType {
    pub fn named(name: &str) -> Option<Self> {
        Some(match name {
            "JoinHandle" => Self::JoinHandle,
            "u8" => Self::Scalar(&Ty::U8),
            "char" => Self::Scalar(&Ty::Char),
            "ByteView" => Self::ByteView,
            "File" => Self::Stream(Stream::File),
            "Box" => Self::Boxed,
            "Regex" => Self::Regex,
            "BigInt" => Self::BigInt,
            "Tensor" => Self::Tensor(TensorKind::Value),
            "TensorSpec" => Self::Tensor(TensorKind::Spec),
            "TileView" => Self::Tensor(TensorKind::View),
            "HashMap" => Self::HashMap,
            "HashSet" => Self::HashSet,
            "Ref" => Self::Ref,
            "Stdin" => Self::Stream(Stream::Stdin),
            "Stdout" => Self::Stream(Stream::Stdout),
            "Stderr" => Self::Stream(Stream::Stderr),
            "usize" => Self::Scalar(&Ty::Usize),
            "i8" => Self::Scalar(&Ty::RustNumber(RustNumber::I8)),
            "i16" => Self::Scalar(&Ty::RustNumber(RustNumber::I16)),
            "i32" => Self::Scalar(&Ty::RustNumber(RustNumber::I32)),
            "i128" => Self::Scalar(&Ty::RustNumber(RustNumber::I128)),
            "isize" => Self::Scalar(&Ty::RustNumber(RustNumber::Isize)),
            "u16" => Self::Scalar(&Ty::RustNumber(RustNumber::U16)),
            "u32" => Self::Scalar(&Ty::RustNumber(RustNumber::U32)),
            "u64" => Self::Scalar(&Ty::RustNumber(RustNumber::U64)),
            "u128" => Self::Scalar(&Ty::RustNumber(RustNumber::U128)),
            "f32" => Self::Scalar(&Ty::RustNumber(RustNumber::F32)),
            "BF16" => Self::Scalar(&tensor::BF16),
            "FP16" => Self::Scalar(&tensor::FP16),
            "i64" => Self::Scalar(&Ty::I64),
            "f64" => Self::Scalar(&Ty::F64),
            "bool" => Self::Scalar(&Ty::Bool),
            "String" => Self::Scalar(&Ty::String),
            "Null" | "Unit" => Self::Null,
            "Vec" => Self::Vector,
            _ => return None,
        })
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Ty {
    RustObject(RustObject),
    RustNumber(RustNumber),
    Future(FutureType),
    Regex,
    BigInt,
    Nat,
    Hash(HashType),
    Errors(ErrorSet),
    Stream(Stream),
    ByteView,
    U8,
    Char,
    I64,
    Usize,
    F64,
    Bool,
    String,
    Null,
    Type,
    Vector(Element),
    Struct(RecordType),
    Enum(EnumType),
    Infer(usize),
    InferredVector(usize),
    Closure(ClosureType),
}

#[cfg_attr(feature = "compiler", format("`[` vec($0, CharSpace(`,`)) `]`"))]
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct ErrorSet(pub Vec<String>);

/// Different async functions return different opaque Rust future types.
#[cfg_attr(
    feature = "compiler",
    format("`(` $producer `,` $output `,` $errors `,` $declared_panic `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct FutureSignature {
    pub producer: String,
    pub output: Ty,
    pub errors: ErrorSet,
    pub declared_panic: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct FutureType(pub Arc<FutureSignature>);

#[cfg(feature = "compiler")]
impl Printable for FutureType {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&*self.0, ctx, state, f)
    }
}

#[cfg(feature = "compiler")]
impl Parsable for FutureType {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        FutureSignature::parser(())
            .map(|s| Self(Arc::new(s)))
            .parse_stream(input)
            .into()
    }
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $index `,` `[` vec($inputs, CharSpace(`,`)) `]` `,` $output `,` $errors `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct FunctionCall {
    pub index: usize,
    pub inputs: Vec<Ty>,
    pub output: Ty,
    pub errors: ErrorSet,
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Field {
    pub name: String,
    pub ty: Ty,
}

// The module identity distinguishes two declarations with the same spelling.
// Keeping the layout on the type lets the IR verifier check field operations.
#[cfg_attr(
    feature = "compiler",
    format(
        "`(` $module `,` $name `,` `[` vec($arguments, CharSpace(`,`)) `]` `,` `[` vec($fields, CharSpace(`,`)) `]` `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Layout {
    #[serde(default)]
    pub arguments: Vec<Ty>,
    pub module: String,
    pub name: String,
    pub fields: Vec<Field>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RecordType(pub Arc<Layout>);

impl RecordType {
    // The slice cursor can be reduced to just its index when reads have
    // been forwarded to the vector owner. Its layout then varies per use.
    pub(crate) fn is_slice_iter(&self) -> bool {
        self.0.module == "std/src/slice.airr" && self.0.name == "Iter"
    }

    // Keep the nominal type when all payloads have a concrete host layout.
    // The checker tracks the source of a Ref separately from its payload.
    pub(crate) fn named_layout(&self) -> bool {
        fn plain(ty: &Ty) -> bool {
            match ty {
                Ty::I64 | Ty::Usize | Ty::U8 | Ty::RustNumber(_) | Ty::Char | Ty::F64
                | Ty::Bool | Ty::Null | Ty::String => true,
                Ty::Vector(e) => plain(&e.ty()),
                Ty::Struct(s) if s.is_borrow() => plain(&s.0.arguments[0]),
                Ty::Struct(s) if s.is_tuple() || s.is_array() => s.0.fields.iter().all(|f| plain(&f.ty)),
                Ty::Struct(s) => s.named_layout(),
                Ty::Enum(e) => e.0.variants.iter().flat_map(|v| &v.fields).all(plain),
                _ => false,
            }
        }
        !self.0.module.starts_with('<')
            && !self.is_array()
            && !self.is_slice_iter()
            && self.marker_kind().is_none()
            && self.0.fields.iter().all(|f| plain(&f.ty))
    }

    /// Only the defining crate constructs these values. No fields are projected
    /// into AirR and re-exports share the same public Rust path.
    pub fn opaque(path: &str, name: &str) -> Self {
        Self(Arc::new(Layout {
            module: format!("<opaque>:{path}"),
            name: name.into(),
            arguments: vec![],
            fields: vec![],
        }))
    }

    pub fn opaque_path(&self) -> Option<&str> {
        self.0.module.strip_prefix("<opaque>:")
    }

    /// The public Rust path also distinguishes records of the same name in different crates.
    pub fn rust_str_record(path: &str, name: &str, field: &str) -> Self {
        Self(Arc::new(Layout {
            module: format!("<rust>:{path}"),
            name: name.into(),
            arguments: vec![],
            fields: vec![Field {
                name: field.into(),
                ty: Ty::String,
            }],
        }))
    }

    pub fn rust_path(&self) -> Option<&str> {
        self.0.module.strip_prefix("<rust>:")
    }

    pub fn join_handle(value: Ty, errors: ErrorSet) -> Self {
        Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: "JoinHandle".into(),
            arguments: vec![value, Ty::Errors(errors)],
            fields: vec![Field {
                name: "#owner".into(),
                ty: Ty::I64,
            }],
        }))
    }

    pub fn native_join_handle(value: Ty, errors: ErrorSet) -> Self {
        Self(Arc::new(Layout {
            module: "<builtin>".into(), name: "RustJoinHandle".into(),
            arguments: vec![value, Ty::Errors(errors)], fields:vec![],
        }))
    }
    pub fn is_native_join_handle(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "RustJoinHandle"
    }

    pub fn thread_scope(region: usize) -> Self {
        Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: "Scope".into(),
            arguments: vec![Ty::Errors(ErrorSet(vec![region.to_string()]))],
            fields: vec![Field {
                name: "#scope".into(),
                ty: Ty::I64,
            }],
        }))
    }

    pub fn scoped_handle(value: Ty, errors: ErrorSet) -> Self {
        let mut handle = Self::join_handle(value, errors);
        let layout = Arc::make_mut(&mut handle.0);
        layout.name = "ScopedJoinHandle".into();
        layout.fields.push(Field {
            name: "#task".into(),
            ty: Ty::I64,
        });
        handle
    }
    pub fn is_scoped_handle(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "ScopedJoinHandle"
    }
    pub fn is_thread_scope(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "Scope"
    }
    pub fn is_join_handle(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "JoinHandle"
    }
    pub fn boxed(value: &Ty) -> Self {
        Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: "Box".into(),
            arguments: vec![value.box_key()],
            fields: vec![Field {
                name: "#owner".into(),
                ty: Ty::I64,
            }],
        }))
    }

    pub fn is_box(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "Box"
    }

    // A concrete Box has one payload key. An erased Box stores all possible
    // keys followed by the nominal interface. The runtime still owns one Box.
    pub fn object_trait(&self) -> Option<&RecordType> {
        if self.is_box()
            && let [_, .., Ty::Struct(interface)] = &self.0.arguments[..]
        {
            Some(interface)
        } else {
            None
        }
    }

    pub fn box_payloads(&self) -> &[Ty] {
        let args = &self.0.arguments;
        &args[..args.len() - usize::from(self.object_trait().is_some())]
    }

    pub fn accepts_box(&self, other: &Self) -> bool {
        self.object_trait().is_some()
            && other.is_box()
            && (other.object_trait().is_none() || self.object_trait() == other.object_trait())
            && other
                .box_payloads()
                .iter()
                .all(|key| self.box_payloads().contains(key))
    }

    pub fn erase_box(&self, module: &str, name: &str, payloads: Vec<Ty>) -> Self {
        let mut layout = (*self.0).clone();
        layout.arguments = payloads;
        layout
            .arguments
            .push(Ty::Struct(RecordType(Arc::new(Layout {
                module: module.into(),
                name: name.into(),
                arguments: vec![],
                fields: vec![],
            }))));
        Self(Arc::new(layout))
    }

    pub fn arena(crate_name: &str, item: Ty) -> Self {
        Self(Arc::new(Layout {
            module: "<typed-arena>".into(),
            name: crate_name.into(),
            arguments: vec![item],
            fields: vec![],
        }))
    }

    pub fn arena_element(&self) -> Option<&Ty> {
        (self.0.module == "<typed-arena>").then(|| &self.0.arguments[0])
    }

    pub fn borrowed(value: Ty) -> Self {
        fn refers_to(ty: &Ty, key: &Ty) -> bool {
            match ty {
                Ty::Struct(s) if s.is_borrow() => {
                    s.0.arguments[0].box_key() == *key || refers_to(&s.0.arguments[0], key)
                }
                Ty::Struct(s) => s.0.fields.iter().any(|f| refers_to(&f.ty, key)),
                Ty::Enum(e) => {
                    e.0.variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .any(|t| refers_to(t, key))
                }
                Ty::Vector(e) => refers_to(&e.ty(), key),
                Ty::Hash(t) => t.0.iter().any(|t| refers_to(t, key)),
                _ => false,
            }
        }
        let value = if value.carries_borrow() && refers_to(&value, &value.box_key()) {
            value.box_key()
        } else {
            value
        };
        Self::map_view("Ref", vec![value.clone()], "#value", value)
    }

    pub fn entry(map: &HashType) -> Self {
        Self::map_view("Entry", map.0.clone(), "#key", map.key().clone())
    }

    fn map_view(name: &str, arguments: Vec<Ty>, field: &str, ty: Ty) -> Self {
        Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: name.into(),
            arguments,
            fields: vec![
                Field {
                    name: field.into(),
                    ty,
                },
                Field {
                    name: "#source".into(),
                    ty: Ty::String,
                },
                Field {
                    name: "#revision".into(),
                    ty: Ty::I64,
                },
            ],
        }))
    }

    pub fn is_borrow(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "Ref"
    }

    pub fn mutable_parameter(ty: Ty, slice: bool) -> Self {
        Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: if slice {
                "MutableSliceParameter"
            } else {
                "MutableParameter"
            }
            .into(),
            arguments: vec![ty],
            fields: vec![],
        }))
    }

    pub fn mutable_input(ty: &Ty) -> Option<(&Ty, bool)> {
        let Ty::Struct(s) = ty else { return None };
        (s.0.module == "<builtin>"
            && matches!(
                s.0.name.as_str(),
                "MutableParameter" | "MutableSliceParameter"
            ))
        .then(|| (&s.0.arguments[0], s.0.name == "MutableSliceParameter"))
    }

    pub fn is_cursor_loan(&self) -> bool {
        matches!(self.0.arguments.last(),Some(Ty::Struct(marker)) if marker.0.module=="<builtin>" && marker.0.name=="SliceSource")
    }

    pub fn is_entry(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "Entry"
    }
    pub fn tuple(items: Vec<Ty>) -> Self {
        let fields = items
            .iter()
            .enumerate()
            .map(|(i, ty)| Field {
                name: i.to_string(),
                ty: ty.clone(),
            })
            .collect();
        Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: "()".into(),
            arguments: items,
            fields,
        }))
    }

    pub fn is_tuple(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "()"
    }

    pub fn is_array(&self) -> bool {
        self.0.module == "<builtin>" && self.0.name == "Array" || self.indexed_owner().is_some()
    }

    pub fn indexed_owner(&self) -> Option<&str> {
        self.0.module.strip_prefix("<indexed>:")
    }

    // A type argument, never a runtime field. Use the same nominal key for
    // an index written as a numeral, a constant or a specialized sum.
    pub fn nat_argument(bound: &num_bigint::BigUint) -> Ty {
        Ty::Struct(Self(Arc::new(Layout {
            module: "<nat-index>".into(),
            name: bound.to_string(),
            arguments: vec![],
            fields: vec![],
        })))
    }

    pub fn nat_bound(&self) -> Option<&str> {
        if let [Ty::Struct(arg)] = self.0.arguments.as_slice()
            && arg.0.module == "<nat-index>"
        {
            return Some(&arg.0.name);
        }
        None
    }

    // Keep the family's nominal identity even when a fixed-size
    // specialization uses the same storage and projections as an array.
    pub fn indexed(owner: &str, name: &str, item: Ty, len: usize) -> Result<Self, &'static str> {
        let mut layout = Self::array(item, len)?;
        let data = Arc::make_mut(&mut layout.0);
        data.module = format!("<indexed>:{owner}");
        data.name = name.into();
        Ok(layout)
    }

    // Keep the element type even for length zero. The same field layout is
    // consumed by the verifier, the CPU backend and borrow projections.
    pub fn array(item: Ty, len: usize) -> Result<Self, &'static str> {
        let mut slots = len;
        let mut child = &item;
        while let Some((inner, count)) = child.array_parts() {
            slots = slots.saturating_mul(count.max(1));
            child = inner;
        }
        if slots > 4096 {
            return Err("fixed array exceeds the current limit of 4096 elements");
        }
        let fields = (0..len)
            .map(|i| Field {
                name: i.to_string(),
                ty: item.clone(),
            })
            .collect();
        Ok(Self(Arc::new(Layout {
            module: "<builtin>".into(),
            name: "Array".into(),
            arguments: vec![item],
            fields,
        })))
    }
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $name `,` `[` vec($fields, CharSpace(`,`)) `]` `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct VariantLayout {
    pub name: String,
    pub fields: Vec<Ty>,
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` $module `,` $name `,` `[` vec($arguments, CharSpace(`,`)) `]` `,` `[` vec($variants, CharSpace(`,`)) `]` `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct EnumLayout {
    pub module: String,
    pub name: String,
    pub arguments: Vec<Ty>,
    pub variants: Vec<VariantLayout>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct EnumType(pub Arc<EnumLayout>);

impl Hash for EnumType {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.module.hash(state);
        self.0.name.hash(state);
        self.0.arguments.hash(state);
    }
}

#[cfg(feature = "compiler")]
impl Printable for EnumType {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&*self.0, ctx, state, f)
    }
}

#[cfg(feature = "compiler")]
impl Parsable for EnumType {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        EnumLayout::parser(())
            .map(|layout| Self(Arc::new(layout)))
            .parse_stream(input)
            .into()
    }
}

#[cfg(not(feature = "ts"))]
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Code {
    Lambda(String, usize, usize),
    Named(String),
    Builtin(Operator),
}

#[cfg(feature = "ts")]
// pliron expands format before Rust removes disabled enum variants.
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Code {
    Lambda(String, usize, usize),
    Named(String),
    Builtin(Operator),
    TsCallback(Ty, Ty),
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $module `,` $name `,` $receiver `,` `[` vec($arguments, CharSpace(`,`)) `]` `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TraitInstance {
    pub module: String,
    pub name: String,
    pub receiver: Ty,
    pub arguments: Vec<Ty>,
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, serde::Serialize, serde::Deserialize)]
pub enum BoundName {
    Parameter(String),
    Capture(String),
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` $name `,` `[` vec($path, CharSpace(`,`)) `]` `,` `[` vec($traits, CharSpace(`,`)) `]` `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ClosureBound {
    #[serde(default)]
    pub path: Vec<String>,
    pub name: BoundName,
    pub traits: Vec<TraitInstance>,
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` $module `,` $code `,` `[` vec($captures, CharSpace(`,`)) `]` `,` `[` vec($generics, CharSpace(`,`)) `]` `,` `[` vec($bounds, CharSpace(`,`)) `]` `,` `[` vec($loans, CharSpace(`,`)) `]` `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ClosureLayout {
    #[serde(default)]
    pub loans: Vec<Field>,
    pub module: String,
    pub code: Code,
    pub captures: Vec<Field>,
    pub generics: Vec<Field>,
    #[serde(default)]
    pub bounds: Vec<ClosureBound>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ClosureType(pub Arc<ClosureLayout>);

impl Hash for ClosureType {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.module.hash(state);
        self.0.code.hash(state);
    }
}

#[cfg(feature = "compiler")]
impl Printable for ClosureType {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&*self.0, ctx, state, f)
    }
}

#[cfg(feature = "compiler")]
impl Parsable for ClosureType {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        ClosureLayout::parser(())
            .map(|layout| Self(Arc::new(layout)))
            .parse_stream(input)
            .into()
    }
}

impl Hash for RecordType {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // A shared nested layout can occur in many fields of the same record.
        // Hash its nominal identity once instead of expanding that whole tree.
        self.0.module.hash(state);
        self.0.name.hash(state);
        self.0.arguments.hash(state);
        if self.is_array() {
            self.0.fields.len().hash(state);
        }
    }
}

#[cfg(feature = "compiler")]
impl Printable for RecordType {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&*self.0, ctx, state, f)
    }
}

#[cfg(feature = "compiler")]
impl Parsable for RecordType {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        Layout::parser(())
            .map(|layout| Self(Arc::new(layout)))
            .parse_stream(input)
            .into()
    }
}

impl fmt::Debug for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Future(future) => write!(f, "Future<{:?}>", future.0.output),
            Self::Regex => f.write_str("Regex"),
            Self::BigInt => f.write_str("BigInt"),
            Self::Nat => f.write_str("Nat"),
            Self::Hash(t) => write!(
                f,
                "{}<{}>",
                t.name(),
                t.0.iter()
                    .map(|t| format!("{t:?}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Errors(set) => {
                if set.0.is_empty() {
                    f.write_str("Never")
                } else {
                    f.write_str(&set.0.join(" | "))
                }
            }
            Self::Vector(el) => write!(f, "Vec<{el:?}>"),
            Self::Struct(s) if let Some(n) = s.nat_bound() => write!(f, "{}({n})", s.0.name),
            Self::Struct(s) if s.indexed_owner().is_some() => {
                write!(
                    f,
                    "{}<{:?}>({})",
                    s.0.name,
                    s.0.arguments[0],
                    s.0.fields.len()
                )
            }
            Self::Struct(s) if s.is_array() => {
                write!(f, "Array<{:?}, {}>", s.0.arguments[0], s.0.fields.len())
            }
            Self::Struct(s) if s.is_tuple() => {
                f.write_str("(")?;
                for (i, t) in s.0.arguments.iter().enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{t:?}")?;
                }
                if s.0.arguments.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            Self::Struct(s) if let Some(marker) = s.marker_kind() => {
                let ty = marker.rust(&format!("{:?}", s.0.arguments[0]));
                f.write_str(ty.trim_start_matches("::std::marker::"))
            }
            Self::Struct(_) | Self::Enum(_) => {
                let (name, arguments) = match self {
                    Self::Struct(s) => (&s.0.name, &s.0.arguments),
                    Self::Enum(e) => (&e.0.name, &e.0.arguments),
                    _ => unreachable!(),
                };
                f.write_str(name)?;
                if !arguments.is_empty() {
                    write!(
                        f,
                        "<{}>",
                        arguments
                            .iter()
                            .map(|t| format!("{t:?}"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )?;
                }
                Ok(())
            }
            Self::Infer(_) => f.write_str("_"),
            Self::InferredVector(_) => f.write_str("Vec<_>"),
            Self::Closure(_) => f.write_str("Function"),
            Self::U8 => f.write_str("u8"),
            Self::Char => f.write_str("char"),
            Self::ByteView => f.write_str("ByteView"),
            Self::Stream(s) => write!(f, "{s:?}"),
            Self::I64 => f.write_str("i64"),
            Self::Usize => f.write_str("usize"),
            Self::RustNumber(n) => f.write_str(n.name()),
            Self::RustObject(obj) => f.write_str(obj.path()),
            Self::F64 => f.write_str("f64"),
            Self::Bool => f.write_str("bool"),
            Self::String => f.write_str("String"),
            Self::Null => f.write_str("Null"),
            Self::Type => f.write_str("Type"),
        }
    }
}

impl Ty {
    // Opaque nominal types keep generic referents distinct while checking a
    // Rust export. They have no concrete layout to load from a source module.
    pub fn type_parameter(name: &str) -> Self {
        Self::Struct(RecordType(Arc::new(Layout {
            module: "<type-parameter>".into(),
            name: name.into(),
            arguments: vec![],
            fields: vec![],
        })))
    }

    pub fn parameter_name(&self) -> Option<&str> {
        match self {
            Self::Struct(record) if record.0.module == "<type-parameter>" => Some(&record.0.name),
            _ => None,
        }
    }

    pub fn future(producer: String, output: Ty, errors: ErrorSet, declared_panic: bool) -> Ty {
        Self::Future(FutureType(Arc::new(FutureSignature {
            producer,
            output,
            errors,
            declared_panic,
        })))
    }
    /// A box has a fixed layout. Its pointee is identified by its declaration
    /// and type arguments, even when it points back to the enclosing type.
    pub fn box_key(&self) -> Self {
        match self {
            Self::Struct(s) if s.is_tuple() => Self::Struct(RecordType::tuple(
                s.0.arguments.iter().map(Self::box_key).collect(),
            )),
            Self::Struct(s) if s.0.module != "<builtin>" => {
                Self::Struct(RecordType(Arc::new(Layout {
                    module: s.0.module.clone(),
                    name: s.0.name.clone(),
                    arguments: s.0.arguments.iter().map(Self::box_key).collect(),
                    fields: vec![],
                })))
            }
            Self::Enum(e) => Self::Enum(EnumType(Arc::new(EnumLayout {
                module: e.0.module.clone(),
                name: e.0.name.clone(),
                arguments: e.0.arguments.iter().map(Self::box_key).collect(),
                variants: vec![],
            }))),
            Self::Hash(t) => Self::Hash(HashType(t.0.iter().map(Self::box_key).collect())),
            Self::Vector(el) if el.is_aggregate() => {
                Self::vector_of(&el.ty().box_key()).expect("valid vector element")
            }
            _ => self.clone(),
        }
    }
    pub fn carries_entry(&self) -> bool {
        match self {
            Self::Struct(s) => s.is_entry() || s.0.fields.iter().any(|f| f.ty.carries_entry()),
            Self::Enum(e) => {
                e.0.variants
                    .iter()
                    .any(|v| v.fields.iter().any(Self::carries_entry))
            }
            Self::Closure(c) => c.0.captures.iter().any(|f| f.ty.carries_entry()),
            Self::Hash(t) => t.0.iter().any(Self::carries_entry),
            _ => false,
        }
    }
    pub fn callback_loans(&self, out: &mut Vec<Field>) {
        match self {
            Self::Closure(c) => {
                for loan in &c.0.loans {
                    if !out.contains(loan) {
                        out.push(loan.clone());
                    }
                }
                for f in &c.0.captures {
                    f.ty.callback_loans(out);
                }
            }
            Self::Struct(s) => {
                for f in &s.0.fields {
                    f.ty.callback_loans(out)
                }
            }
            Self::Enum(e) => {
                for t in e.0.variants.iter().flat_map(|v| &v.fields) {
                    t.callback_loans(out)
                }
            }
            Self::Vector(el) => el.ty().callback_loans(out),
            Self::Hash(t) => {
                for ty in &t.0 {
                    ty.callback_loans(out)
                }
            }
            _ => {}
        }
    }

    pub fn contains_guard(&self) -> bool {
        match self {
            Self::Struct(s) => {
                s.is_mutex_guard() || s.0.fields.iter().any(|f| f.ty.contains_guard())
            }
            Self::Enum(e) => {
                e.0.variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .any(Self::contains_guard)
            }
            Self::Closure(c) => c.0.captures.iter().any(|f| f.ty.contains_guard()),
            Self::Hash(t) => t.0.iter().any(Self::contains_guard),
            _ => false,
        }
    }

    pub fn borrowed_marker(&self) -> Option<MarkerKind> {
        if let Self::Struct(s) = self
            && matches!(&s.0.arguments[..], [Self::Struct(view)] if view.is_borrow())
        {
            return s.marker_kind();
        }
        None
    }

    pub fn carries_borrow(&self) -> bool {
        match self {
            Self::Vector(el) => el.ty().carries_borrow(),
            Self::Future(_) => true,
            Self::Struct(s) => {
                s.is_box()
                    || s.is_borrow()
                    || s.is_entry()
                    || s.is_mutex_guard() || s.is_cursor_loan()
                    || s.rust_path().is_some()
                    || s.0.fields.iter().any(|f| f.ty.carries_borrow())
            }
            Self::Enum(e) => {
                e.0.variants
                    .iter()
                    .any(|v| v.fields.iter().any(Self::carries_borrow))
            }
            Self::Closure(c) => c.0.captures.iter().any(|f| f.ty.carries_borrow()),
            Self::Hash(t) => t.0.iter().any(Self::carries_borrow),
            _ => false,
        }
    }

    fn contains_opaque(&self) -> bool {
        match self {
            Self::Struct(s) => {
                s.opaque_path().is_some() || s.0.fields.iter().any(|f| f.ty.contains_opaque())
            }
            Self::Enum(e) => e.0.variants
                .iter()
                .flat_map(|v| &v.fields)
                .any(Self::contains_opaque),
            Self::Vector(el) => el.ty().contains_opaque(),
            Self::Hash(t) => t.0.iter().any(Self::contains_opaque),
            _ => false,
        }
    }

    pub fn needs_statement_cleanup(&self) -> bool {
        self.contains_guard() || self.contains_opaque()
    }

    pub fn owns_resources(&self) -> bool {
        match self {
            Self::Hash(t) => t.0.iter().any(Ty::owns_resources),
            Self::Stream(Stream::File) => true,
            Self::RustObject(obj) => !obj.copyable(),
            Self::Struct(s) => {
                s.is_box()
                    || s.is_native_handle() || s.is_native_join_handle() || s.is_join_handle()
                    || s.is_scoped_handle()
                    || !s.is_borrow() && s.0.fields.iter().any(|f| f.ty.owns_resources())
            }
            Self::Enum(e) => {
                e.0.variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .any(Self::owns_resources)
            }
            Self::Closure(c) => c.0.captures.iter().any(|f| f.ty.owns_resources()),
            _ => false,
        }
    }

    pub fn array_parts(&self) -> Option<(&Ty, usize)> {
        match self {
            Self::Struct(s) if s.is_array() => Some((&s.0.arguments[0], s.0.fields.len())),
            _ => None,
        }
    }

    pub fn tuple_fields(&self) -> Option<&[Ty]> {
        if let Self::Struct(s) = self
            && s.is_tuple()
        {
            Some(&s.0.arguments)
        } else {
            None
        }
    }

    pub fn fields(&self) -> Option<&[Field]> {
        match self {
            Self::Struct(s) => Some(&s.0.fields),
            Self::Closure(c) => Some(&c.0.captures),
            _ => None,
        }
    }

    // Serialized enums store one tag followed by one ABI word per payload field.
    pub fn aggregate_words(&self) -> Option<usize> {
        match self {
            Ty::Struct(r) => Some(r.0.fields.len()),
            Ty::Enum(e) => Some(
                1 + e
                    .0
                    .variants
                    .iter()
                    .map(|v| v.fields.len())
                    .max()
                    .unwrap_or(0),
            ),
            _ => None,
        }
    }

    pub fn vector_of(element: &Ty) -> Option<Ty> {
        match element {
            Ty::Infer(i) => Some(Ty::InferredVector(*i)),
            other => other.element().map(Ty::Vector),
        }
    }

    pub fn vector_element(&self) -> Option<Ty> {
        match self {
            Self::Vector(el) => Some(el.ty()),
            Self::InferredVector(i) => Some(Self::Infer(*i)),
            _ => None,
        }
    }

    pub fn has_inference(&self) -> bool {
        match self {
            Self::Future(future) => future.0.output.has_inference(),
            Self::Hash(t) => t.0.iter().any(Ty::has_inference),
            Ty::Infer(_) | Ty::InferredVector(_) => true,
            Ty::Vector(el) => el.ty().has_inference(),
            Ty::Enum(e) => e.0.arguments.iter().any(Ty::has_inference),
            Ty::Struct(s) => s.0.arguments.iter().any(Ty::has_inference),
            Ty::Closure(c) => {
                c.0.captures
                    .iter()
                    .chain(&c.0.generics)
                    .any(|f| f.ty.has_inference())
            }
            _ => false,
        }
    }

    pub fn column_element(&self) -> Option<Element> {
        match self {
            Self::Vector(el) => Some(el.clone()),
            scalar => scalar.element(),
        }
    }

    pub fn numeric(&self) -> bool {
        matches!(self, Self::I64 | Self::F64)
    }

    pub(crate) fn is_float(&self) -> bool {
        matches!(self, Self::F64 | Self::RustNumber(RustNumber::F32))
    }

    // Rust casts include host primitives that do not participate in AirR's
    // implicit arithmetic promotions or machine-integer proofs.
    pub(crate) fn primitive_number(&self) -> bool {
        matches!(self, Ty::I64 | Ty::U8 | Ty::Usize | Ty::F64 | Ty::RustNumber(_))
    }

    fn can_cast_to(&self, target: &Ty) -> bool {
        match target {
            Ty::Bool => *self == Ty::Bool,
            Ty::Char => matches!(self, Ty::U8 | Ty::Char),
            Ty::F64 | Ty::RustNumber(RustNumber::F32) => self.primitive_number(),
            _ => target.primitive_number() && (self.primitive_number() || matches!(self, Ty::Bool | Ty::Char)),
        }
    }

    pub fn element(&self) -> Option<Element> {
        Some(match self {
            Self::RustNumber(n) => Element::RustNumber(*n),
            Self::U8 => Element::U8,
            Self::Char => Element::Char,
            Self::I64 => Element::I64,
            Self::Usize => Element::Usize,
            Self::F64 => Element::F64,
            Self::Bool => Element::Bool,
            Self::String => Element::String,
            // Indexing copies the element. A record may carry shared string
            // views because the vector keeps their source loans live.
            Self::Struct(_) | Self::Enum(_) if self.owns_resources() => return None,
            Self::Struct(s) if self.carries_borrow() => {
                let mut views = s.0.fields.iter().filter(|field| field.ty.carries_borrow()).peekable();
                if s.is_borrow() || s.is_entry() || s.is_cursor_loan() || s.rust_path().is_some()
                    || views.peek().is_none()
                    || !views.all(|f| matches!(&f.ty, Ty::Struct(r) if r.is_borrow() && r.0.arguments[0] == Ty::String))
                {
                    return None;
                }
                Element::Struct(s.clone())
            }
            Self::Enum(_) if self.carries_borrow() => return None,
            Self::Struct(s) => Element::Struct(s.clone()),
            Self::Enum(e) => Element::Enum(e.clone()),
            _ => return None,
        })
    }

    pub fn r_name(&self) -> &'static str {
        match self {
            Self::RustObject(obj) => obj.path(),
            Self::Regex => "Regex",
            Self::BigInt => "BigInt",
            Self::Nat => "Nat",
            Self::Hash(t) => t.name(),
            Self::Errors(_) => "error set",
            Self::U8 | Self::ByteView => "raw",
            Self::Char => "char",
            Self::Stream(_) => "connection",
            Self::RustNumber(RustNumber::F32) => "double",
            Self::I64 | Self::Usize | Self::RustNumber(_) => "integer",
            Self::F64 => "double",
            Self::Bool => "logical",
            Self::String => "character",
            Self::Null => "NULL",
            Self::Type => "type",
            Self::Vector(el) => el.ty().r_name(),
            Self::Struct(_) => "struct",
            Self::Enum(_) => "enum",
            Self::Infer(_) | Self::InferredVector(_) => "unknown",
            Self::Closure(_) => "function",
            Self::Future(_) => "future",
        }
    }
}

#[cfg_attr(feature = "compiler", format("`[` vec($0, CharSpace(`,`)) `]`"))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Values(pub Vec<Value>);

/// Shared by a String and its byte views.
#[derive(Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Text(Arc<String>);

impl AsRef<[u8]> for Text {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SharedBytes(pub bytes::Bytes);

#[cfg_attr(feature = "compiler", format("`[` vec($0, CharSpace(`,`)) `]`"))]
#[cfg(feature = "compiler")]
struct ByteLiteral(Vec<u8>);

#[cfg(feature = "compiler")]
impl Printable for SharedBytes {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&ByteLiteral(self.0.to_vec()), ctx, state, f)
    }
}
#[cfg(feature = "compiler")]
impl Parsable for SharedBytes {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        ByteLiteral::parser(())
            .map(|literal| Self(literal.0.into()))
            .parse_stream(input)
            .into()
    }
}
impl From<String> for Text {
    fn from(text: String) -> Self {
        Self(Arc::new(text))
    }
}

impl From<&str> for Text {
    fn from(text: &str) -> Self {
        text.to_owned().into()
    }
}

impl std::ops::Deref for Text {
    type Target = String;
    fn deref(&self) -> &String {
        &self.0
    }
}

impl fmt::Debug for Text {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

#[cfg(feature = "compiler")]
impl Printable for Text {
    fn fmt(&self, ctx: &Context, state: &State, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Printable::fmt(&*self.0, ctx, state, f)
    }
}

#[cfg(feature = "compiler")]
impl Parsable for Text {
    type Arg = ();
    type Parsed = Self;
    fn parse<'a>(input: &mut StateStream<'a>, _: ()) -> ParseResult<'a, Self> {
        String::parser(())
            .map(Self::from)
            .parse_stream(input)
            .into()
    }
}

#[cfg_attr(
    feature = "compiler",
    pliron_attr(name = "airr.literal", format, verifier = "succ")
)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Value {
    Regex(Pattern),
    BigInt(Text),
    Nat(Text),
    Hash(HashType, u64, Values),
    Stream(Stream, u64),
    I8(i8),
    I16(i16),
    I32(i32),
    Isize(i64),
    I128(WideBits),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    U128(WideBits),
    Char(UnicodeScalar),
    I64(i64),
    Usize(usize),
    F32(u32),
    F64(u64),
    Bool(bool),
    String(Text),
    ByteView(Text, usize, usize),
    SharedView(SharedBytes),
    Null,
    Type(Ty),
    Vector(Element, Values),
    Struct(RecordType, Values),
    Variant(EnumType, usize, Values),
    Closure(ClosureType, Values),
}

impl Ty {
    pub(crate) fn unsigned_bits(&self) -> Option<u32> {
        Some(match self {
            Self::U8 => 8,
            Self::RustNumber(RustNumber::U16) => 16,
            Self::Usize => usize::BITS,
            Self::RustNumber(RustNumber::U64) => 64,
            Self::RustNumber(RustNumber::U32) => 32,
            _ => return None,
        })
    }

    pub(crate) fn integer_bits(&self) -> Option<u32> {
        if *self == Self::I64 {
            Some(64)
        } else {
            self.unsigned_bits()
        }
    }

    #[cfg(feature = "frontend")]
    pub(crate) fn shift_message(&self) -> &'static str {
        match self {
            Self::U8 => "u8 shift count must be between 0 and 7",
            Self::RustNumber(RustNumber::U16) => "u16 shift count must be between 0 and 15",
            Self::RustNumber(RustNumber::U32) => "u32 shift count must be between 0 and 31",
            Self::RustNumber(RustNumber::U64) => "u64 shift count must be between 0 and 63",
            Self::Usize if usize::BITS == 32 => "usize shift count must be between 0 and 31",
            Self::Usize => "usize shift count must be between 0 and 63",
            _ => "i64 shift count must be between 0 and 63",
        }
    }

    #[cfg(feature = "frontend")]
    pub(crate) fn overflow_message(&self) -> &'static str {
        match self {
            Self::Usize => "result outside usize range",
            Self::U8 => "result outside u8 range",
            Self::RustNumber(RustNumber::U16) => "result outside u16 range",
            Self::RustNumber(RustNumber::U32) => "result outside u32 range",
            Self::RustNumber(RustNumber::U64) => "result outside u64 range",
            _ => "result outside i64 range",
        }
    }
}

impl Value {
    #[cfg(feature = "frontend")]
    pub(crate) fn unsigned(&self) -> Option<u64> {
        Some(match self {
            Self::U8(n) => u64::from(*n),
            Self::U16(n) => u64::from(*n),
            Self::U32(n) => u64::from(*n),
            Self::U64(n) => *n,
            Self::Usize(n) => *n as u64,
            _ => return None,
        })
    }
    pub fn array_slot(&self, len: usize) -> Option<usize> {
        let index = match self {
            Self::I64(n) => usize::try_from(*n).ok()?,
            Self::Usize(n) => *n,
            _ => return None,
        };
        (index < len).then_some(index)
    }

    pub fn owned_handles(&self, visit: &mut impl FnMut(u64)) {
        match self {
            Self::Stream(Stream::File, id) => visit(*id),
            Self::Struct(s, v) if s.is_box() || s.is_join_handle() => {
                if let Value::I64(id) = v.0[0] {
                    visit(id as u64);
                }
            }
            Self::Struct(s, _) if s.is_borrow() => {}
            Self::Hash(_, _, items)
            | Self::Variant(_, _, items)
            | Self::Struct(_, items)
            | Self::Closure(_, items) => {
                for value in &items.0 {
                    value.owned_handles(visit);
                }
            }
            _ => {}
        }
    }

    pub fn ty(&self) -> Ty {
        match self {
            Self::Regex(_) => Ty::Regex,
            Self::BigInt(_) => Ty::BigInt,
            Self::Nat(_) => Ty::Nat,
            Self::Hash(t, ..) => Ty::Hash(t.clone()),
            Self::Stream(s, _) => Ty::Stream(*s),
            Self::I8(_) => Ty::RustNumber(RustNumber::I8),
            Self::I16(_) => Ty::RustNumber(RustNumber::I16),
            Self::Isize(_) => Ty::RustNumber(RustNumber::Isize),
            Self::I128(_) => Ty::RustNumber(RustNumber::I128),
            Self::U8(_) => Ty::U8,
            Self::U16(_) => Ty::RustNumber(RustNumber::U16),
            Self::U128(_) => Ty::RustNumber(RustNumber::U128),
            Self::F32(_) => Ty::RustNumber(RustNumber::F32),
            Self::U64(_) => Ty::RustNumber(RustNumber::U64),
            Self::U32(_) => Ty::RustNumber(RustNumber::U32),
            Self::Char(_) => Ty::Char,
            Self::ByteView(..) | Self::SharedView(_) => Ty::ByteView,
            Self::I64(_) => Ty::I64,
            Self::I32(_) => Ty::RustNumber(RustNumber::I32),
            Self::Usize(_) => Ty::Usize,
            Self::F64(_) => Ty::F64,
            Self::Bool(_) => Ty::Bool,
            Self::String(_) => Ty::String,
            Self::Null => Ty::Null,
            Self::Type(_) => Ty::Type,
            Self::Vector(el, _) => Ty::Vector(el.clone()),
            Self::Struct(record, _) => Ty::Struct(record.clone()),
            Self::Variant(e, _, _) => Ty::Enum(e.clone()),
            Self::Closure(ty, _) => Ty::Closure(ty.clone()),
        }
    }

    pub fn well_typed(&self) -> bool {
        match self {
            Self::Hash(t, _, items) => {
                matches!(t.0.len(), 1 | 2)
                    && items.0.len().is_multiple_of(t.0.len())
                    && items
                        .0
                        .iter()
                        .zip(t.0.iter().cycle())
                        .all(|(v, t)| v.ty() == *t && v.well_typed())
            }
            Self::ByteView(text, start, len) => {
                start.checked_add(*len).is_some_and(|end| end <= text.len())
            }
            Self::Vector(el, items) => {
                let ty = el.ty();
                ty.element().is_some() && items.0.iter().all(|v| v.ty() == ty && v.well_typed())
            }
            Self::Variant(e, index, items) => e.0.variants.get(*index).is_some_and(|v| {
                v.fields.iter().cloned().eq(items.0.iter().map(Value::ty))
                    && items.0.iter().all(Value::well_typed)
            }),
            Self::Struct(_, items) | Self::Closure(_, items) => {
                let fields = match self {
                    Self::Struct(record, _) => &record.0.fields,
                    Self::Closure(ty, _) => &ty.0.captures,
                    _ => unreachable!(),
                };
                items.0.len() == fields.len()
                    && fields
                        .iter()
                        .zip(&items.0)
                        .all(|(f, v)| f.ty == v.ty() && v.well_typed())
            }
            _ => true,
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Regex(r) => write!(f, "Regex({:?})", r.text.as_str()),
            Self::BigInt(n) | Self::Nat(n) => f.write_str(n),
            Self::Struct(s, items) if s.is_borrow() => write!(f, "ref {}", items.0[0]),
            Self::Struct(s, items) if s.is_entry() => write!(f, "Entry({})", items.0[0]),
            Self::Struct(s, _) if s.is_box() => write!(f, "Box<{:?}>", s.0.arguments[0]),
            Self::Hash(t, _, items) => {
                write!(f, "{}(", t.name())?;
                for (i, pair) in items.0.chunks(t.0.len()).enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{}", pair[0])?;
                    if let Some(v) = pair.get(1) {
                        write!(f, " => {v}")?;
                    }
                }
                f.write_str(")")
            }
            Self::Stream(s, _) => write!(f, "<{s:?}>"),
            Self::I8(n) => write!(f, "{n}"),
            Self::I16(n) => write!(f, "{n}"),
            Self::Isize(n) => write!(f, "{n}"),
            Self::I128(n) => write!(f, "{}", n.signed()),
            Self::U8(n) => write!(f, "{n}"),
            Self::U16(n) => write!(f, "{n}"),
            Self::U128(n) => write!(f, "{}", n.bits()),
            Self::F32(bits) => write!(f, "{}", f32::from_bits(*bits)),
            Self::U32(n) => write!(f, "{n}"),
            Self::U64(n) => write!(f, "{n}"),
            Self::Char(ch) => write!(f, "{:?}", ch.0),
            Self::SharedView(bytes) => write!(f, "{:?}", bytes.0.as_ref()),
            Self::ByteView(text, start, len) => {
                write!(f, "{:?}", &text.as_bytes()[*start..start + len])
            }
            Self::I64(n) => write!(f, "{n}"),
            Self::I32(n) => write!(f, "{n}"),
            Self::Usize(n) => write!(f, "{n}"),
            Self::F64(bits) => write!(f, "{:?}", f64::from_bits(*bits)),
            Self::Bool(b) => write!(f, "{b}"),
            Self::String(s) => write!(f, "{s:?}"),
            Self::Null => f.write_str("NULL"),
            Self::Type(ty) => write!(f, "{ty:?}"),
            Self::Closure(_, _) => f.write_str("<function>"),
            Self::Variant(e, index, items) => {
                f.write_str(&e.0.variants[*index].name)?;
                if !items.0.is_empty() {
                    write!(
                        f,
                        "({})",
                        items
                            .0
                            .iter()
                            .map(ToString::to_string)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )?;
                }
                Ok(())
            }
            Self::Struct(record, items) if record.is_tuple() => {
                f.write_str("(")?;
                for (i, value) in items.0.iter().enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{value}")?;
                }
                if items.0.len() == 1 {
                    f.write_str(",")?;
                }
                f.write_str(")")
            }
            Self::Vector(_, items) | Self::Struct(_, items) => {
                let record = if let Self::Struct(record, _) = self
                    && !record.is_array()
                {
                    Some(&record.0)
                } else {
                    None
                };
                if let Some(record) = record {
                    write!(f, "{}(", record.name)?;
                } else {
                    f.write_str("[")?;
                }
                for (i, value) in items.0.iter().enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    if let Some(record) = record {
                        write!(f, "{} = ", record.fields[i].name)?;
                    }
                    write!(f, "{value}")?;
                }
                f.write_str(if record.is_some() { ")" } else { "]" })
            }
        }
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum ResultDiagnostic {
    Generic,
    Overflow,
    Index,
}

impl ResultDiagnostic {
    pub(crate) fn message(self, value: &Value) -> String {
        match value {
            Value::String(message) => message.to_string(),
            Value::Struct(_, fields) if self != Self::Generic => {
                let Value::String(message) = &fields.0[0] else {
                    unreachable!("checked index or overflow error")
                };
                airr_host_std::propagated_error(self.kind(), message)
            }
            _ => value.to_string(),
        }
    }

    pub fn kind(self) -> &'static str {
        match self {
            Self::Generic => "ResultError",
            Self::Overflow => "OverflowError",
            Self::Index => "IndexError",
        }
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum IntOp {
    Add,
    Sub,
    Mul,
}

#[cfg(feature = "frontend")]
impl IntOp {
    pub(crate) fn checked(name: &str) -> Option<Self> {
        match name {
            "checked_add" => Some(Self::Add),
            "checked_sub" => Some(Self::Sub),
            "checked_mul" => Some(Self::Mul),
            _ => None,
        }
    }

    pub(crate) fn saturating(name: &str) -> Option<Self> {
        match name {
            "saturating_add" => Some(Self::Add),
            "saturating_sub" => Some(Self::Sub),
            "saturating_mul" => Some(Self::Mul),
            _ => None,
        }
    }
}

#[cfg_attr(
    feature = "compiler",
    pliron_attr(name = "airr.operator", format, verifier = "succ")
)]
#[derive(Clone, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum Operator {
    Tensor(TensorOp),
    Await,
    Call(FunctionCall),
    Thread(ThreadOp),
    Char(CharOp),
    Regex(RegexOp),
    Big(BigOp),
    Nat(NatOp),
    CloneBox(CloneOp),
    BoxNew(usize),
    BoxErase(RecordType),
    MutexLock(Ty),
    GuardRead,
    GuardWrite,
    BoxRead(Ty),
    BoxTake(Ty, usize),
    BoxWrite,
    Hash(HashOp),
    CopyBorrowed,
    ReadReferent(Ty),
    ArenaNew(RecordType),
    ArenaBorrow,
    ArenaAlloc,
    Io(IoOp, usize),
    Owners(OwnerAction),
    Add,
    Sub,
    Mul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    CheckedInteger(IntOp, EnumType),
    SaturatingInteger(IntOp),
    AddOverflows,
    SubOverflows,
    MulOverflows,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    ShiftLeft,
    ShiftRight,
    LeadingZeros,
    TrailingZeros,
    ScalarCast(Ty),
    Neg,
    Pos,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Print,
    Assert,
    AssertEq,
    AssertNe,
    AssertAbsDiffEq,
    AssertRelativeEq,
    AssertUlpsEq,
    IsNan,
    IsFinite,
    AsF64,
    CheckedF64,
    CheckedI64,
    CheckedLength,
    CheckedU8,
    AsBytes,
    CopyBytes,
    FromUtf8,
    Sqrt,
    AbsF64,
    ParseInt,
    ParseIntParts,
    ParseUsizeParts,
    ParseFloat,
    FormatFixed,
    StringCmp,
    FloatTotalCmp,
    TypeOf,
    TypeName,
    Vector,
    Append,
    // Internal writes into the already scanned portion of an owned column.
    EmptyPrefix,
    ExtendPrefix,
    ReserveHint,
    Filled(Element),
    Repeat,
    Closure(ClosureType),
    Capture(usize),
    Index,
    SetElement,
    StoreElement,
    Slice,
    SetRange,
    Indices,
    Length,
    Nchar,
    StringLen,
    Paste0,
    Format(FormatPlan),
    PrintFormatted(PrintMacro, FormatPlan),
    JoinText,
    Construct(RecordType),
    Variant(EnumType, usize),
    Discriminant,
    Unwrap,
    CheckResult { diagnostic: ResultDiagnostic },
    Payload(usize, usize),
    Field(String),
    StartsWith,
    Not,
    BorrowStr,
    StringRange(Ty),
    SliceFirst(Ty),
    SliceSlot(Ty),
    BoxTag,
    ProofApp(EnumType),
    ProofSide(bool, EnumType),
    ProofDefEq,
    ProofQuery(GoalOp, EnumType),
    ProofContext(ProofOp, EnumType),
}

impl EnumType {
    fn is_proof_option(&self) -> bool {
        let [some, none] = &self.0.variants[..] else { return false };
        self.0.name == "Option" && some.name == "Some" && none.name == "None"
            && none.fields.is_empty() && some.fields == self.0.arguments
            && matches!(&some.fields[..], [Ty::Struct(e)] if e.0.module == "<proof>" && e.0.name == "Expr")
    }

    fn is_slice_slot(&self, element: &Element) -> bool {
        let [some, none] = &self.0.variants[..] else {
            return false;
        };
        let [Ty::Struct(slot)] = &some.fields[..] else {
            return false;
        };
        self.0.name == "Option"
            && some.name == "Some"
            && none.name == "None"
            && none.fields.is_empty()
            && self.0.arguments == some.fields
            && slot.0.name == "MutElement"
            && slot.is_cursor_loan()
            && slot.0.arguments.first() == Some(&element.ty())
            && matches!(&slot.0.fields[..], [index] if index.name == "index" && index.ty == Ty::I64)
    }

    fn is_lock_result(&self, payload: &Ty) -> bool {
        let [ok, err] = &self.0.variants[..] else {
            return false;
        };
        let ([guard @ Ty::Struct(g)], [poison @ Ty::Struct(p)]) = (&ok.fields[..], &err.fields[..])
        else {
            return false;
        };
        self.0.name == "Result"
            && ok.name == "Ok"
            && err.name == "Err"
            && self.0.arguments.iter().eq([guard, poison])
            && g.is_mutex_guard()
            && &g.0.arguments[0] == payload
            && p.0.name == "PoisonError"
            && p.0.arguments == ok.fields
            && matches!(&p.0.fields[..], [field] if field.ty == *guard)
    }
}

impl Operator {
    pub(crate) fn integer_method(&self) -> Option<&'static str> {
        use Operator::*;
        Some(match self {
            LeadingZeros => "leading_zeros",
            TrailingZeros => "trailing_zeros",
            WrappingAdd => "wrapping_add",
            WrappingSub => "wrapping_sub",
            WrappingMul => "wrapping_mul",
            CheckedInteger(IntOp::Add, _) => "checked_add",
            CheckedInteger(IntOp::Sub, _) => "checked_sub",
            CheckedInteger(IntOp::Mul, _) => "checked_mul",
            SaturatingInteger(IntOp::Add) => "saturating_add",
            SaturatingInteger(IntOp::Sub) => "saturating_sub",
            SaturatingInteger(IntOp::Mul) => "saturating_mul",
            _ => return None,
        })
    }

    /// Which operand can be a vector length used as a usize? The checker
    /// still has to establish that the i64 actually comes from a length.
    #[cfg(feature = "frontend")]
    pub(crate) fn usize_length_operand(&self, left: &Ty, right: &Ty) -> Option<usize> {
        use Operator::*;
        match (self, left, right) {
            (Eq | Ne | Lt | Le | Gt | Ge | Sub, Ty::I64, Ty::Usize) => Some(0),
            (Eq | Ne | Lt | Le | Gt | Ge, Ty::Usize, Ty::I64) => Some(1),
            _ => None,
        }
    }

    pub fn needs_native_layout(&self) -> bool {
        matches!(
            self,
            Self::MutexLock(_)
                | Self::LeadingZeros
                | Self::TrailingZeros
                | Self::CheckedInteger(..)
                | Self::SaturatingInteger(_)
                | Self::ScalarCast(_)
                | Self::Tensor(_)
                | Self::GuardRead
                | Self::GuardWrite
                | Self::ReadReferent(_)
                | Self::ArenaNew(_)
                | Self::ArenaBorrow
                | Self::ArenaAlloc
        )
    }

    /// Also used by the dialect verifier, including for directly constructed IR.
    pub fn result_type(&self, inputs: &[Ty]) -> Result<Ty, String> {
        use Operator::*;
        match (self, inputs) {
            (ProofQuery(op, output), args) if op.valid(args, output) => {
                Ok(Ty::Enum(output.clone()))
            }
            (ProofContext(op, output), args) if op.valid(args, output) => {
                Ok(Ty::Enum(output.clone()))
            }
            (ProofApp(output), [Ty::Struct(goal), Ty::String, input])
                if goal.0.module == "<proof>" && goal.0.name == "Goal"
                    && output.is_proof_option()
                    && output.0.arguments.as_slice() == std::slice::from_ref(input) =>
            {
                Ok(Ty::Enum(output.clone()))
            }
            (ProofSide(_, output), [Ty::Struct(goal)])
                if goal.0.module == "<proof>" && goal.0.name == "Goal"
                    && output.is_proof_option() =>
            {
                Ok(Ty::Enum(output.clone()))
            }
            (ProofDefEq, [Ty::Struct(goal), Ty::Struct(a), Ty::Struct(b)])
                if goal.0.module == "<proof>" && goal.0.name == "Goal"
                    && a == b && a.0.module == "<proof>" && a.0.name == "Expr" =>
            {
                Ok(Ty::Bool)
            }
            (Await, [Ty::Future(future)]) => Ok(future.0.output.clone()),
            (_, args) if args.iter().any(|ty| matches!(ty, Ty::Future(_))) => {
                Err("this operation requires an awaited value".into())
            }
            (Call(function), args) if function.inputs == args => Ok(function.output.clone()),
            (Thread(ThreadOp::Collect(_, el, _)), [Ty::Vector(_), Ty::Struct(_)]) => {
                Ok(Ty::Vector(el.clone()))
            }
            (
                Thread(ThreadOp::Reduce(_, _, t, _)),
                [Ty::Vector(_), Ty::Struct(_), Ty::Closure(_), Ty::Closure(_)],
            ) => Ok(t.clone()),
            (Thread(ThreadOp::Fork(_, _, _, s, _)), [Ty::Closure(_), Ty::Closure(_)]) => {
                Ok(Ty::Struct(s.clone()))
            }
            (Thread(ThreadOp::Cancelled), []) => Ok(Ty::Bool),
            (Thread(ThreadOp::Name), []) => {
                Ok(Ty::Struct(RecordType::tuple(vec![Ty::Bool, Ty::String])))
            }
            (Thread(ThreadOp::Id), []) => Ok(Ty::I64),
            (Thread(ThreadOp::Spawn(_, _, s)), [Ty::Closure(_)]) if s.is_join_handle() => {
                Ok(Ty::Struct(s.clone()))
            }
            (Thread(ThreadOp::Scope(region)), []) => {
                Ok(Ty::Struct(RecordType::thread_scope(*region)))
            }
            (
                Thread(ThreadOp::ScopedSpawn(_, _, s, _)),
                [Ty::Struct(scope), Ty::Closure(_), ..],
            ) if scope.is_thread_scope() => Ok(Ty::Struct(s.clone())),
            (Thread(ThreadOp::ScopeWait(_) | ThreadOp::ScopeEnd), [Ty::Struct(scope)])
                if scope.is_thread_scope() =>
            {
                Ok(Ty::Null)
            }
            (Thread(ThreadOp::ScopeMerge(_)), [Ty::Struct(scope), t])
                if scope.is_thread_scope() =>
            {
                Ok(t.clone())
            }
            (Thread(ThreadOp::Join(_)), [Ty::Struct(s)])
                if s.is_join_handle() || s.is_scoped_handle() =>
            {
                Ok(s.0.arguments[0].clone())
            }
            (Regex(op), t) => op.result_type(t),
            (Tensor(op), t) => op.result_type(t),
            (Char(op), t) => op.result_type(t),
            (Big(op), t) => op.result_type(t),
            (Nat(op), t) => op.result_type(t),
            (CloneBox(CloneOp::Start(..)), [Ty::Struct(s)]) if s.is_box() => Ok(Ty::I64),
            (CloneBox(CloneOp::Step), [Ty::I64]) => Ok(Ty::I64),
            (CloneBox(CloneOp::Input(t) | CloneOp::Finish(t)), [Ty::I64]) => Ok(t.clone()),
            (CloneBox(CloneOp::Accept), [Ty::I64, _]) => Ok(Ty::Null),
            (MutexLock(t @ Ty::Enum(e)), [Ty::Struct(s)]) if s.mutex_item().is_some_and(|item| e.is_lock_result(item)) => Ok(t.clone()),
            (GuardRead, [Ty::Struct(s)]) if s.is_mutex_guard() => Ok(s.0.arguments[0].clone()),
            (GuardWrite, [t @ Ty::Struct(s), v]) if s.is_mutex_guard() && &s.0.arguments[0] == v => Ok(t.clone()),
            (BoxNew(_), [t]) => Ok(Ty::Struct(RecordType::boxed(t))),
            (BoxErase(target), [Ty::Struct(s)])
                if target.accepts_box(s) =>
            {
                Ok(Ty::Struct(target.clone()))
            }
            (BoxTag, [Ty::Struct(s)]) if s.object_trait().is_some() => Ok(Ty::I64),
            (BoxRead(t), [Ty::Struct(s)]) if s.is_box() && s.box_payloads().contains(&t.box_key()) => Ok(t.clone()),
            (BoxTake(t, _), [Ty::Struct(s)])
                if s.is_box() && s.object_trait().is_none() && s.0.arguments[0] == t.box_key() =>
            {
                Ok(t.clone())
            }
            (BoxWrite, [t @ Ty::Struct(s), v]) if s.is_box() && s.object_trait().is_none() && s.0.arguments[0] == v.box_key() => {
                Ok(t.clone())
            }
            (Hash(op), inputs) => op.result_type(inputs),
            (CopyBorrowed, [Ty::Struct(s)])
                if s.is_borrow()
                    && matches!(
                        s.0.arguments[0],
                        Ty::I64 | Ty::F64 | Ty::Bool | Ty::U8 | Ty::Char | Ty::Null
                        | Ty::Usize | Ty::RustNumber(_)
                    ) =>
            {
                Ok(s.0.arguments[0].clone())
            }
            (Length, [Ty::Hash(_)]) => Ok(Ty::I64),
            (Io(op, _), inputs) => op.result_type(inputs),
            (Owners(OwnerAction::Leave(..) | OwnerAction::Release), inputs)
                if inputs.len().is_multiple_of(2)
                    && inputs
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .all(|p| p[0] == Ty::Bool && p[1].owns_resources()) =>
            {
                Ok(Ty::Null)
            }
            (Owners(OwnerAction::Transfer(_) | OwnerAction::Bind(_)), inputs)
                if inputs.iter().all(Ty::owns_resources) =>
            {
                Ok(Ty::Null)
            }
            (Vector, [first, ..])
                if inputs.iter().all(|t| t == first) && first.element().is_some() =>
            {
                Ok(Ty::Vector(first.element().unwrap()))
            }
            (Filled(el), [Ty::I64]) if !el.is_aggregate() => Ok(Ty::Vector(el.clone())),
            (Repeat, [value, Ty::I64]) if let Some(el) = value.element() => Ok(Ty::Vector(el)),
            (Closure(ty), args) if ty.0.captures.iter().map(|f| &f.ty).eq(args) => {
                Ok(Ty::Closure(ty.clone()))
            }
            (Capture(i), [Ty::Closure(ty)]) => {
                ty.0.captures
                    .get(*i)
                    .map(|f| f.ty.clone())
                    .ok_or_else(|| format!("unknown capture {i}"))
            }
            (EmptyPrefix, [v @ Ty::Vector(_)]) => Ok(v.clone()),
            (Append | ExtendPrefix, [v @ Ty::Vector(el), x]) if el.ty() == *x => Ok(v.clone()),
            (ReserveHint, [v @ Ty::Vector(_), Ty::I64]) => Ok(v.clone()),
            (Index, [Ty::Vector(el), Ty::I64]) => Ok(el.ty()),
            (Index, [array, Ty::I64 | Ty::Usize]) if let Some((item, _)) = array.array_parts() => {
                Ok(item.clone())
            }
            (SetElement, [array, Ty::I64 | Ty::Usize, value])
                if array.array_parts().is_some_and(|(item, _)| item == value) =>
            {
                Ok(array.clone())
            }
            (Index, [Ty::ByteView, Ty::I64]) => Ok(Ty::U8),
            (Slice, [Ty::ByteView, Ty::I64, Ty::I64]) => Ok(Ty::ByteView),
            (Slice, [v @ Ty::Vector(_), Ty::I64, Ty::I64]) => Ok(v.clone()),
            (SetRange, [v @ Ty::Vector(_), Ty::I64, Ty::I64, other]) if v == other => Ok(v.clone()),
            (SetElement | StoreElement, [v @ Ty::Vector(el), Ty::I64, item])
                if el.ty() == *item =>
            {
                Ok(v.clone())
            }
            (Index, [v @ Ty::Vector(_), Ty::Vector(Element::I64 | Element::Bool)]) => Ok(v.clone()),
            (Indices, [Ty::Vector(_)]) => Ok(Ty::Vector(Element::I64)),
            (
                Length,
                [
                    Ty::ByteView
                    | Ty::Vector(_)
                    | Ty::String
                    | Ty::U8
                    | Ty::Char
                    | Ty::I64
                    | Ty::Bool
                    | Ty::F64,
                ],
            ) => Ok(Ty::I64),
            (Nchar, [Ty::String] | [Ty::String, Ty::String]) => Ok(Ty::I64),
            (StringLen, [Ty::String]) => Ok(Ty::Usize),
            (Paste0, _)
                if inputs.iter().all(|t| {
                    matches!(
                        t,
                        Ty::String | Ty::Char | Ty::I64 | Ty::Usize | Ty::U8 | Ty::F64 | Ty::Bool
                    )
                }) =>
            {
                Ok(Ty::String)
            }
            (Format(plan) | PrintFormatted(_, plan), inputs)
                if plan.specs().count() == inputs.len()
                    && plan.specs().zip(inputs).all(|(s, t)| {
                        s.accepts(t) || matches!(self, Format(_)) && s.diagnostic_value(t)
                    }) =>
            {
                Ok(if matches!(self, PrintFormatted(..)) {
                    Ty::Null
                } else {
                    Ty::String
                })
            }
            (JoinText, [Ty::Vector(Element::String), Ty::String]) => Ok(Ty::String),
            (Variant(e, index), fields)
                if e.0.variants.get(*index).is_some_and(|v| v.fields == fields) =>
            {
                Ok(Ty::Enum(e.clone()))
            }
            (Discriminant, [Ty::Enum(_)]) => Ok(Ty::I64),
            (CheckResult { .. }, [Ty::Enum(e)])
                if e.0.name == "Result" && e.0.arguments.len() == 2 =>
            {
                Ok(Ty::Null)
            }
            (Unwrap, [Ty::Enum(e)])
                if let [some, none] = &e.0.variants[..]
                    && ((some.name == "Some" && none.name == "None" && none.fields.is_empty())
                        || (some.name == "Ok" && none.name == "Err" && none.fields.len() == 1))
                    && let [item] = &some.fields[..] =>
            {
                Ok(item.clone())
            }
            (Payload(v, i), [Ty::Enum(e)]) => {
                e.0.variants
                    .get(*v)
                    .and_then(|v| v.fields.get(*i))
                    .cloned()
                    .ok_or_else(|| "invalid variant field".into())
            }
            (Construct(record), fields) if record.0.fields.iter().map(|f| &f.ty).eq(fields) => {
                Ok(Ty::Struct(record.clone()))
            }
            (ReadReferent(t), [Ty::Struct(view)])
                if view.is_borrow() && view.0.arguments[0] == t.box_key() =>
            {
                Ok(t.clone())
            }
            (ArenaNew(arena), []) if arena.arena_element().is_some() => {
                Ok(Ty::Struct(arena.clone()))
            }
            (ArenaBorrow, [t @ Ty::Struct(arena)]) if arena.arena_element().is_some() => {
                Ok(Ty::Struct(RecordType::borrowed(t.clone())))
            }
            (ArenaAlloc, [Ty::Struct(view), item])
                if view.is_borrow()
                    && matches!(&view.0.arguments[0], Ty::Struct(arena) if arena.arena_element() == Some(&item.box_key())) =>
            {
                Ok(Ty::Struct(RecordType::borrowed(item.clone())))
            }
            (Field(name), [Ty::Struct(record)]) => record
                .0
                .fields
                .iter()
                .find(|f| f.name == *name)
                .map(|f| f.ty.clone())
                .ok_or_else(|| format!("{} has no field {name}", record.0.name)),
            (Print, [a]) => Ok(a.clone()),
            (Assert, [Ty::Bool]) => Ok(Ty::Null),
            (IsNan | IsFinite, [a]) if *a == Ty::I64 || a.is_float() => Ok(Ty::Bool),
            (AssertAbsDiffEq | AssertRelativeEq, [_, _, _]) | (AssertRelativeEq, [_, _, _, _])
                if inputs.iter().all(Ty::numeric) =>
            {
                Ok(Ty::Null)
            }
            (AssertUlpsEq, [a, b, Ty::I64]) if a.numeric() && b.numeric() => Ok(Ty::Null),
            (TypeOf, [_]) => Ok(Ty::Type),
            (TypeName, [_]) => Ok(Ty::String),
            (AsF64, [Ty::Usize]) => Ok(Ty::F64),
            (AsF64 | CheckedF64, [Ty::I64 | Ty::F64 | Ty::U8]) => Ok(Ty::F64),
            (CheckedI64, [Ty::I64 | Ty::Usize | Ty::F64 | Ty::U8 | Ty::Char]) => Ok(Ty::I64),
            (CheckedLength, [Ty::I64]) => Ok(Ty::I64),
            (CheckedU8, [Ty::I64 | Ty::U8]) => Ok(Ty::U8),
            (AsBytes, [Ty::String]) => Ok(Ty::ByteView),
            (CopyBytes, [Ty::ByteView]) => Ok(Ty::Vector(Element::U8)),
            (FromUtf8, [Ty::ByteView | Ty::Vector(Element::U8)]) => Ok(Ty::String),
            (Lt | Le | Gt | Ge, [Ty::U8, Ty::U8] | [Ty::Char, Ty::Char]) => Ok(Ty::Bool),
            (Sqrt | AbsF64, [Ty::F64]) => Ok(Ty::F64),
            (ParseInt, [Ty::String]) => Ok(Ty::I64),
            (ParseUsizeParts, [Ty::String]) => {
                Ok(Ty::Struct(RecordType::tuple(vec![Ty::Usize, Ty::I64])))
            }
            (ParseIntParts, [Ty::String]) => {
                Ok(Ty::Struct(RecordType::tuple(vec![Ty::I64, Ty::I64])))
            }
            (ParseFloat, [Ty::String]) => Ok(Ty::F64),
            (FormatFixed, [a, Ty::I64]) if a.numeric() => Ok(Ty::String),
            (StringRange(output @ Ty::Enum(_)), [Ty::String, Ty::Usize, Ty::Usize]) => Ok(output.clone()),
            (SliceSlot(output @ Ty::Enum(e)), [Ty::Vector(item), Ty::I64 | Ty::Usize]) if e.is_slice_slot(item) => Ok(output.clone()),
            (SliceFirst(output @ Ty::Enum(_)), [Ty::Vector(_)]) => Ok(output.clone()),
            (BorrowStr, [Ty::String]) => Ok(Ty::Struct(RecordType::borrowed(Ty::String))),
            (StartsWith, [Ty::String, Ty::String]) => Ok(Ty::Bool),
            (Not, [Ty::Bool]) => Ok(Ty::Bool),
            (ScalarCast(t), [a]) if a.can_cast_to(t) => Ok(t.clone()),
            (ScalarCast(t), [a]) => Err(format!("cannot cast {a:?} as {t:?}")),
            (Not | BitNot, [a]) if a.integer_bits().is_some() => Ok(a.clone()),
            (LeadingZeros | TrailingZeros, [a]) if a.integer_bits().is_some() => {
                Ok(Ty::RustNumber(RustNumber::U32))
            }
            (ShiftLeft | ShiftRight, [a, b])
                if a.integer_bits().is_some() && b.integer_bits().is_some() =>
            {
                Ok(a.clone())
            }
            (
                BitAnd | BitOr | BitXor | WrappingAdd | WrappingSub | WrappingMul
                | SaturatingInteger(_) | Add | Sub | Mul | Div | Rem,
                [a, b],
            ) if a == b && a.integer_bits().is_some() => Ok(a.clone()),
            (CheckedInteger(_, option), [a, b])
                if a == b
                    && a.integer_bits().is_some()
                    && option.0.name == "Option"
                    && option.0.arguments == std::slice::from_ref(a)
                    && matches!(&option.0.variants[..], [some, none]
                        if some.name == "Some" && some.fields == option.0.arguments
                            && none.name == "None" && none.fields.is_empty()) =>
            {
                Ok(Ty::Enum(option.clone()))
            }
            (AddOverflows | SubOverflows | MulOverflows, [a, b])
                if a == b && a.integer_bits().is_some() =>
            {
                Ok(Ty::Bool)
            }
            (Not, _) => Err("! requires a scalar bool or integer operand".into()),
            (StringCmp, [Ty::String, Ty::String]) | (FloatTotalCmp, [Ty::F64, Ty::F64]) => {
                Ok(Ty::I64)
            }
            (Lt | Le | Gt | Ge, [Ty::RustNumber(a),Ty::RustNumber(b)]) if a==b => Ok(Ty::Bool),
            (Lt | Le | Gt | Ge, [Ty::Usize, Ty::Usize]) => Ok(Ty::Bool),
            (Neg | Pos, [a]) if *a == Ty::I64 || a.is_float() => Ok(a.clone()),
            // Same-width arithmetic rounds at the declared precision. Do
            // not add f32 to the i64/f64 implicit promotion rules below.
            (Add | Sub | Mul | Div, [a, b]) if a == b && a.is_float() => Ok(a.clone()),
            (Div, [Ty::I64, Ty::F64] | [Ty::F64, Ty::I64]) => Err(
                "division requires two i64 or two f64 operands. Use as_f64 for a floating quotient"
                    .into(),
            ),
            (Add | Sub | Mul | Div, [a, b]) if a.numeric() && b.numeric() => {
                Ok(if *a == Ty::F64 || *b == Ty::F64 {
                    Ty::F64
                } else {
                    Ty::I64
                })
            }
            (Eq | Ne | Lt | Le | Gt | Ge, [a, b])
                if matches!(a, Ty::Vector(_)) || matches!(b, Ty::Vector(_)) =>
            {
                if let (Some(a), Some(b)) = (a.column_element(), b.column_element()) {
                    self.result_type(&[a.ty(), b.ty()])?;
                    Ok(Ty::Vector(Element::Bool))
                } else {
                    Err(format!("{self:?} does not accept {inputs:?}"))
                }
            }
            (Eq | Ne | AssertEq | AssertNe, [a, b]) if a == b && a.contains_opaque() => {
                Err(format!("cannot compare opaque Rust values of type {a:?}"))
            }
            (Eq | Ne | AssertEq | AssertNe, [a, b]) if a == b && !matches!(a, Ty::Closure(_)) => {
                Ok(if matches!(self, AssertEq | AssertNe) {
                    Ty::Null
                } else {
                    Ty::Bool
                })
            }
            (Lt | Le | Gt | Ge, [a, b]) if a == b && a.numeric() => Ok(Ty::Bool),
            (Eq | Ne | Lt | Le | Gt | Ge | AssertEq | AssertNe, [a, b])
                if a.numeric() && b.numeric() =>
            {
                Err(
                    "cannot compare i64 and f64. Convert both operands to the same type explicitly"
                        .into(),
                )
            }
            _ => Err(format!("{self:?} does not accept {inputs:?}")),
        }
    }
}
