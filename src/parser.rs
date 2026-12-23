mod arguments;
pub(crate) use arguments::DirectCall;
mod attributes;
mod constants;
mod contracts;
pub(crate) use constants::{ConstLiteral, ConstParameter};
pub(crate) use contracts::{
    Application, Clause, Contract, ContractSearch, ContractStep, ContractTactic, Exact, ExactArg,
};
mod enums;
mod list_predicate;
mod format;
mod items;
#[cfg(feature = "compiler")]
mod plugin_items;
mod lexer;
mod markers;
mod query;
pub(crate) mod samples;
pub(crate) mod resources;
mod refinements;
pub(crate) use refinements::Refinement;
// The checker resolves each subscript once it knows the selector type.
pub(crate) const QUERY_ROWS: &str = "#query_rows";
pub(crate) const QUERY_COLUMNS: &str = "#query_columns";
pub use markers::{MarkerLifetimes, TypeAlias};
mod airr {
    airr_embed::compiler_modules!();
}
use airr::token_text;
#[cfg(feature = "compiler")]
pub(crate) use lexer::format_spans;
pub(crate) use lexer::{Kind, TokenSpan, spans};
mod templates;
mod traits;
use crate::diagnostic::{Diagnostic, Position};
use crate::value::{NativeType, Operator, PrintMacro, Ty, Value};
use std::collections::HashSet;
use std::rc::Rc;
use winnow::prelude::*;
use winnow::token::any;

#[derive(Clone, Copy, Debug)]
struct Token<'a> {
    kind: Kind,
    text: &'a str,
    pos: Position,
    start: usize,
}

impl<'a> Token<'a> {
    fn tuple_index(self) -> Option<&'a str> {
        let digits = self.text.strip_prefix('.')?;
        (self.kind == Kind::Number
            && !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit()))
        .then_some(digits)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LogicalOp {
    And,
    Or,
}

impl LogicalOp {
    pub fn symbol(self) -> &'static str {
        match self {
            Self::And => "&&",
            Self::Or => "||",
        }
    }
}

/// Nodes are in evaluation order. Each number borrows its original digits.
#[derive(Clone)]
pub enum Expr<'a> {
    Move(&'a str),
    Await,
    Propagate,
    Raise,
    Return,
    RequireExit,
    Panic,
    #[cfg(feature = "ts")]
    TsCall {
        target: crate::ts::Target,
        inputs: Vec<&'a str>,
        output: TypeName,
    },
    RustBlock {
        body: &'a str,
        #[cfg(feature = "compiler")]
        start: Position,
        inputs: Option<Vec<(&'a str, bool)>>,
        output: Option<TypeName>,
    },
    Try {
        body: Vec<Statement<'a>>,
        error_type: Option<TypeName>,
        arms: Vec<MatchArm<'a>>,
    },
    Tuple(usize),
    Usize(&'a str),
    TypedNumber(Value),
    Number {
        digits: &'a str,
        negative: bool,
    },
    Text(String),
    OwnedText(String),
    Name(String),
    Specialize {
        name: String,
        types: Vec<TypeName>,
    },
    // A dotted path may name a module item. When the root is a local,
    // use exactly the same projection nodes as the corresponding '$' path.
    DottedName {
        name: String,
        projection: Vec<(Expr<'a>, Position)>,
    },
    Next,
    Break,
    Callee {
        name: Rc<str>,
        dotted: bool,
    },
    Closure(Rc<Closure<'a>>),
    Invoke(Vec<Argument<'a>>),
    Format {
        plan: crate::value::FormatPlan,
        slots: Vec<usize>,
        count: usize,
        output: Option<PrintMacro>,
    },
    Expand {
        name: String,
        input: MacroInput<'a>,
    },
    Const {
        body: Vec<Statement<'a>>,
        assertion: bool,
    },
    ConstSelect {
        selector: Box<Statement<'a>>,
        arms: Vec<(Option<ConstLiteral>, Vec<Statement<'a>>)>,
        discard: bool,
    },
    ConstFor {
        element: &'a str,
        bounds: Box<[Statement<'a>; 2]>,
        body: Vec<Statement<'a>>,
    },
    Array {
        count: usize,
        repeat: Option<Box<Statement<'a>>>,
    },
    If {
        yes: Vec<Statement<'a>>,
        no: Option<Vec<Statement<'a>>>,
    },
    Match(Vec<MatchArm<'a>>),
    While {
        condition: Vec<(Expr<'a>, Position)>,
        body: Vec<Statement<'a>>,
    },
    For {
        element: &'a str,
        body: Vec<Statement<'a>>,
    },
    Unary(Operator),
    Binary(Operator),
    ColumnStart {
        len: usize,
        expected: Option<TypeName>,
    },
    Column(&'a str),
    ColumnLiteral(usize),
    ColumnBinary(Operator),
    Logical {
        op: LogicalOp,
        rhs: Box<Statement<'a>>,
    },
    // Contract-only operators. The right side of an implication can
    // use its premise to justify reads such as xs[i].
    Implies(Vec<(Expr<'a>, Position)>),
    Iff,
    Exists {
        var: &'a str,
        domain: Vec<(Expr<'a>, Position)>,
        goal: Vec<(Expr<'a>, Position)>,
    },
    Range,
    Field(&'a str),
    QuerySource(usize),
    QueryWrite(&'static str),
    IndexBase(usize),
    Index {
        range: bool,
    },
    ArgumentValue(usize),
    Method {
        name: &'a str,
        arguments: Vec<Argument<'a>>,
        types: Vec<TypeName>,
        expected: Option<TypeName>,
        field_first: bool,
    },
    Call {
        name: Rc<str>,
        dotted: bool,
        arguments: Vec<Argument<'a>>,
        types: Vec<TypeName>,
        expected: Option<TypeName>,
    },
}

#[derive(Clone)]
pub struct TuplePattern<'a> {
    pub constructor: Option<String>,
    pub fields: Vec<(&'a str, Position, bool)>,
    pub null_fields: Vec<usize>,
    pub pos: Position,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BindingKind {
    Declare,
    Update,
    Let,
}

#[derive(Clone)]
pub struct Statement<'a> {
    pub binding: Option<(&'a str, Position)>,
    pub binding_kind: BindingKind,
    pub pattern: Option<TuplePattern<'a>>,
    pub reference: bool,
    /// For an assignment to a field, element or slice, the expression naming the place.
    pub destination: Vec<(Expr<'a>, Position)>,
    pub annotation: Option<TypeName>,
    pub expression: Vec<(Expr<'a>, Position)>,
}

impl<'a> Statement<'a> {
    pub fn discards_value(&self) -> bool {
        self.binding.is_some()
    }

    pub(crate) fn position(&self) -> Option<Position> {
        self.binding
            .map(|(_, pos)| pos)
            .or_else(|| self.pattern.as_ref().map(|pattern| pattern.pos))
            .or_else(|| self.destination.first().map(|(_, pos)| *pos))
            .or_else(|| {
                self.expression
                    .iter()
                    .map(|(_, pos)| *pos)
                    .min_by_key(|p| (p.line, p.column))
            })
    }

    pub fn from_expression(expression: Vec<(Expr<'a>, Position)>) -> Self {
        Self {
            binding: None,
            binding_kind: BindingKind::Declare,
            pattern: None,
            reference: false,
            destination: vec![],
            annotation: None,
            expression,
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Access {
    #[default]
    Read,
    Mut,
    Receiver,
}

#[derive(Clone, Default)]
pub struct Argument<'a> {
    pub label: Option<&'a str>,
    pub access: Access,
}

pub struct Parameter<'a> {
    pub name: &'a str,
    pub ty: Option<TypeName>,
    pub mutable: bool,
    pub reference: bool,
    pub default: Option<Box<DefaultArgument>>,
}

pub enum DefaultArgument {
    /// Solve length(vector) = n + offset for a leading implicit Nat.
    VectorLength { vector: usize, offset: i64 },
    Integer(i64),
    Float(f64),
    Bool(bool),
    Text(String),
    EmptyVector(crate::value::Element),
}

pub struct Closure<'a> {
    /// Trailing mutable parameters supplied by the lexical capture list.
    pub writable_captures: usize,
    pub moving: bool,
    pub parameters: Vec<Parameter<'a>>,
    pub returns: Option<TypeName>,
    pub body: Vec<Statement<'a>>,
    pub source: &'a str,
    pub pos: Position,
}

#[derive(Clone)]
pub struct MacroInput<'a> {
    pub repeat: bool,
    pub expressions: Vec<Vec<(Expr<'a>, Position)>>,
}

pub struct Template<'a> {
    pub name: &'a str,
    pub public: bool,
    pub repeat: bool,
    pub callee: String,
    pub splices: Vec<usize>,
    pub pos: Position,
}

#[derive(Default)]
pub struct Parsed<'a> {
    pub statements: Vec<Statement<'a>>,
}

pub struct TestCase<'a> {
    pub is_async: bool,
    pub returns: Option<TypeName>,
    pub name: &'a str,
    pub pos: Position,
    pub ignored: bool,
    pub doc: bool,
    pub expected_error: Option<&'a str>,
    pub imports: Vec<Import<'a>>,
    pub body: Result<Vec<Statement<'a>>, Diagnostic>,
}

#[derive(Clone, PartialEq, Eq)]
pub enum ReturnOrigins {
    Value,
    Static,
    Parameters(Vec<usize>),
}

impl ReturnOrigins {
    pub fn is_reference(&self) -> bool {
        !matches!(self, Self::Value)
    }

    pub fn is_static(&self) -> bool {
        matches!(self, Self::Static)
    }

    pub fn parameters(&self) -> &[usize] {
        match self {
            Self::Parameters(indices) => indices,
            Self::Value | Self::Static => &[],
        }
    }
}

#[derive(Default)]
pub struct SignaturePositions {
    #[cfg(feature = "analysis")]
    pub names: Vec<Position>,
    #[cfg(feature = "analysis")]
    pub close: Option<Position>,
}

pub struct Function<'a> {
    #[cfg(feature = "analysis")]
    pub positions: SignaturePositions,
    pub contract: Contract<'a>,
    pub is_async: bool,
    pub const_only: bool,
    #[cfg(feature = "cpp-codegen")]
    pub extern_c: bool,
    pub allow_panic: bool,
    pub no_alloc: bool,
    pub pure: bool,
    pub name: &'a str,
    pub pos: Position,
    pub generics: Vec<&'a str>,
    pub const_parameters: Vec<ConstParameter<'a>>,
    pub bounds: Vec<(&'a str, TraitRef)>,
    pub public: bool,
    pub tile: bool,
    pub parameters: Vec<Parameter<'a>>,
    pub returns: Option<TypeName>,
    pub return_origins: ReturnOrigins,
    pub marker_lifetimes: MarkerLifetimes,
    pub raises: Option<Vec<String>>,
    pub infer_raises: bool,
    pub body: Vec<Statement<'a>>,
}

impl Function<'_> {
    pub(crate) fn is_module_export(&self) -> bool {
        self.public && !self.const_only
    }

    pub fn is_indexed(&self) -> bool {
        self.parameters
            .iter()
            .filter_map(|p| p.ty.as_ref())
            .chain(&self.returns)
            .any(|t| t.indexed_parts().is_some())
    }

    pub fn is_generic(&self) -> bool {
        !self.generics.is_empty()
            || !self.const_parameters.is_empty()
            || self.is_indexed()
            || self.contract.implicit.is_some_and(|(n, _)| {
                self.parameters.iter().filter_map(|p| p.ty.as_ref())
                    .chain(&self.returns).any(|t| t.uses_bound(n))
            })
            || self.parameters.iter().any(|p| self.is_nat_bound(p))
    }

    pub fn is_nat_bound(&self, p: &Parameter<'_>) -> bool {
        p.ty.as_ref().is_some_and(TypeName::is_nat)
            && self
                .parameters
                .iter()
                .filter_map(|p| p.ty.as_ref())
                .chain(&self.returns)
                .any(|t| t.uses_bound(p.name))
    }

    pub fn boxed_sources(&self) -> Option<Vec<usize>> {
        let (_, sources) = self.returns.as_ref()?.boxed_trait()?;
        sources
            .iter()
            .map(|name| self.parameters.iter().position(|p| p.name == name))
            .collect()
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum TypeName {
    Const(ConstLiteral),
    NatLiteral(String),
    Named(String),
    SourcedRef {
        sources: Vec<String>,
        item: Box<TypeName>,
    },
    Dyn {
        name: String,
        sources: Vec<String>,
    },
    Tuple(Vec<TypeName>),
    Applied {
        constructor: String,
        arguments: Vec<TypeName>,
    },
}

impl TypeName {
    pub(crate) fn uses_bound(&self, name: &str) -> bool {
        if let Some((_, n)) = self.bounded_parts() {
            return n.any_name(&|s| s == name);
        }
        match self {
            Self::Tuple(args)
            | Self::Applied {
                arguments: args, ..
            } => args.iter().any(|t| t.uses_bound(name)),
            _ => false,
        }
    }

    pub fn bounded_parts(&self) -> Option<(&str, &Self)> {
        if let Self::Applied {
            constructor,
            arguments,
        } = self
            && let [
                Self::Applied {
                    constructor: marker,
                    arguments: indices,
                },
            ] = arguments.as_slice()
            && marker == "#index"
            && let [bound] = indices.as_slice()
        {
            return Some((constructor, bound));
        }
        None
    }

    pub fn indexed_parts(&self) -> Option<(&str, &Self, &Self)> {
        if let Self::Applied {
            constructor,
            arguments,
        } = self
            && let [
                item,
                Self::Applied {
                    constructor: marker,
                    arguments: indices,
                },
            ] = arguments.as_slice()
            && marker == "#index"
            && let [length] = indices.as_slice()
        {
            return Some((constructor, item, length));
        }
        None
    }

    pub fn is_nat(&self) -> bool {
        matches!(self, Self::Named(s) if s == "Nat")
    }

    pub(crate) fn referent(&self) -> Option<&TypeName> {
        if let Self::Applied {
            constructor,
            arguments,
        } = self
            && matches!(constructor.as_str(), "Ref" | "std::borrow::Ref")
            && let [item] = arguments.as_slice()
        {
            return Some(item);
        }
        None
    }

    pub fn boxed_trait(&self) -> Option<(&str, &[String])> {
        if let Self::Applied {
            constructor,
            arguments,
        } = self
            && matches!(constructor.as_str(), "Box" | "std::boxed::Box")
            && let [Self::Dyn { name, sources }] = arguments.as_slice()
        {
            return Some((name, sources));
        }
        None
    }

    pub fn any_name(&self, predicate: &impl Fn(&str) -> bool) -> bool {
        match self {
            Self::Const(_) | Self::NatLiteral(_) | Self::Dyn { .. } => false,
            Self::SourcedRef { item, .. } => item.any_name(predicate),
            Self::Named(name) => predicate(name),
            Self::Tuple(arguments) | Self::Applied { arguments, .. } => {
                arguments.iter().any(|a| a.any_name(predicate))
            }
        }
    }
}

impl std::fmt::Display for TypeName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some((name, bound)) = self.bounded_parts() {
            return write!(f, "{name}({bound})");
        }
        if let Some((name, item, index)) = self.indexed_parts() {
            return write!(f, "{name}<{item}>({index})");
        }
        match self {
            TypeName::Const(value) => write!(f, "{value}"),
            TypeName::Named(name) | TypeName::NatLiteral(name) => f.write_str(name),
            TypeName::SourcedRef { sources, item } => write!(f, "ref[{}] {item}", sources.join(", ")),
            TypeName::Dyn { name, sources } => {
                write!(f, "dyn {name}")?;
                if !sources.is_empty() {
                    write!(f, " + ref[{}]", sources.join(", "))?;
                }
                Ok(())
            }
            TypeName::Tuple(items) => {
                let body = items
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                write!(f, "({body}{})", if items.len() == 1 { "," } else { "" })
            }
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "#sum" => f.write_str(
                &arguments
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" + "),
            ),
            TypeName::Applied {
                constructor,
                arguments,
            } => write!(
                f,
                "{constructor}<{}>",
                arguments
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}
pub struct Predicate<'a> {
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    pub family: PredicateFamily<'a>,
}

pub enum PredicateFamily<'a> {
    Nat(airr_proof_ir::NatPredicate<'a>),
    Lists(airr_proof_ir::ListPredicate),
}

impl<'a> PredicateFamily<'a> {
    pub fn as_nat(&self) -> Option<&airr_proof_ir::NatPredicate<'a>> {
        match self {
            Self::Nat(p) => Some(p),
            Self::Lists(_) => None,
        }
    }

    pub fn constructor(&self, name: &str) -> Option<usize> {
        match self {
            Self::Nat(p) => p.constructors.iter().position(|c| c.name() == name),
            Self::Lists(p) => p.constructors.iter().position(|c| c.name == name),
        }
    }

    pub fn check(&self, path: &str) -> anyhow::Result<()> {
        match self {
            Self::Nat(p) => p.check(path),
            Self::Lists(p) => p.check(path),
        }
    }

    pub fn emit(&self, path: &str) -> anyhow::Result<String> {
        match self {
            Self::Nat(p) => p.emit(path),
            Self::Lists(p) => p.emit(path),
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct StructuralDerives {
    pub partial_eq: bool,
    pub eq: bool,
    pub hash: bool,
}

impl StructuralDerives {
    pub fn any(self) -> bool {
        self.partial_eq || self.eq || self.hash
    }

    pub fn names(self) -> impl Iterator<Item = &'static str> {
        [
            (self.partial_eq, "PartialEq"),
            (self.eq, "Eq"),
            (self.hash, "Hash"),
        ]
        .into_iter()
        .filter_map(|(enabled, name)| enabled.then_some(name))
    }

    pub fn rust(self) -> String {
        if self.any() {
            format!(
                "#[derive({})]\n",
                self.names().collect::<Vec<_>>().join(", ")
            )
        } else {
            String::new()
        }
    }
}

pub struct Enum<'a> {
    /// Tag of the successor constructor for a length-indexed data family.
    pub successor: Option<usize>,
    pub derive_clone: bool,
    pub derive_copy: bool,
    pub structural: StructuralDerives,
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    pub parameters: Vec<&'a str>,
    pub variants: Vec<(&'a str, Vec<TypeName>)>,
}

#[derive(Clone)]
pub struct MatchArm<'a> {
    pub implicit_fallback: bool,
    pub variant: String,
    pub bindings: Vec<&'a str>,
    pub null_fields: Vec<usize>,
    pub references: Vec<usize>,
    pub pos: Position,
    pub body: Vec<Statement<'a>>,
}

pub struct ProofField<'a> {
    pub name: &'a str,
    pub claim: FieldClaim<'a>,
    pub index: &'a str,
    pub pos: Position,
}

pub enum FieldClaim<'a> {
    Predicate(String),
    Below(&'a str),
}

impl<'a> Struct<'a> {
    pub fn nat_bound(&self) -> Option<&'a str> {
        match self.proof_field.as_ref()?.claim {
            FieldClaim::Below(bound) => Some(bound),
            FieldClaim::Predicate(_) => None,
        }
    }
}

pub struct Struct<'a> {
    pub(crate) invariants: Vec<Clause<'a>>,
    // A logical view computed from the fields. It adds no runtime storage.
    pub(crate) sequence_model: Option<contracts::Nodes<'a>>,
    // A refinement has one private payload. Tests are declaration
    // metadata and never become fields in the runtime layout.
    pub refinement: Option<Refinement>,
    // Kept separately so erased evidence never acquires a runtime field index.
    pub proof_field: Option<ProofField<'a>>,
    pub derive_clone: bool,
    pub derive_copy: bool,
    pub structural: StructuralDerives,
    pub parameters: Vec<&'a str>,
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    pub positional: bool,
    pub private_fields: Vec<usize>,
    pub fields: Vec<(String, TypeName, Position)>,
}

pub struct Trait<'a> {
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    // Parent paths for static operations and proof members.
    pub parents: Vec<String>,
    pub parameters: Vec<&'a str>,
    pub required_parameters: usize,
    pub associated: Vec<Associated<'a>>,
    pub methods: Vec<TraitMethod<'a>>,
    // Proof members never occupy a runtime method slot.
    pub laws: Vec<Function<'a>>,
}

pub struct Associated<'a> {
    pub name: &'a str,
    pub bounds: Vec<TraitRef>,
    pub default: Option<Vec<TypeName>>,
}

impl Trait<'_> {
    pub(crate) fn has_single_item(&self) -> bool {
        matches!(&self.associated[..], [a] if a.name == "Item" && !self.is_effect(a))
    }

    pub fn is_effect(&self, item: &Associated<'_>) -> bool {
        let mut effects: HashSet<&str> = self
            .methods
            .iter()
            .filter_map(|m| m.function.raises.as_ref())
            .flatten()
            .filter_map(|n| n.strip_prefix("Self::"))
            .collect();
        for a in &self.associated {
            if a.default.as_ref().is_some_and(|ts| {
                ts.len() > 1 || matches!(ts.as_slice(), [TypeName::Named(n)] if n == "Never")
            }) {
                effects.insert(a.name);
            }
        }
        // A default alias has the same kind at both ends, including aliases
        // whose declarations follow the method that uses them.
        loop {
            let count = effects.len();
            for a in &self.associated {
                let Some(values) = &a.default else { continue };
                for value in values {
                    if let TypeName::Named(n) = value
                        && let Some(other) = n.strip_prefix("Self::")
                    {
                        if effects.contains(a.name) {
                            effects.insert(other);
                        }
                        if effects.contains(other) {
                            effects.insert(a.name);
                        }
                    }
                }
            }
            if effects.len() == count {
                return effects.contains(item.name);
            }
        }
    }
}

pub struct TraitMethod<'a> {
    pub function: Function<'a>,
    pub provided: bool,
}

#[derive(Clone)]
pub struct TraitRef {
    pub call_signature: bool,
    pub name: String,
    pub arguments: Vec<TypeName>,
    pub equalities: Vec<(String, TypeName)>,
}

pub type GenericParameters<'a> = (Vec<&'a str>, Vec<(&'a str, TraitRef)>);

pub struct InherentImpl<'a> {
    pub generics: Vec<&'a str>,
    pub bounds: Vec<(&'a str, TraitRef)>,
    pub pos: Position,
    pub receiver: TypeName,
    pub methods: Vec<Function<'a>>,
}

pub struct TraitImpl<'a> {
    pub generics: Vec<&'a str>,
    pub bounds: Vec<(&'a str, TraitRef)>,
    pub pos: Position,
    pub trait_name: TraitRef,
    pub receiver: TypeName,
    pub associated: Vec<(&'a str, Vec<TypeName>)>,
    pub methods: Vec<Function<'a>>,
    pub laws: Vec<Function<'a>>,
}

pub struct ModuleDecl<'a> {
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    pub doc_start: usize,
    pub end_line: usize,
    pub inline: Option<SourceFile<'a>>,
}

#[derive(Clone)]
pub struct Import<'a> {
    pub path: Vec<&'a str>,
    pub alias: &'a str,
    pub public: bool,
    pub pos: Position,
    pub source: Option<String>,
    pub module_only: bool,
}

pub struct Constant<'a> {
    pub name: &'a str,
    pub public: bool,
    pub pos: Position,
    pub ty: TypeName,
    pub expression: Vec<(Expr<'a>, Position)>,
}

/// A second bound either shares the comparison or supplies its own operation.
pub struct ProofCompanion<'a> {
    pub bound: String,
    pub assignment: Option<(&'a str, String)>,
}

/// A proof-only implementation using checked operations or projections.
pub struct ProofImpl<'a> {
    pub pos: Position,
    pub class: String,
    pub parameters: Vec<(&'a str, String)>,
    pub carrier: &'a str,
    pub method: &'a str,
    pub operation: String,
    pub inputs: Vec<&'a str>,
    pub companion: Option<ProofCompanion<'a>>,
    /// Law fields and their theorems, in the order of the trait declaration.
    pub laws: Vec<(&'a str, String)>,
}

pub struct SearchRule<'a> {
    pub simp_priority: Option<u16>,
    pub set: Option<&'a str>,
    pub penalty: i64,
}

pub struct ProofDecl<'a> {
    #[cfg(feature = "compiler")]
    pub(crate) work: Option<u32>,
    #[cfg(feature = "compiler")]
    pub(crate) progress: Vec<samples::Progress>,
    #[cfg(feature = "compiler")]
    pub(crate) body_span: Option<std::ops::Range<usize>>,
    #[cfg(feature = "compiler")]
    pub(crate) planned: bool,
    pub search_rules: Vec<SearchRule<'a>>,
    pub proof: airr_proof_ir::ProofSource<'a>,
    pub positions: Vec<Position>,
    pub public: bool,
    pub pos: Position,
    pub evidence: Position,
}

#[derive(Default)]
pub struct SourceFile<'a> {
    pub disabled: bool,
    pub no_panic: bool,
    pub script: Parsed<'a>,
    pub tests: Vec<TestCase<'a>>,
    pub modules: Vec<ModuleDecl<'a>>,
    pub imports: Vec<Import<'a>>,
    pub type_aliases: Vec<TypeAlias<'a>>,
    pub constants: Vec<Constant<'a>>,
    pub assertions: Vec<(Statement<'a>, Position)>,
    pub functions: Vec<Function<'a>>,
    // Sample constructors may refer to a type declared later in this module.
    sample_tokens: Vec<(usize, Vec<Token<'a>>)>,
    pub proofs: Vec<ProofDecl<'a>>,
    // Rewrite proofs may refer to a preceding pair in this module.
    proof_duals: std::collections::BTreeMap<&'a str, &'a str>,
    pub proof_impls: Vec<ProofImpl<'a>>,
    // Resolve the inherited logical operation after imports are known.
    pub theorem_impls: Vec<TraitImpl<'a>>,
    pub predicates: Vec<Predicate<'a>>,
    // Named contract formulas have no executable body or constructor.
    pub relations: Vec<(Function<'a>, Clause<'a>)>,
    pub lemmas: Vec<Function<'a>>,
    pub templates: Vec<Template<'a>>,
    pub structs: Vec<Struct<'a>>,
    pub enums: Vec<Enum<'a>>,
    pub traits: Vec<Trait<'a>>,
    pub inherent: Vec<InherentImpl<'a>>,
    pub implementations: Vec<TraitImpl<'a>>,
    pub declared_name: Option<&'a str>,
    pub declarations: Vec<&'a str>,
    pub disabled_exports: Vec<(&'a str, &'a str)>,
    pub excluded_lines: Vec<std::ops::RangeInclusive<usize>>,
    pub remainder_chains: Vec<Position>,
}

pub(crate) const REMAINDER_PRECEDENCE: &str =
    "'%' and '*' group left to right. 'a % m * b % n' means '((a % m) * b) % n'. \
     To multiply two remainders, write '(a % m) * (b % n)'";

#[derive(Debug)]
pub struct ParseError {
    pub diagnostic: Diagnostic,
    pub incomplete: bool,
}

struct Grammar<'t, 'a> {
    contract: Option<Contract<'a>>,
    forward_structs: Option<HashSet<&'a str>>,
    in_clause: bool,
    rest: &'t [Token<'a>],
    parentheses: usize,
    body_depth: usize,
    source: &'a str,
    cfg: &'t crate::cfg::Cfg,
    testing: bool,
    excluded_lines: Vec<std::ops::RangeInclusive<usize>>,
    remainder_chains: Vec<Position>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PathContext {
    Plain,
    Expression,
    Import,
}

#[cfg(feature = "compiler")]
pub(crate) fn qualified_names(source: &str) -> std::collections::BTreeSet<&str> {
    use rustc_lexer::TokenKind;
    let mut names = std::collections::BTreeSet::new();
    let mut offset = 0;
    let mut name = None;
    let mut colon = false;
    for token in rustc_lexer::tokenize(source, rustc_lexer::FrontmatterAllowed::No) {
        let word = &source[offset..offset + token.len as usize];
        offset += word.len();
        match token.kind {
            TokenKind::Ident | TokenKind::RawIdent => {
                name = Some(word.trim_start_matches("r#"));
                colon = false;
            }
            TokenKind::Colon if colon => {
                names.extend(name.take());
                colon = false;
            }
            TokenKind::Colon => colon = true,
            TokenKind::Whitespace
            | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } => {}
            _ => {
                name = None;
                colon = false;
            }
        }
    }
    names
}

/// Candidate AirR operands in a Rust block. An explicit operand list is
/// authoritative when a macro introduces names or shadows an AirR local.
pub(crate) fn rust_operands<'a>(
    inputs: Option<&[(&'a str, bool)]>,
    body: &'a str,
) -> Vec<(&'a str, bool)> {
    if let Some(inputs) = inputs {
        return inputs.to_vec();
    }
    use rustc_lexer::{LiteralKind, TokenKind};
    let mut names = std::collections::BTreeSet::new();
    let mut offset = 0;
    for token in rustc_lexer::tokenize(body, rustc_lexer::FrontmatterAllowed::No) {
        let word = &body[offset..offset + token.len as usize];
        offset += word.len();
        match token.kind {
            TokenKind::Ident => {
                names.insert(word);
            }
            TokenKind::RawIdent => {
                names.insert(&word[2..]);
            }
            TokenKind::Literal {
                kind: LiteralKind::Str { .. } | LiteralKind::RawStr { .. },
                ..
            } => {
                // Rust formatting macros can capture an identifier inside a literal.
                let mut rest = word;
                while let Some((_, field)) = rest.split_once('{') {
                    if let Some(tail) = field.strip_prefix('{') {
                        rest = tail;
                        continue;
                    }
                    let end = field
                        .find(|c: char| c != '_' && !c.is_alphanumeric())
                        .unwrap_or(field.len());
                    if end > 0 && field[end..].starts_with(['}', ':']) {
                        names.insert(&field[..end]);
                    }
                    rest = &field[end..];
                }
            }
            _ => {}
        }
    }
    names.into_iter().map(|name| (name, false)).collect()
}

fn column_result(nodes: &[(Expr<'_>, Position)]) -> bool {
    matches!(
        nodes.last(),
        Some((Expr::Column(_) | Expr::ColumnBinary(_), _))
    )
}

// Keep scalar subexpressions in their original order so captures, borrows
// and side effects pass through the usual expression checker.
fn column_context<'a>(
    nodes: &mut Vec<(Expr<'a>, Position)>,
    start: usize,
    hint: Option<&TypeName>,
) {
    if column_result(&nodes[start..]) || matches!(nodes.last(), Some((Expr::ColumnLiteral(_), _))) {
        let len = nodes.len() - start + 1;
        if matches!(&nodes[start].0, Expr::ColumnStart { len: previous, .. } if *previous == len - 1)
        {
            return;
        }
        let pos = nodes[start].1;
        nodes.insert(
            start,
            (
                Expr::ColumnStart {
                    len,
                    expected: hint.cloned(),
                },
                pos,
            ),
        );
    }
}

fn hint_expression(nodes: &mut Vec<(Expr<'_>, Position)>, hint: Option<&TypeName>) {
    if hint.is_some() {
        column_context(nodes, 0, hint);
        let hint_tail = |body: &mut Vec<Statement<'_>>| {
            if let Some(last) = body.last_mut()
                && !last.discards_value()
            {
                hint_expression(&mut last.expression, hint);
            }
        };
        if let [(root, _)] = nodes.as_mut_slice() {
            match root {
                Expr::Const { body, assertion: false } => hint_tail(body),
                Expr::ConstSelect { arms, discard: false, .. } => {
                    for (_, body) in arms {
                        hint_tail(body);
                    }
                }
                _ => {}
            }
        }
    }
    if let Some(TypeName::Named(name)) = hint
        && let [(node, _)] = nodes.as_mut_slice()
        && let Expr::Number { digits, negative } = node
    {
        if name == "usize" && !*negative {
            *node = Expr::Usize(digits);
        } else if let Some(NativeType::Scalar(t)) = NativeType::named(name)
            && let Some(n) = Value::contextual_number(t, digits, *negative)
        {
            *node = Expr::TypedNumber(n);
        }
    }
    if let Some(hint) = hint
        && let Some((
            Expr::RustBlock { output, .. }
            | Expr::Method {
                expected: output, ..
            }
            | Expr::Call {
                expected: output, ..
            },
            _,
        )) = nodes.last_mut()
        && output.is_none()
    {
        *output = Some(hint.clone());
    }
}

pub fn parse_from_line<'a>(
    input: &'a str,
    first_line: usize,
    cfg: &crate::cfg::Cfg,
    testing: bool,
) -> Result<SourceFile<'a>, ParseError> {
    parse_tokens(
        input,
        lexer::spans(input, first_line),
        first_line,
        cfg,
        testing,
    )
}

// Tokens borrow text from the same source used by the grammar for declarations
// and closures. Both lexers pass zero-based, half-open UTF-8 byte ranges.
fn borrow_tokens(
    input: &str,
    spans: impl IntoIterator<Item = TokenSpan>,
    first_line: usize,
) -> Result<Vec<Token<'_>>, ParseError> {
    let invalid = |pos, message| ParseError {
        diagnostic: Diagnostic::new("CompilerError", pos, message),
        incomplete: false,
    };
    let mut stream = Vec::<Token>::new();
    let mut previous_end = 0;
    let mut at_end = false;
    let mut pos = Position {
        line: first_line,
        column: 1,
    };
    for TokenSpan {
        kind,
        range,
        pos: location,
    } in spans
    {
        pos = location;
        let valid_range = match kind {
            Kind::Skip => false,
            Kind::End => range == (input.len()..input.len()),
            _ => !range.is_empty(),
        };
        if at_end
            || range.start < previous_end
            || !valid_range
            || pos.column == 0
            || pos.line < first_line
        {
            return Err(invalid(pos, "invalid token span or order"));
        }
        let text = token_text::token_text(input, range.start, range.end, pos.line, pos.column)
            .map_err(|at| {
                invalid(
                    Position {
                        line: at.line,
                        column: at.column,
                    },
                    "token range is not a slice of the UTF-8 source",
                )
            })?;
        if kind == Kind::Text && !matches!(text.as_bytes(), [b'\'', .., b'\''] | [b'"', .., b'"']) {
            return Err(invalid(pos, "text token lacks matching quotes"));
        }
        stream.push(Token {
            kind,
            text,
            pos,
            start: range.start,
        });
        at_end = kind == Kind::End;
        previous_end = range.end;
    }
    if !at_end {
        return Err(invalid(pos, "token stream lacks a final End"));
    }
    Ok(stream)
}

/// Evaluate rustdoc's platform-only cfg predicates with the same target facts
/// and grammar used by AirR. Library features require the library's own config.
#[cfg(feature = "compiler")]
pub(crate) fn target_condition(input: &str) -> Option<bool> {
    let tokens = borrow_tokens(input, lexer::spans(input, 1), 1).ok()?;
    if tokens.iter().any(|t| {
        t.kind == Kind::Name
            && !matches!(
                t.text,
                "all"
                    | "any"
                    | "not"
                    | "unix"
                    | "windows"
                    | "target_os"
                    | "target_arch"
                    | "target_family"
                    | "target_env"
                    | "target_vendor"
                    | "target_endian"
                    | "target_pointer_width"
                    | "target_abi"
            )
    }) {
        return None;
    }
    let cfg = crate::cfg::Cfg::default();
    let mut grammar = Grammar {
        contract: None,
        forward_structs: None,
        in_clause: false,
        rest: &tokens,
        parentheses: 0,
        body_depth: 0,
        source: input,
        cfg: &cfg,
        testing: false,
        excluded_lines: vec![],
        remainder_chains: vec![],
    };
    let enabled = grammar.cfg_condition().ok()?;
    (grammar.current().kind == Kind::End).then_some(enabled)
}

pub(crate) fn parse_tokens<'a>(
    input: &'a str,
    spans: impl IntoIterator<Item = TokenSpan>,
    first_line: usize,
    cfg: &crate::cfg::Cfg,
    testing: bool,
) -> Result<SourceFile<'a>, ParseError> {
    parse_in_scope(input, spans, first_line, cfg, testing, None)
}

impl<'t, 'a> Grammar<'t, 'a> {
    fn new(
        input: &'a str,
        stream: &'t [Token<'a>],
        cfg: &'t crate::cfg::Cfg,
        testing: bool,
    ) -> Self {
        Self {
            contract: None,
            forward_structs: None,
            in_clause: false,
            rest: stream,
            parentheses: 0,
            body_depth: 0,
            source: input,
            cfg,
            testing,
            excluded_lines: Vec::new(),
            remainder_chains: Vec::new(),
        }
    }
}

pub(crate) fn parse_in_scope<'a>(
    input: &'a str,
    spans: impl IntoIterator<Item = TokenSpan>,
    first_line: usize,
    cfg: &crate::cfg::Cfg,
    testing: bool,
    shared: Option<&SourceFile<'_>>,
) -> Result<SourceFile<'a>, ParseError> {
    let stream = borrow_tokens(input, spans, first_line)?;
    let mut grammar = Grammar::new(input, &stream, cfg, testing);
    let mut file = SourceFile::default();
    let mut names = HashSet::new();
    grammar.newlines();
    file.disabled = grammar.inner_cfg(first_line, false, &mut file.no_panic)?;
    while grammar.current().kind != Kind::End {
        let start = grammar.current().start;
        let before = file.script.statements.len();
        if grammar.rest.get(1).is_some_and(|t| t.text == "!")
            && grammar.rest.get(2).is_some_and(|t| t.text == "{")
            && grammar.current().kind == Kind::Name
        {
            #[cfg(feature = "compiler")]
            grammar.plugin_items(&mut file, &mut names)?;
            #[cfg(not(feature = "compiler"))]
            return Err(grammar.error("declaration plugins require the native compiler"));
        } else {
            grammar.item(&mut file, &mut names)?;
        }
        if file.script.statements.len() == before {
            file.declarations
                .push(&input[start..grammar.current().start]);
        }
        if grammar.eat(";") {
            grammar.newlines();
            continue;
        }
        if !matches!(grammar.current().kind, Kind::Newline | Kind::End) {
            return Err(grammar.error("expected end of statement"));
        }
        grammar.newlines();
    }
    samples::resolve(input, &mut file, shared, cfg)?;
    file.excluded_lines = grammar.excluded_lines;
    file.remainder_chains = grammar.remainder_chains;
    Ok(file)
}

impl<'a> Grammar<'_, 'a> {
    fn eat(&mut self, text: &str) -> bool {
        if self.current().text != text {
            return false;
        }
        self.advance();
        true
    }

    fn identifier(&mut self) -> Result<Token<'a>, ParseError> {
        let token = self.current();
        if token.text == "`" {
            return Err(self.error("replace a setter declaration with 'fn set_name(mut x, value)'"));
        }
        if token.kind != Kind::Name {
            return Err(self.error("expected a name"));
        }
        match token.text {
            "await" => return Err(self.error(
                "'await' is reserved. Rename this identifier to 'pending' or use 'future.await' to wait",
            )),
            "true" | "false" => {
                return Err(self.error(&format!(
                    "'{}' is a boolean literal, choose another name",
                    token.text
                )));
            }
            "TRUE" => return Err(self.error("use 'true' instead of 'TRUE'")),
            "FALSE" => return Err(self.error("use 'false' instead of 'FALSE'")),
            _ => {}
        }
        self.advance();
        Ok(token)
    }

    fn path(&mut self, glob: bool) -> Result<Vec<&'a str>, ParseError> {
        self.path_segments(glob, PathContext::Plain)
    }

    fn needs_import_alias(name: &str) -> bool {
        matches!(name, "true" | "false") || name.contains(['\'', '?', '!'])
    }

    // Lean names may contain primes, '?' or '!', or coincide with a
    // boolean literal (IsEmpty.false). Keep package names and local aliases
    // ordinary identifiers. Never interpret escapes or path separators.
    fn import_segment(&mut self) -> Result<Token<'a>, ParseError> {
        let mut token = self.current();
        if token.kind != Kind::Text {
            return self.identifier();
        }
        let name = &token.text[1..token.text.len() - 1];
        if !name.starts_with(|c: char| c == '_' || c.is_alphabetic())
            || !Self::needs_import_alias(name)
            || !name
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!'))
        {
            return Err(self.error("invalid quoted import segment"));
        }
        self.advance();
        token.text = name;
        Ok(token)
    }

    fn path_segments(&mut self, glob: bool, context: PathContext) -> Result<Vec<&'a str>, ParseError> {
        let mut path = vec![self.identifier()?.text];
        loop {
            let next = self.rest.get(1).map(|token| token.text);
            let separated = match self.current().text {
                "::" => !matches!(next, Some("<" | "{")),
                "." if context == PathContext::Expression => {
                    path[0] != "self" && next != Some("await")
                        && !matches!(&path[..], [name, "MAX" | "MIN"]
                            if matches!(NativeType::named(name), Some(NativeType::Scalar(t)) if t.primitive_number()))
                }
                "." => context != PathContext::Import || next != Some("{"),
                _ => false,
            };
            if !separated {
                break;
            }
            self.advance();
            if glob && self.eat("*") {
                path.push("*");
                break;
            }
            path.push(if context == PathContext::Import {
                self.import_segment()?.text
            } else {
                self.identifier()?.text
            });
        }
        Ok(path)
    }

    fn tuple_pattern(
        &mut self,
        constructor: Option<String>,
        pos: Position,
    ) -> Result<TuplePattern<'a>, ParseError> {
        let mut pattern = TuplePattern {
            constructor,
            fields: vec![],
            null_fields: vec![],
            pos,
        };
        if !self.eat("(") {
            return Ok(pattern);
        }
        self.newlines();
        while self.current().text != ")" {
            let at = self.current().pos;
            if self.null_pattern()? {
                pattern.null_fields.push(pattern.fields.len());
                pattern.fields.push(("_", at, false));
            } else {
                let reference = self.eat("ref");
                let name = self.identifier()?;
                if name.text != "_" && pattern.fields.iter().any(|&(n, _, _)| n == name.text) {
                    return Err(self.error("duplicate pattern binding"));
                }
                pattern.fields.push((name.text, name.pos, reference));
            }
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require(")", "expected ')' after pattern bindings")?;
        Ok(pattern)
    }

    fn tuple_parameter(&mut self) -> Result<(&'a str, Statement<'a>), ParseError> {
        let start = self.current();
        let pattern = self.tuple_pattern(None, start.pos)?;
        let name = &self.source[start.start..self.current().start];
        let mut statement = Statement::from_expression(vec![(Expr::Name(name.into()), start.pos)]);
        statement.pattern = Some(pattern);
        Ok((name, statement))
    }

    fn statement(&mut self) -> Result<Statement<'a>, ParseError> {
        let root = self.current();
        if root.text == "let" && self.rest[1].text == "mut"
            && let Some(name) = self.rest.get(2).filter(|t| t.kind == Kind::Name)
        {
            return Err(self.error(&format!(
                "use '{} := ...' to declare a writable binding, then '{} = ...' to update it",
                name.text, name.text
            )));
        }
        let reference =
            self.current().text == "ref" && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name);
        let mut binding_kind = BindingKind::Declare;
        let simple_let = root.text == "let"
            && self
                .rest
                .get(1)
                .is_some_and(|t| t.kind == Kind::Name && t.text != "NULL")
            && self
                .rest
                .get(2)
                .is_some_and(|t| matches!(t.text, "=" | ":" | ":="));
        let mut pattern = if root.text == "let"
            && !simple_let
            && self
                .rest
                .get(1)
                .is_some_and(|t| t.kind == Kind::Name || t.text == "(")
        {
            self.advance();
            binding_kind = BindingKind::Let;
            let constructor = if self.current().text == "(" || self.null_pattern()? {
                None
            } else {
                Some(self.path(false)?.join("::"))
            };
            let pattern = self.tuple_pattern(constructor, root.pos)?;
            self.require("=", "expected '=' after tuple pattern")?;
            Some(pattern)
        } else {
            None
        };
        let (mut binding, annotation) = if pattern.is_some() {
            (None, None)
        } else if reference
            || simple_let
            || root.kind == Kind::Name
                && self
                    .rest
                    .get(1)
                    .is_some_and(|t| matches!(t.text, ":" | ":=" | "="))
        {
            if reference || simple_let {
                self.advance();
            }
            let name = self.identifier()?;
            let ty = self.eat(":").then(|| self.type_name()).transpose()?;
            binding_kind = if simple_let {
                self.require("=", "expected '=' after let binding")?;
                BindingKind::Let
            } else if self.eat(":=") {
                BindingKind::Declare
            } else if !reference && ty.is_none() && self.eat("=") {
                BindingKind::Update
            } else {
                return Err(self.error("expected ':=' to declare a binding"));
            };
            (Some(name), ty)
        } else {
            (None, None)
        };
        if binding.is_some() {
            self.newlines();
        }
        if let Some(name) = binding
            && self.current().text == "function"
            && self.rest.get(1).is_some_and(|t| t.text == "(")
            && self.legacy_function_body()
        {
            return Err(self.error(&format!(
                "declare this function with 'fn {}(...)'",
                name.text
            )));
        }
        let mut expression = Vec::new();
        self.expression(&mut expression, 0, 0)?;
        // A fieldless variant in a let-else pattern looks like a plain name
        // until we reach the else clause.
        if simple_let && self.current().text == "else" {
            pattern = Some(TuplePattern {
                constructor: Some(binding.take().unwrap().text.into()),
                null_fields: vec![],
                fields: vec![],
                pos: root.pos,
            });
        }
        if let Some(pat) = pattern.as_mut()
            && self.eat("else")
        {
            let at = pat.pos;
            let variant = pat
                .constructor
                .take()
                .ok_or_else(|| self.error("expected a variant before let else"))?;
            let bindings = pat.fields.iter().map(|(name, _, _)| *name).collect();
            // The successful arm yields the bound fields. A fallthrough from the
            // other arm would make those bindings unavailable in the next statement.
            pat.fields.retain(|(name, _, _)| *name != "_");
            let mut fields: Vec<_> = pat
                .fields
                .iter()
                .map(|(name, pos, _)| (Expr::Name((*name).into()), *pos))
                .collect();
            let tuple = if fields.is_empty() {
                Expr::Name("NULL".into())
            } else {
                Expr::Tuple(fields.len())
            };
            fields.push((tuple, at));
            let success = MatchArm {
                implicit_fallback: false,
                variant,
                bindings,
                null_fields: std::mem::take(&mut pat.null_fields),
                references: vec![],
                pos: at,
                body: vec![Statement::from_expression(fields)],
            };
            let mut body = self.body()?;
            body.push(Statement::from_expression(vec![(Expr::RequireExit, at)]));
            let failure = MatchArm {
                implicit_fallback: true,
                variant: "_".into(),
                bindings: vec![],
                null_fields: vec![],
                references: vec![],
                pos: at,
                body,
            };
            expression.push((Expr::Match(vec![success, failure]), at));
        }
        let mut destination = Vec::new();
        if binding.is_none() && matches!(self.current().text, "=" | ":=")
            && let Some((Expr::DottedName { projection, .. }, _)) = expression.first_mut()
        {
            // Assignment requires a local place. Expand its root before
            // checking any subscripts, whose lengths count postfix nodes.
            let path = std::mem::take(projection);
            for (i, (node, _)) in expression.iter_mut().enumerate() {
                if let Expr::IndexBase(len) = node && *len == i {
                    *len += path.len() - 1;
                }
            }
            expression.splice(..1, path);
        }
        if binding.is_none()
            && root.kind == Kind::Name
            && matches!(expression.first(), Some((Expr::Name(name), _)) if name == root.text)
            && matches!(
                expression.last(),
                Some((Expr::Field(_) | Expr::Index { .. }, _))
            )
            && matches!(self.current().text, "=" | ":=")
        {
            if self.current().text == ":=" {
                return Err(self.error("use '=' to update a field or index"));
            }
            self.advance();
            binding_kind = BindingKind::Update;
            binding = Some(root);
            destination = std::mem::take(&mut expression);
            self.newlines();
            self.expression(&mut expression, 0, 0)?;
        }
        hint_expression(&mut expression, annotation.as_ref());
        Ok(Statement {
            pattern,
            binding: binding.map(|t| (t.text, t.pos)),
            binding_kind,
            reference,
            destination,
            annotation,
            expression,
        })
    }

    fn require(&mut self, text: &str, message: &str) -> Result<(), ParseError> {
        if self.eat(text) {
            Ok(())
        } else {
            Err(self.error(message))
        }
    }

    // A call to an ordinary function named 'function' is still valid.
    fn legacy_function_body(&mut self) -> bool {
        let rest = self.rest;
        self.advance();
        let has_body =
            self.skip_group(0).is_ok() && matches!(self.current().text, "{" | "->" | "raises");
        self.rest = rest;
        has_body
    }

    fn current(&self) -> Token<'a> {
        self.rest[0]
    }

    fn advance(&mut self) {
        self.rest = &self.rest[1..];
    }

    fn newlines(&mut self) {
        while self.current().kind == Kind::Newline {
            self.advance();
        }
    }

    fn error(&self, message: &str) -> ParseError {
        let t = self.current();
        ParseError {
            diagnostic: Diagnostic::new("ParseError", t.pos, message),
            incomplete: t.kind == Kind::End,
        }
    }

    fn number_literal(&mut self, negative: bool) -> Result<Expr<'a>, ParseError> {
        let token = self.current();
        self.advance();
        let adjacent = self.current().start == token.start + token.text.len();
        if adjacent {
            let suffix = self.current().text;
            let suffix = suffix.strip_prefix('_').unwrap_or(suffix);
            if let Some(NativeType::Scalar(t)) = NativeType::named(suffix)
                && t.primitive_number()
            {
                self.advance();
                if *t == Ty::Usize && !negative {
                    return Ok(Expr::Usize(token.text));
                }
                let value = Value::typed_number(t, token.text, negative).ok_or_else(|| ParseError {
                    diagnostic: Diagnostic::new(
                        "TypeError",
                        token.pos,
                        format!("invalid {suffix} literal"),
                    ),
                    incomplete: false,
                })?;
                return Ok(Expr::TypedNumber(value));
            }
        }
        Ok(Expr::Number {
            digits: token.text,
            negative,
        })
    }

    fn expression(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        precedence: u8,
        depth: usize,
    ) -> Result<(), ParseError> {
        if self.in_clause && precedence == 0 {
            return self.proposition(out, depth);
        }
        self.program_expression(out, precedence, depth)
    }

    fn else_body(&mut self, constant: bool) -> Result<Option<Vec<Statement<'a>>>, ParseError> {
        let rest = self.rest;
        self.newlines();
        if !self.eat("else") {
            self.rest = rest;
            return Ok(None);
        }
        self.newlines();
        if self.current().text != "if" {
            return self.body().map(Some);
        }
        // Consume only the nested conditional. Any trailing operator belongs
        // to the entire chain, just as in `if ... else { if ... }`.
        self.nested_body(|g| {
            let mut out = vec![];
            if constant {
                let pos = g.current().pos;
                out.push((g.const_select(0)?, pos));
            } else {
                g.conditional(&mut out, 0)?;
            }
            Ok(vec![Statement::from_expression(out)])
        })
        .map(Some)
    }

    fn conditional(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        depth: usize,
    ) -> Result<(), ParseError> {
        let t = self.current();
        self.advance();
        if self.eat("let") {
            let mut arm = self.match_pattern()?;
            self.require("=", "expected '=' after conditional pattern")?;
            let mut subject = vec![];
            self.expression(&mut subject, 0, depth + 1)?;
            arm.body = self.body()?;
            let looping = t.text == "while";
            let other = if looping {
                vec![Statement::from_expression(vec![(Expr::Break, t.pos)])]
            } else if let Some(body) = self.else_body(false)? {
                body
            } else {
                arm.body.push(Statement::from_expression(vec![(
                    Expr::Name("NULL".into()),
                    t.pos,
                )]));
                vec![]
            };
            let fallback = MatchArm {
                implicit_fallback: true,
                null_fields: vec![],
                variant: "_".into(),
                bindings: vec![],
                references: vec![],
                pos: t.pos,
                body: other,
            };
            subject.push((Expr::Match(vec![arm, fallback]), t.pos));
            if looping {
                out.push((
                    Expr::While {
                        condition: vec![(Expr::Name("true".into()), t.pos)],
                        body: vec![Statement::from_expression(subject)],
                    },
                    t.pos,
                ));
            } else {
                out.extend(subject);
            }
        } else {
            // The opening brace ends the condition. Parenthesized
            // conditions use the ordinary grouping expression.
            let mut condition = vec![];
            self.expression(&mut condition, 0, depth + 1)?;
            if t.text == "while" {
                self.loop_contract(t.pos)?;
            }
            let body = self.body()?;
            if t.text == "while" {
                out.push((Expr::While { condition, body }, t.pos));
            } else {
                let no = self.else_body(false)?;
                out.extend(condition);
                out.push((Expr::If { yes: body, no }, t.pos));
            }
        }
        Ok(())
    }

    fn program_expression(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        precedence: u8,
        depth: usize,
    ) -> Result<(), ParseError> {
        const PREFIX_OPERAND: u8 = 11;
        if depth >= 256 {
            return Err(self.error("expression nested too deeply"));
        }
        self.newlines();
        let start = out.len();
        let t = self.current();
        match (t.kind, t.text) {
            (Kind::Name, "exists")
                if self.in_clause
                    && self.rest[1].text == "("
                    && self.rest[2..]
                        .iter()
                        .skip_while(|tok| tok.kind == Kind::Newline)
                        .nth(1)
                        .is_some_and(|tok| tok.text == "in") =>
            {
                self.advance();
                let (var, domain) = self.index_domain(depth + 1)?;
                let mut goal = vec![];
                self.proposition(&mut goal, depth + 1)?;
                self.close()?;
                out.push((Expr::Exists { var, domain, goal }, t.pos));
            }
            (Kind::Name, "comptime")
                if self.rest[1].text == "{" || self.rest[1].kind == Kind::Name =>
            {
                return Err(self.error("use 'const' instead of 'comptime'"));
            }
            (Kind::Name, "const") if self.rest[1].text == "for" => {
                self.advance();
                self.advance();
                out.push((self.const_for(depth)?, t.pos));
            }
            (Kind::Name, "const") if matches!(self.rest[1].text, "if" | "match") => {
                self.advance();
                out.push((self.const_select(depth)?, t.pos));
            }
            (Kind::Name, "const") if matches!(self.rest[1].text, "{" | "assert") => {
                self.advance();
                let assertion = self.eat("assert");
                let body = if assertion {
                    let mut condition = vec![];
                    self.expression(&mut condition, 0, depth + 1)?;
                    vec![Statement::from_expression(condition)]
                } else {
                    self.body()?
                };
                out.push((Expr::Const { body, assertion }, t.pos));
            }
            (_, ".") => {
                self.advance();
                let column = self.identifier()?;
                out.push((Expr::Column(column.text), t.pos));
            }
            (Kind::Symbol, "-" | "+") => {
                self.advance();
                self.newlines();
                if self.current().kind == Kind::Number {
                    out.push((self.number_literal(t.text == "-")?, t.pos));
                } else {
                    self.expression(out, PREFIX_OPERAND, depth + 1)?;
                    out.push((
                        Expr::Unary(if t.text == "-" {
                            Operator::Neg
                        } else {
                            Operator::Pos
                        }),
                        t.pos,
                    ));
                }
            }
            (Kind::Symbol, "!") => {
                self.advance();
                self.expression(out, PREFIX_OPERAND, depth + 1)?;
                out.push((Expr::Unary(Operator::Not), t.pos));
            }
            (Kind::Number, _) => {
                out.push((self.number_literal(false)?, t.pos));
            }
            (Kind::Name, "true" | "false" | "NULL") => {
                self.advance();
                out.push((Expr::Name(t.text.into()), t.pos));
            }
            (Kind::Name, "s" | "f")
                if self.rest.get(1).is_some_and(|next| {
                    next.kind == Kind::Text
                        && next.text.starts_with('"')
                        && next.start == t.start + 1
                }) =>
            {
                self.advance();
                let literal = self.current();
                let text = self.string_literal()?;
                let node = if t.text == "s" {
                    Expr::OwnedText(text)
                } else {
                    self.format_template(out, literal.pos, &text, vec![], None)?
                };
                out.push((node, t.pos));
            }
            (Kind::Text, _) => {
                out.push((Expr::Text(self.string_literal()?), t.pos));
            }
            (Kind::Symbol, "[") if self.rest.get(1).is_some_and(|t| t.text == "mut") => {
                out.push((Expr::Closure(self.closure(depth, t)?), t.pos));
            }
            (Kind::Symbol, "[") => self.array_literal(out, depth)?,
            (Kind::Symbol, "|") => out.push((Expr::Closure(self.closure(depth, t)?), t.pos)),
            (Kind::Name, "move") if self.rest.get(1).is_some_and(|t| t.text == "(") => {
                self.advance();
                self.open();
                let name = self.identifier()?.text;
                self.close()?;
                out.push((Expr::Move(name), t.pos));
            }
            (Kind::Name, "move") if self.rest.get(1).is_some_and(|t| t.text == "|") => {
                self.advance();
                out.push((Expr::Closure(self.closure(depth, t)?), t.pos));
            }
            (Kind::Name, "for") => {
                self.advance();
                if self.current().text != "(" {
                    return Err(self.error("expected '(' after for"));
                }
                self.open();
                let (element, pattern) = if self.current().text == "(" {
                    let (name, pattern) = self.tuple_parameter()?;
                    (name, Some(pattern))
                } else {
                    (self.identifier()?.text, None)
                };
                self.require("in", "expected 'in' after loop variable")?;
                self.expression(out, 0, depth + 1)?;
                self.close()?;
                let mut body = self.body()?;
                if let Some(pattern) = pattern {
                    body.insert(0, pattern);
                }
                out.push((Expr::For { element, body }, t.pos));
            }
            #[cfg(feature = "ts")]
            (Kind::Name, "unsafe") if self.rest.get(1).is_some_and(|t| t.text == "ts") => {
                self.advance();
                self.advance();
                self.require("(", "unsafe ts requires an explicit operand list")?;
                let mut inputs = Vec::new();
                if !self.eat(")") {
                    loop {
                        let name = self.identifier()?.text;
                        if !crate::ts::inline::operand(name) || inputs.contains(&name) {
                            return Err(self.error("invalid or duplicate TypeScript operand"));
                        }
                        inputs.push(name);
                        if self.eat(")") { break; }
                        self.require(",", "expected comma between TypeScript operands")?;
                    }
                }
                self.require("->", "unsafe ts requires an explicit result type")?;
                let output = self.type_name()?;
                self.newlines();
                let brace = self.current().pos;
                let body = crate::ts::inline::expression(self.current().text, &inputs)
                    .map_err(|why| self.error(&why))?;
                self.advance();
                let target = crate::ts::Target::Inline {
                    body,
                    lines_before: brace.line - t.pos.line,
                    column: brace.column + 1,
                };
                out.push((Expr::TsCall {target,inputs,output},t.pos));
            }
            (Kind::Name, "unsafe") if self.rest.get(1).is_some_and(|t| t.text == "rust") => {
                self.advance();
                self.advance();
                let mut inputs = None;
                if self.eat("(") {
                    let mut names = Vec::new();
                    if !self.eat(")") {
                        loop {
                            let writable = self.eat("mut");
                            let name = self.identifier()?.text;
                            if names.iter().any(|&(n, _)| n == name) {
                                return Err(self.error("duplicate Rust operand"));
                            }
                            names.push((name, writable));
                            if self.eat(")") {
                                break;
                            }
                            self.require(",", "expected comma between Rust operands")?;
                        }
                    }
                    inputs = Some(names);
                }
                let output = if self.eat("->") {
                    Some(self.type_name()?)
                } else {
                    None
                };
                self.newlines();
                let token = self.current();
                let body = token.text
                    .strip_prefix('{')
                    .and_then(|b| b.strip_suffix('}'))
                    .ok_or_else(|| self.error("expected a complete unsafe rust { ... } block"))?;
                self.advance();
                out.push((
                    Expr::RustBlock {
                        body,
                        #[cfg(feature = "compiler")]
                        start: Position { column: token.pos.column + 1, ..token.pos },
                        inputs,
                        output,
                    },
                    t.pos,
                ));
            }
            (Kind::Name, "rust") if self.rest.get(1).is_some_and(|n| n.text == "{") => {
                return Err(self.error("inline Rust requires unsafe rust { ... }"));
            }
            (Kind::Name, "return") => {
                self.advance();
                if matches!(self.current().kind, Kind::End | Kind::Newline)
                    || matches!(self.current().text, ";" | "}" | ",")
                {
                    out.push((Expr::Name("NULL".into()), t.pos));
                } else {
                    self.expression(out, 0, depth + 1)?;
                    column_context(out, start, None);
                }
                out.push((Expr::Return, t.pos));
            }
            (Kind::Name, "raise") => {
                self.advance();
                self.expression(out, 0, depth + 1)?;
                out.push((Expr::Raise, t.pos));
            }
            (Kind::Name, "try") if self.rest.get(1).is_some_and(|t| t.text == "{") => {
                self.advance();
                let body = self.body()?;
                self.newlines();
                self.require("catch", "expected catch after try block")?;
                let error = self.identifier()?;
                let error_type = if self.eat(":") {
                    Some(self.type_name()?)
                } else {
                    None
                };
                let handler = self.body()?;
                let success = Statement::from_expression(vec![(Expr::Name("#ok".into()), t.pos)]);
                let arms = vec![
                    MatchArm {
                        implicit_fallback: false,
                        null_fields: vec![],
                        references: vec![],
                        variant: "std::result::Result::Ok".into(),
                        bindings: vec!["#ok"],
                        pos: t.pos,
                        body: vec![success],
                    },
                    MatchArm {
                        implicit_fallback: false,
                        null_fields: vec![],
                        references: vec![],
                        variant: "std::result::Result::Err".into(),
                        bindings: vec![error.text],
                        pos: error.pos,
                        body: handler,
                    },
                ];
                out.push((
                    Expr::Try {
                        body,
                        error_type,
                        arms,
                    },
                    t.pos,
                ));
            }
            (Kind::Name, "match") => {
                self.advance();
                self.expression(out, 0, depth + 1)?;
                out.push((Expr::Match(self.match_arms(depth)?), t.pos));
            }
            (Kind::Name, "next" | "break")
                if !self
                    .rest
                    .get(1)
                    .is_some_and(|t| matches!(t.text, "(" | "." | "::" | "$")) =>
            {
                self.advance();
                out.push((
                    if t.text == "next" {
                        Expr::Next
                    } else {
                        Expr::Break
                    },
                    t.pos,
                ));
            }
            (Kind::Name, "if" | "while") => self.conditional(out, depth)?,
            (Kind::Name, _) => {
                let dotted = t.text != "self" && self.rest.get(1).is_some_and(|t| t.text == ".")
                    && !self.rest.get(2).is_some_and(|t| t.text == "await");
                let path_tokens = self.rest;
                let path = self.path_segments(false, PathContext::Expression)?;
                let types = self.call_type_arguments()?;
                if self.eat("!") {
                    if !types.is_empty() {
                        return Err(self.error("unexpected macro type arguments"));
                    }
                    let macro_path = path.strip_prefix(&["std","rust"]).unwrap_or(&path);
                    let node = if macro_path == ["panic"] {
                        let message = self.format_call(out, depth, "panic")?;
                        out.push((message, t.pos));
                        Expr::Panic
                    } else if macro_path == ["assert"] || path == ["std", "assert"] {
                        self.assert_call(out, depth, t.pos)?
                    } else if macro_path == ["format"] {
                        self.format_call(out, depth, "format")?
                    } else if let [name] | ["std", name] = macro_path
                        && PrintMacro::from_name(name).is_some()
                    {
                        self.format_call(out, depth, name)?
                    } else if macro_path == ["cfg"] {
                        Expr::Name(self.cfg_condition()?.to_string())
                    } else {
                        Expr::Expand {
                            name: path.join("::"),
                            input: self.macro_input(depth)?,
                        }
                    };
                    out.push((node, t.pos));
                } else if self.current().text == "("
                    || self.current().text == "{"
                        && path.last().is_some_and(|n| n.starts_with(char::is_uppercase))
                        && self.rest[1..].iter().filter(|t| t.kind != Kind::Newline)
                            .take(2).enumerate().any(|(i, t)| (i == 0 && t.text == "}") || (i == 1 && t.text == ":"))
                {
                    let name: Rc<str> = path.join("::").into();
                    out.push((
                        Expr::Callee {
                            name: name.clone(),
                            dotted,
                        },
                        t.pos,
                    ));
                    let arguments = self.call_arguments(out, depth)?;
                    out.push((
                        Expr::Call {
                            name,
                            dotted,
                            expected: None,
                            arguments,
                            types,
                        },
                        t.pos,
                    ));
                } else {
                    let name = path.join("::");
                    out.push((
                        if !types.is_empty() {
                            Expr::Specialize { name, types }
                        } else if dotted && path.len() > 1
                            && (1..path.len()).all(|i| path_tokens[2 * i - 1].text == ".")
                        {
                            let mut projection = vec![(Expr::Name(t.text.into()), t.pos)];
                            for (i, field) in path.iter().enumerate().skip(1) {
                                projection.push((Expr::Field(field), path_tokens[2 * i - 1].pos));
                            }
                            Expr::DottedName { name, projection }
                        } else {
                            Expr::Name(name)
                        },
                        t.pos,
                    ));
                }
            }
            (_, "(") => {
                self.open();
                if self.current().text == ")" {
                    out.push((Expr::Name("NULL".into()), t.pos));
                } else {
                    self.expression(out, 0, depth + 1)?;
                    if self.eat(",") {
                        let mut count = 1;
                        self.newlines();
                        while self.current().text != ")" {
                            self.expression(out, 0, depth + 1)?;
                            count += 1;
                            if !self.eat(",") {
                                break;
                            }
                            self.newlines();
                        }
                        out.push((Expr::Tuple(count), t.pos));
                    }
                }
                self.close()?;
            }
            _ => return Err(self.error("expected an expression")),
        }
        // Each pipe wraps the whole expression in one more call. Prepend the
        // callees together so long chains don't repeatedly shift earlier nodes.
        let mut pipe_callees = Vec::new();
        // Grouping starts a fresh expression. Only warn about the three
        // consecutive infix operators within the same unparenthesized chain.
        let mut after_rem = false;
        let mut after_rem_mul = false;
        loop {
            if self.parentheses > 0 {
                self.newlines();
            }
            let at = self.current().pos;
            if self.eat("?") {
                out.push((Expr::Propagate, at));
                continue;
            }
            if let Some(field) = self.current().tuple_index() {
                out.push((Expr::Field(field), at));
                self.advance();
                continue;
            }
            if self.current().text == "(" {
                let args = self.call_arguments(out, depth)?;
                out.push((Expr::Invoke(args), at));
                continue;
            }
            if matches!(self.current().text, "." | "$") {
                let field_first = self.current().text == "$";
                self.advance();
                if !field_first && self.current().text == "await" {
                    let pos = self.current().pos;
                    self.advance();
                    out.push((Expr::Await, pos));
                    continue;
                }
                let name = self.identifier()?.text;
                if !matches!(self.current().text, "(" | "::") {
                    out.push((Expr::Field(name), at));
                    continue;
                }
                let types = self.call_type_arguments()?;
                if self.current().text != "(" {
                    return Err(self.error("expected '(' after method name"));
                }
                let receiver = out.len() - start + pipe_callees.len();
                out.push((Expr::ArgumentValue(receiver), at));
                let arguments = self.call_arguments(out, depth)?;
                out.push((
                    Expr::Method {
                        name,
                        arguments,
                        types,
                        field_first,
                        expected: None,
                    },
                    at,
                ));
                continue;
            }
            if self.current().text == "[" {
                self.open();
                let receiver = out.len() - start + pipe_callees.len();
                out.push((Expr::IndexBase(receiver), at));
                let first = out.len();
                if self.current().text != "," {
                    self.expression(out, 1, depth + 1)?;
                }
                let range = self.eat("..");
                if range {
                    self.expression(out, 1, depth + 1)?;
                }
                if self.eat(",") {
                    if range {
                        out.push((Expr::Range, at));
                    }
                    let rows = out.split_off(first);
                    out.pop();
                    self.table_query(out, receiver, rows, at, depth + 1)?;
                    continue;
                }
                self.require("]", "expected ']' after vector index")?;
                self.parentheses -= 1;
                out.push((Expr::Index { range }, at));
                continue;
            }
            if precedence <= 10 && self.eat("as") {
                self.newlines();
                let Some(NativeType::Scalar(t)) = NativeType::named(self.current().text) else {
                    return Err(self.error("expected a primitive scalar type after 'as'"));
                };
                self.advance();
                out.push((Expr::Unary(Operator::ScalarCast(t.clone())), at));
                continue;
            }
            if precedence == 0 && self.eat("..") {
                self.expression(out, 1, depth + 1)?;
                out.push((Expr::Range, at));
                if self.current().text == ".." {
                    return Err(self.error("range operators cannot be chained"));
                }
                break;
            }
            let token = self.current();
            if token.text == "|"
                && self
                    .rest
                    .get(1)
                    .is_some_and(|next| next.text == ">" && next.start == token.start + 1)
            {
                if precedence > 0 {
                    break;
                }
                self.rest = &self.rest[2..];
                self.newlines();
                if pipe_callees.is_empty() {
                    column_context(out, start, None);
                }
                let left = out.len() - start + pipe_callees.len();
                pipe_callees.push(self.pipe_call(out, left, depth, at)?);
                continue;
            }
            // At the start of an expression the same two pipes introduce a closure.
            if matches!(token.text, "|" | "&")
                && self
                    .rest
                    .get(1)
                    .is_some_and(|next| next.text == token.text && next.start == token.start + 1)
            {
                let (op, level) = if token.text == "&" {
                    (LogicalOp::And, 2)
                } else {
                    (LogicalOp::Or, 1)
                };
                if level < precedence {
                    break;
                }
                self.rest = &self.rest[2..];
                let mut rhs = vec![];
                self.expression(&mut rhs, level + 1, depth + 1)?;
                out.push((
                    Expr::Logical {
                        op,
                        rhs: Box::new(Statement::from_expression(rhs)),
                    },
                    at,
                ));
                continue;
            }
            if self.in_clause && self.at_iff() {
                break;
            }
            if self.current().text == "<" && self.source[self.current().start..].starts_with("<-") {
                if let Some((Expr::Call { name, .. }, _)) = out.last() {
                    return Err(self.error(&format!(
                        "replace '{name}(x) <- value' with 'set_{name}(mut x, value)'"
                    )));
                }
                return Err(self.error("replace '<-' with ':=' to declare or '=' to update. Write '< -' for a comparison"));
            }
            if self.current().text == "%" {
                let suffix = &self.source[self.current().start..];
                if suffix.starts_with("%/%") {
                    return Err(self.error("use '/' instead of '%/%'"));
                }
                if suffix.starts_with("%%") {
                    return Err(self.error("use '%' instead of '%%'"));
                }
            }
            let (operator, level, pos) = if self.current().text == "%"
                && self.source[self.current().start..].starts_with("%*%")
            {
                if precedence > 9 {
                    break;
                }
                let pos = self.current().pos;
                self.advance();
                self.require("*", "expected '*' in '%*%'")?;
                self.require("%", "expected '%' in '%*%'")?;
                (Operator::Tensor(crate::value::TensorOp::Matmul), 9, pos)
            } else if matches!(token.text, "<" | ">")
                && self
                    .rest
                    .get(1)
                    .is_some_and(|t| t.text == token.text && t.start == token.start + 1)
            {
                // Only join adjacent brackets in expression position. Nested
                // generic types must keep their separate closing delimiters.
                if precedence > 7 {
                    break;
                }
                self.rest = &self.rest[2..];
                (
                    if token.text == "<" {
                        Operator::ShiftLeft
                    } else {
                        Operator::ShiftRight
                    },
                    7,
                    token.pos,
                )
            } else if let Ok(infix) = infix(&mut self.rest, precedence) {
                infix
            } else {
                break;
            };
            if after_rem_mul && matches!(operator, Operator::Rem) {
                self.remainder_chains.push(pos);
            }
            after_rem_mul = after_rem && matches!(operator, Operator::Mul);
            after_rem = matches!(operator, Operator::Rem);
            let rhs = out.len();
            let left_column = column_result(&out[start..]);
            self.expression(out, level + 1, depth + 1)?;
            let right_column = column_result(&out[rhs..]);
            if left_column || right_column {
                if !left_column {
                    let len = rhs - start + pipe_callees.len();
                    out.insert(rhs, (Expr::ColumnLiteral(len), out[start].1));
                } else if !right_column {
                    out.push((Expr::ColumnLiteral(out.len() - rhs), out[rhs].1));
                }
                out.push((Expr::ColumnBinary(operator), pos));
            } else {
                out.push((Expr::Binary(operator), pos));
            }
        }
        if !pipe_callees.is_empty() {
            out.splice(start..start, pipe_callees.into_iter().rev());
        }
        Ok(())
    }

    // Emit the same evaluation order and argument boundaries as f(left, ...).
    // The usual postfix loop handles '?' independently for each step.
    fn pipe_call(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        left: usize,
        depth: usize,
        pipe: Position,
    ) -> Result<(Expr<'a>, Position), ParseError> {
        let callee = self.current();
        if callee.kind != Kind::Name {
            return Err(self.error("expected a function call after '|>'"));
        }
        let name: Rc<str> = self.path_segments(false, PathContext::Expression)?.join("::").into();
        let types = self.call_type_arguments()?;
        if self.current().text != "(" {
            return Err(self.error("expected a function call after '|>'"));
        }
        out.push((Expr::ArgumentValue(left), pipe));
        let mut arguments = self.call_arguments(out, depth)?;
        arguments.insert(0, Argument::default());
        out.push((
            Expr::Call {
                name: name.clone(),
                dotted: false,
                expected: None,
                arguments,
                types,
            },
            callee.pos,
        ));
        Ok((Expr::Callee { name, dotted: false }, callee.pos))
    }

    fn call_arguments(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        depth: usize,
    ) -> Result<Vec<Argument<'a>>, ParseError> {
        let record = self.current().text == "{";
        let end = if record { "}" } else { ")" };
        let separator = if record { ":" } else { "=" };
        self.open();
        let mut arguments = vec![];
        if self.current().text != end {
            loop {
                self.newlines();
                let named = self.current().kind == Kind::Name
                    && self.rest.get(1).is_some_and(|t| t.text == separator);
                let argument_pos = self.current().pos;
                if record && !named {
                    return Err(self.error("expected a named field in record literal"));
                }
                let label = if named {
                    let name = self.identifier()?.text;
                    self.advance();
                    Some(name)
                } else {
                    None
                };
                let access = if self.eat("mut") {
                    Access::Mut
                } else {
                    Access::Read
                };
                let start = out.len();
                self.expression(out, 0, depth + 1)?;
                column_context(out, start, None);
                out.push((Expr::ArgumentValue(out.len() - start), argument_pos));
                arguments.push(Argument { label, access });
                if self.current().text != "," {
                    break;
                }
                self.advance();
                self.newlines();
                if self.current().text == end {
                    break;
                }
            }
        }
        if record {
            self.require("}", "expected '}' after record fields")?;
            self.parentheses -= 1;
        } else {
            self.close()?;
        }
        Ok(arguments)
    }

    fn call_type_arguments(&mut self) -> Result<Vec<TypeName>, ParseError> {
        let mut types = Vec::new();
        if self.eat("::") {
            self.require("<", "expected '<' before type arguments")?;
            loop {
                if let Some(value) = self.const_literal()? {
                    types.push(TypeName::Const(value));
                } else {
                    types.push(self.type_name()?);
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.require(">", "expected '>' after type arguments")?;
        }
        Ok(types)
    }

    fn parameter_default(&mut self, ty: Option<&TypeName>) -> Result<DefaultArgument, ParseError> {
        if self.eat("c") {
            self.require("(", "expected c() as the empty vector default")?;
            self.require(")", "only an empty vector can be a default")?;
            if let Some(TypeName::Applied { constructor, arguments }) = ty
                && constructor == "Vec"
                && let [TypeName::Named(item)] = arguments.as_slice()
                && let Some(NativeType::Scalar(t)) = NativeType::named(item)
                && let Some(element) = t.element()
            {
                return Ok(DefaultArgument::EmptyVector(element));
            }
            return Err(self.error("c() requires an explicit scalar or String vector parameter"));
        }
        let negative = self.current().text == "-";
        let (default, expected) = if self.current().kind == Kind::Text {
            (DefaultArgument::Text(self.string_literal()?), "String")
        } else if let Some(t) = self.rest.get(usize::from(negative))
            && t.kind == Kind::Number
            && t.text.contains(['.', 'e', 'E'])
        {
            let n = t
                .text
                .parse::<f64>()
                .ok()
                .filter(|n| n.is_finite())
                .ok_or_else(|| self.error("expected a finite f64 default"))?;
            if negative {
                self.advance();
            }
            self.advance();
            (DefaultArgument::Float(if negative { -n } else { n }), "f64")
        } else {
            match self.const_literal()? {
                Some(ConstLiteral::Bool(b)) => (DefaultArgument::Bool(b), "bool"),
                Some(ConstLiteral::Integer(n)) => {
                    let n = i64::try_from(n).map_err(|_| self.error("default is outside i64"))?;
                    (DefaultArgument::Integer(n), "i64")
                }
                None => {
                    return Err(self.error("expected a bool, i64, f64 or String literal as default"));
                }
            }
        };
        if ty.is_some_and(|ty| !matches!(ty, TypeName::Named(name) if name == expected)) {
            return Err(self.error(&format!("default literal requires a {expected} parameter")));
        }
        Ok(default)
    }

    fn parameters(&mut self, end: &str, defaults: bool, _positions: &mut SignaturePositions) -> Result<Vec<Parameter<'a>>, ParseError> {
        self.newlines();
        let mut parameters = Vec::<Parameter<'a>>::new();
        while self.current().text != end {
            let at = self.current();
            let reference = end != "|"
                && self.current().text == "ref"
                && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name);
            if reference {
                self.advance();
            }
            let mut mutable = !reference && self.eat("mut");
            let token = self.identifier()?;
            #[cfg(feature = "analysis")]
            if self.cfg.editor {
                _positions.names.push(token.pos);
            }
            let name = token.text;
            if (end != "|" || name != "_") && parameters.iter().any(|p| p.name == name) {
                let mut e = self.error("duplicate parameter");
                e.diagnostic.pos = at.pos;
                return Err(e);
            }
            let annotation = if self.eat(":") {
                if self.eat("mut") {
                    if mutable || reference {
                        return Err(self.error("duplicate mut on parameter"));
                    }
                    mutable = true;
                }
                Some(self.type_name()?)
            } else {
                None
            };
            let default = if self.eat("=") {
                if !defaults || mutable || name == "self" {
                    return Err(self.error("defaults require a by-value parameter or shared vector of a function or inherent method"));
                }
                if reference && self.current().text != "c" {
                    return Err(self.error("a shared parameter only accepts an empty vector default c()"));
                }
                Some(Box::new(self.parameter_default(annotation.as_ref())?))
            } else {
                None
            };
            parameters.push(Parameter {
                name,
                ty: annotation,
                mutable,
                reference,
                default,
            });
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        #[cfg(feature = "analysis")]
        {
            _positions.close = Some(self.current().pos);
        }
        self.require(end, &format!("expected '{end}' after parameters"))?;
        Ok(parameters)
    }

    fn closure(&mut self, depth: usize, start: Token<'a>) -> Result<Rc<Closure<'a>>, ParseError> {
        let moving = start.text == "move";
        let mut captures = Vec::new();
        if self.eat("[") {
            loop {
                self.newlines();
                self.require("mut", "expected mut in writable capture list")?;
                let name = self.identifier()?.text;
                if name == "_" || captures.contains(&name) {
                    return Err(self.error("expected a distinct local name in capture list"));
                }
                captures.push(name);
                self.newlines();
                if !self.eat(",") {
                    break;
                }
            }
            self.require("]", "expected ']' after capture list")?;
        }
        self.require("|", "expected '|' before closure parameters")?;
        let (mut parameters, pattern) = if self.current().text == "(" {
            let (name, pattern) = self.tuple_parameter()?;
            self.require("|", "expected '|' after tuple parameter")?;
            (
                vec![Parameter {
                    name,
                    ty: None,
                    reference: false,
                    mutable: false,
                    default: None,
                }],
                Some(pattern),
            )
        } else {
            (self.parameters("|", false, &mut SignaturePositions::default())?, None)
        };
        self.newlines();
        let returns = if self.eat("->") {
            Some(self.type_name()?)
        } else {
            None
        };
        let mut body = if self.current().text == "{" || returns.is_some() {
            self.body()?
        } else {
            let mut expression = Vec::new();
            self.expression(&mut expression, 0, depth + 1)?;
            vec![Statement::from_expression(expression)]
        };
        if let Some(pattern) = pattern {
            body.insert(0, pattern);
        }
        let writable_captures = captures.len();
        for name in captures {
            if parameters.iter().any(|p| p.name == name) {
                return Err(self.error("capture duplicates a closure parameter"));
            }
            parameters.push(Parameter {
                name,
                ty: None,
                reference: false,
                mutable: true,
                default: None,
            });
        }
        Ok(Rc::new(Closure {
            writable_captures,
            moving,
            parameters,
            returns,
            body,
            source: self.source[start.start..self.current().start].trim_end(),
            pos: start.pos,
        }))
    }

    fn open(&mut self) {
        self.parentheses += 1;
        self.advance();
        self.newlines();
    }

    fn close(&mut self) -> Result<(), ParseError> {
        self.require(")", "expected ')'")?;
        self.parentheses -= 1;
        Ok(())
    }
}

fn infix(input: &mut &[Token<'_>], precedence: u8) -> winnow::Result<(Operator, u8, Position)> {
    any.verify_map(|t: Token| {
        let (op, level) = binary(t.text)?;
        (level >= precedence).then_some((op, level, t.pos))
    })
    .parse_next(input)
}

fn binary(text: &str) -> Option<(Operator, u8)> {
    use Operator::*;
    Some(match text {
        "==" => (Eq, 3),
        "!=" => (Ne, 3),
        "<" => (Lt, 3),
        "<=" => (Le, 3),
        ">" => (Gt, 3),
        ">=" => (Ge, 3),
        "|" => (BitOr, 4),
        "^" => (BitXor, 5),
        "&" => (BitAnd, 6),
        "+" => (Add, 8),
        "-" => (Sub, 8),
        "*" => (Mul, 9),
        "/" => (Div, 9),
        "%" => (Rem, 9),
        _ => return None,
    })
}

fn unescape(raw: &str) -> Result<String, &'static str> {
    unescape_text(raw, false)
}

fn unescape_text(raw: &str, diagnostic: bool) -> Result<String, &'static str> {
    let mut text = String::new();
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        text.push(if c == '\\' {
            match chars.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some('r') => '\r',
                // Rust's Debug escapes control characters and combining marks
                // in diagnostic strings. Keep the source language unchanged.
                Some('0') if diagnostic => '\0',
                Some('u') if diagnostic && chars.next() == Some('{') => {
                    let (hex, rest) = chars
                        .as_str()
                        .split_once('}')
                        .ok_or("invalid Unicode escape")?;
                    chars = rest.chars();
                    u32::from_str_radix(hex, 16)
                        .ok()
                        .and_then(char::from_u32)
                        .ok_or("invalid Unicode escape")?
                }
                Some(c @ ('\\' | '"' | '\'')) => c,
                _ => return Err("unknown string escape"),
            }
        } else {
            c
        });
    }
    Ok(text)
}
