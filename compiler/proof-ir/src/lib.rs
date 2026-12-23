//! Lean export data awaiting kernel checks. Handles are local to one import.
//! No declaration here is trusted, even if its axiom set is empty.

mod export;
mod frontend;
mod goal;
mod graph;
mod import;
mod inductive;
mod kernel;
#[cfg(feature = "files")]
mod module;
mod primitive;
mod record;
mod search;
pub use search::{LemmaMatch, SearchGoal};
mod state;
pub use state::{LocalBinding, ProofState, SearchPremise, SearchReport, WorkerHint};
pub mod vc;
#[cfg(feature = "files")]
pub use module::{
    Bundle, BundleInput, BundleOrigins, BundleSession, BundleStats, Entry, LoadLimits, Module,
    RootManifest, bundle, bundle_with_origins, pack,
};
mod query;
mod trust;
#[cfg(feature = "files")]
pub use trust::package_source;
pub use trust::{Authority, Grant, PackageSource, ProofConfig};

use indexmap::{IndexMap, IndexSet};
use serde::Deserialize;

pub use frontend::{
    Claim, ClaimEvidence, DependentEquation, Equation, EquationEvidence, IndexedProof, Local,
    ParameterSort, ParsedProof, Proof, ProofBranch, ProofCall, ProofError, ProofItem, ProofPath,
    ProofSource, ProofSplit, ProofType, SearchOptions, StepKind, emit_proof, parse_proof,
    parse_proof_decl,
};
pub use goal::{Goal, Solution, Term};
pub use graph::{Component, DeclarationGraph, Digest, Node, QualifiedName};
pub use inductive::{
    Application, ComparisonRequest, DataSort, FunctionOp, FunctionParameter, FunctionType,
    GenericEquation, GenericSymbol, LeanAssist, LeanGoal, ListBody, ListBranch, ListConstructor,
    ListEnvironment, ListField, ListIndex, ListIndexKind, ListPredicate, NAT_CONSTRUCTORS,
    NatDefinition, NatFold, NatPredicate, NatStep, NatTail, NatTerm, PredicateConstructor,
    ProofStepLocation, Refinement, SourceFunction, StepEvent, Symbol, UnaryBody, UnaryConstructor,
    UnaryEquation, UnarySymbol, UnaryTerm, emit_list, emit_unary, emit_unary_definition,
    emit_vector, emit_vector_head, emit_vector_head_implicit,
};
pub use kernel::{
    AxiomPolicy, AxiomReport, Checked, Checker, Cost, DeclarationCost, DiagnosticSurvey,
    GenericComparison, Library, LibraryBudget, LibraryUsage, Limit, Profile, ProofOptions, Trial,
};
pub use query::{Dependencies, Statistics};

#[derive(Debug, Clone, Deserialize, serde::Serialize)]
pub struct Metadata {
    pub lean: Lean,
    pub exporter: Exporter,
    pub format: Format,
}

impl Metadata {
    fn airr() -> Self {
        Self {
            exporter: Exporter {
                name: env!("CARGO_PKG_NAME").into(),
                version: env!("CARGO_PKG_VERSION").into(),
            },
            lean: Lean {
                version: "4.37.0-rc2".into(),
                githash: "97c12b4b3a30da846df0acb6ea9bedffa21428ea".into(),
            },
            format: Format {
                version: "3.1.0".into(),
            },
        }
    }
}

#[derive(Debug, Clone, Deserialize, serde::Serialize)]
pub struct Lean {
    pub version: String,
    pub githash: String,
}

#[derive(Debug, Clone, Deserialize, serde::Serialize)]
pub struct Exporter {
    pub name: String,
    pub version: String,
}

#[derive(Debug, Clone, Deserialize, serde::Serialize)]
pub struct Format {
    pub version: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NameId(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct LevelId(usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExprId(usize);

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum Name {
    Anonymous,
    Str(NameId, Box<str>),
    Num(NameId, u64),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Level {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

#[derive(Debug, Clone, Copy, Deserialize, serde::Serialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "camelCase")]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Binder {
    pub name: NameId,
    pub info: BinderInfo,
    pub domain: ExprId,
    pub body: ExprId,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    BVar(u64),
    Sort(LevelId),
    Const(NameId, Box<[LevelId]>),
    App(ExprId, ExprId),
    Lam(Binder),
    Forall(Binder),
    Let {
        name: NameId,
        ty: ExprId,
        value: ExprId,
        body: ExprId,
    },
    Proj {
        type_name: NameId,
        index: u64,
        value: ExprId,
    },
    /// Decimal digits, without a machine word limit.
    Nat(Box<str>),
    Str(Box<str>),
}

#[derive(Debug, Clone, Deserialize, serde::Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Debug, Clone, Deserialize, serde::Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub enum Safety {
    Safe,
    #[serde(rename = "unsafe")]
    Unchecked,
    Partial,
}

#[derive(Debug, Clone, Deserialize, serde::Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

#[derive(Debug, Clone)]
pub struct Rule {
    pub ctor: NameId,
    pub num_fields: u64,
    pub rhs: ExprId,
}

#[derive(Debug, Clone)]
pub enum Kind {
    Axiom {
        is_unsafe: bool,
    },
    Definition {
        value: ExprId,
        hints: Hints,
        safety: Safety,
        all: Vec<NameId>,
    },
    Opaque {
        value: ExprId,
        is_unsafe: bool,
        all: Vec<NameId>,
    },
    Theorem {
        value: ExprId,
        all: Vec<NameId>,
    },
    Quotient(QuotKind),
    Inductive {
        num_params: u64,
        num_indices: u64,
        num_nested: u64,
        is_rec: bool,
        is_reflexive: bool,
        is_unsafe: bool,
        all: Vec<NameId>,
        ctors: Vec<NameId>,
    },
    Constructor {
        induct: NameId,
        index: u64,
        num_params: u64,
        num_fields: u64,
        is_unsafe: bool,
    },
    Recursor {
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        k: bool,
        is_unsafe: bool,
        all: Vec<NameId>,
        rules: Vec<Rule>,
    },
}

#[derive(Debug, Clone)]
pub struct Declaration {
    pub line: usize,
    pub name: NameId,
    pub level_params: Vec<NameId>,
    pub ty: ExprId,
    pub kind: Kind,
}

impl Declaration {
    pub fn value(&self) -> Option<ExprId> {
        match self.kind {
            Kind::Definition { value, .. }
            | Kind::Opaque { value, .. }
            | Kind::Theorem { value, .. } => Some(value),
            _ => None,
        }
    }

    pub fn roots(&self) -> impl Iterator<Item = ExprId> {
        let rules = match &self.kind {
            Kind::Recursor { rules, .. } => rules.as_slice(),
            _ => &[],
        };
        std::iter::once(self.ty)
            .chain(self.value())
            .chain(rules.iter().map(|r| r.rhs))
    }
}

/// One Lean inductive block. Its members have to be checked together.
#[derive(Debug, Clone)]
pub struct Group {
    pub types: Vec<NameId>,
    pub ctors: Vec<NameId>,
    pub recs: Vec<NameId>,
}

#[derive(Debug)]
pub struct Pending {
    pub metadata: Metadata,
    names: IndexSet<Name>,
    levels: Vec<Level>,
    exprs: Vec<Expr>,
    declarations: IndexMap<NameId, Declaration>,
    groups: Vec<Group>,
    group_index: std::sync::OnceLock<std::collections::HashMap<NameId, usize>>,
    dependency_index: Option<std::sync::Mutex<graph::DependencyIndex>>,
}

impl Pending {
    pub fn name(&self, id: NameId) -> &Name {
        &self.names[id.0]
    }

    pub fn level(&self, id: LevelId) -> &Level {
        &self.levels[id.0]
    }

    pub fn expr(&self, id: ExprId) -> &Expr {
        &self.exprs[id.0]
    }

    pub fn declaration(&self, name: NameId) -> Option<&Declaration> {
        self.declarations.get(&name)
    }

    pub fn declarations(&self) -> impl Iterator<Item = &Declaration> {
        self.declarations.values()
    }

    fn group(&self, member: NameId) -> Option<&Group> {
        let map = self.group_index.get_or_init(|| {
            self.groups
                .iter()
                .enumerate()
                .flat_map(|(i, g)| g.members().map(move |&n| (n, i)))
                .collect()
        });
        self.groups.get(*map.get(&member)?)
    }

    pub fn groups(&self) -> &[Group] {
        &self.groups
    }

    /// Lookup by unescaped, dot-separated string components. For numeric or
    /// quoted components use the structured name from a declaration or term.
    pub fn find(&self, path: &str) -> Option<&Declaration> {
        let id = path.split('.').try_fold(NameId(0), |pre, s| {
            self.names
                .get_index_of(&Name::Str(pre, s.into()))
                .map(NameId)
        })?;
        self.declaration(id)
    }

    /// Canonical numeric components in diagnostic requests denote Name.num.
    /// Never change the string-only resolution used by evidence APIs.
    pub fn diagnostic_root(&self, path: &str) -> Option<&Declaration> {
        let id = path.split('.').try_fold(NameId(0), |pre, s| {
            let part = match s.parse::<u64>() {
                Ok(n) if n.to_string() == s => Name::Num(pre, n),
                _ => Name::Str(pre, s.into()),
            };
            self.names.get_index_of(&part).map(NameId)
        })?;
        self.declaration(id)
    }

    pub fn display_name(&self, mut id: NameId) -> String {
        let mut parts = Vec::new();
        loop {
            match self.name(id) {
                Name::Anonymous => break,
                Name::Str(pre, s) => {
                    parts.push(if s.contains('.') || s.parse::<u64>().is_ok() {
                        format!("«{s}»")
                    } else {
                        s.to_string()
                    });
                    id = *pre;
                }
                Name::Num(pre, n) => {
                    parts.push(n.to_string());
                    id = *pre;
                }
            }
        }
        parts.reverse();
        parts.join(".")
    }
}
