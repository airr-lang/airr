//! Generate inductive declarations from checked recursive data enums.
//! The kernel recognizes the resulting schema independently of this builder.
use super::*;
use anyhow::{Context, Result, ensure};

mod application;
mod builtin;
mod claim;
mod comparison;
mod dependent;
mod domains;
mod fin;
mod hash_table;
mod hashing;
pub use application::{Application, Symbol};
mod equation;
pub use equation::{UnaryEquation, UnarySymbol};
mod list;
pub use list::{ListConstructor, emit_list};
mod fold;
pub use fold::{DataSort, GenericEquation, GenericSymbol, ListBody, ListEnvironment};
mod nat_fold;
mod nat_tail;
mod operators;
mod option;
mod permutation;
mod variant;
pub use nat_fold::{NatFold, NatStep};
pub use nat_tail::{NatDefinition, NatTail, NatTerm};
pub use permutation::{ListBranch, ListField, ListIndex, ListIndexKind, ListPredicate};
mod predicate;
mod refine;
mod sets;
mod source_function;
pub use predicate::{NatPredicate, PredicateConstructor};
pub use refine::{
    ComparisonRequest, LeanAssist, LeanGoal, ProofStepLocation, Refinement, StepEvent,
};
pub use source_function::{FunctionOp, FunctionParameter, FunctionType, SourceFunction};
mod vector;
pub use vector::{emit_vector, emit_vector_head, emit_vector_head_implicit};

#[derive(Clone, Copy)]
pub enum UnaryConstructor<'a> {
    Base(&'a str),
    Step(&'a str),
}

pub const NAT_CONSTRUCTORS: [UnaryConstructor<'static>; 2] = [
    UnaryConstructor::Base("zero"),
    UnaryConstructor::Step("succ"),
];

#[derive(Clone, Copy)]
struct UnaryIds {
    data: ExprId,
    zero: ExprId,
    succ: ExprId,
}

/// A chain of constructors over the base or the branch's bound variable.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum UnaryTerm {
    Closed(usize),
    Open(usize),
}

#[derive(Clone)]
pub enum UnaryBody {
    Constant(usize),
    NatLiteral(Box<str>),
    Function(UnaryTerm),
    Fold(NatFold),
    /// The open variable of the step branch denotes the predecessor.
    Cases {
        base: usize,
        step: UnaryTerm,
    },
}

#[derive(Clone)]
struct Builder {
    // Loaded library terms have their own budget. Limit new source terms
    // separately so a large fixed Mathlib import leaves room for the proof.
    library_terms: usize,
    // The full positional arity of a source lemma excludes quantifiers
    // introduced by its conclusion. Imported builtins only use inference.
    implicit_claims: std::collections::HashMap<String, Option<usize>>,
    source_functions: std::collections::BTreeMap<String, source_function::Template>,
    // Indexed by type-parameter slot in the current claim only.
    operators: crate::frontend::ProofOperators,
    native_operators: operators::NativeOperators,
    names: IndexSet<Name>,
    exprs: Vec<Expr>,
    declarations: IndexMap<NameId, Declaration>,
    groups: Vec<Group>,
    levels: Vec<Level>,
}

impl From<Pending> for Builder {
    fn from(env: Pending) -> Self {
        Self {
            library_terms: env.exprs.len(),
            implicit_claims: Default::default(),
            source_functions: Default::default(),
            operators: Default::default(),
            native_operators: Default::default(),
            names: env.names,
            levels: env.levels,
            exprs: env.exprs,
            declarations: env.declarations,
            groups: env.groups,
        }
    }
}

struct Signature<C, R> {
    family: NameId,
    rec: NameId,
    universes: Vec<NameId>,
    num_params: u64,
    num_indices: u64,
    is_rec: bool,
    k: bool,
    ty: ExprId,
    ctor_types: C,
    // Elimination from a multi-constructor proposition stays in Prop.
    motive_universe: Option<NameId>,
    rec_ty: ExprId,
    rules: R,
}

impl Builder {
    fn source_terms(&self) -> usize {
        self.exprs.len() - self.library_terms
    }

    fn new() -> Self {
        Self {
            library_terms: 0,
            implicit_claims: Default::default(),
            source_functions: Default::default(),
            operators: Default::default(),
            native_operators: Default::default(),
            names: IndexSet::from([Name::Anonymous]),
            exprs: vec![],
            declarations: IndexMap::new(),
            groups: vec![],
            levels: vec![Level::Zero],
        }
    }

    fn constructors(&mut self, family: NameId, labels: [&str; 2]) -> Result<[NameId; 2]> {
        ensure!(
            labels[0] != labels[1]
                && labels
                    .iter()
                    .all(|s| !s.is_empty() && *s != "rec" && !s.contains('.')),
            "constructor names must be distinct and cannot collide with the recursor"
        );
        Ok(labels.map(|s| self.name(family, s)))
    }

    fn declare(
        &mut self,
        name: NameId,
        level_params: Vec<NameId>,
        ty: ExprId,
        kind: Kind,
    ) -> Result<()> {
        ensure!(
            !self.declarations.contains_key(&name),
            "duplicate logical declaration"
        );
        self.declarations.insert(
            name,
            Declaration {
                name,
                level_params,
                ty,
                kind,
                line: 0,
            },
        );
        Ok(())
    }

    fn group(&mut self, sig: Signature<impl AsRef<[ExprId]>, impl Into<Vec<Rule>>>) -> Result<()> {
        let Signature {
            family,
            rec,
            universes,
            num_params,
            num_indices,
            is_rec,
            k,
            ty,
            ctor_types,
            motive_universe,
            rec_ty,
            rules,
        } = sig;
        let ctor_types = ctor_types.as_ref();
        let rules = rules.into();
        ensure!(
            ctor_types.len() == rules.len(),
            "expected one rule per constructor"
        );
        let ctors = rules.iter().map(|r| r.ctor).collect::<Vec<_>>();
        let group = Group {
            types: vec![family],
            ctors: ctors.to_vec(),
            recs: vec![rec],
        };
        self.declare(
            family,
            universes.clone(),
            ty,
            Kind::Inductive {
                num_params,
                num_indices,
                num_nested: 0,
                is_rec,
                is_reflexive: false,
                is_unsafe: false,
                all: vec![family],
                ctors: ctors.to_vec(),
            },
        )?;
        for (i, ctor) in ctors.into_iter().enumerate() {
            self.declare(
                ctor,
                universes.clone(),
                ctor_types[i],
                Kind::Constructor {
                    induct: family,
                    index: i as u64,
                    num_params,
                    num_fields: rules[i].num_fields,
                    is_unsafe: false,
                },
            )?;
        }
        self.declare(
            rec,
            motive_universe.into_iter().chain(universes).collect(),
            rec_ty,
            Kind::Recursor {
                num_params,
                num_indices,
                num_motives: 1,
                num_minors: rules.len() as u64,
                k,
                is_unsafe: false,
                all: vec![family],
                rules,
            },
        )?;
        self.groups.push(group);
        Ok(())
    }

    fn pending(mut self) -> Pending {
        self.take_pending()
    }

    fn take_pending(&mut self) -> Pending {
        use std::mem::take;
        Pending {
            metadata: Metadata::airr(),
            names: take(&mut self.names),
            levels: take(&mut self.levels),
            exprs: take(&mut self.exprs),
            declarations: take(&mut self.declarations),
            groups: take(&mut self.groups),
            group_index: Default::default(),
            dependency_index: None,
        }
    }

    // Give a read-only kernel request ownership of the syntax tables for
    // its duration. Keep builder state and discard request-local indices.
    fn with_pending<T>(&mut self, inspect: impl FnOnce(&Pending) -> T) -> T {
        self.with_terms(|terms| inspect(&terms.0))
    }

    fn with_terms<T>(&mut self, build: impl FnOnce(&mut crate::primitive::Terms) -> T) -> T {
        let mut terms = crate::primitive::Terms(self.take_pending());
        let result = build(&mut terms);
        self.restore_pending(terms.0);
        result
    }

    fn restore_pending(&mut self, env: Pending) {
        self.names = env.names;
        self.levels = env.levels;
        self.exprs = env.exprs;
        self.declarations = env.declarations;
        self.groups = env.groups;
    }

    fn finish(self, path: &str, extra: Option<&str>) -> Result<String> {
        let env = self.pending();
        let id = extra
            .map(|s| env.find(s).map(|d| d.name).context("missing definition"))
            .transpose()?;
        let out = env.export_groups(id)?;
        let fresh = Pending::read(out.as_bytes())?;
        fresh.check_inductive(path)?;
        if let Some(name) = extra {
            fresh.check_definition(name)?;
        }
        Ok(out)
    }

    fn name(&mut self, parent: NameId, text: &str) -> NameId {
        NameId(self.names.insert_full(Name::Str(parent, text.into())).0)
    }

    // The Init interface uses the same hygienic name for anonymous arrows.
    // Its last component is a number, distinct from the string "0".
    fn hygienic_binder(&mut self, base: &str) -> NameId {
        let mut parent = self.name(NameId(0), base);
        for component in ["_@", "_internal", "_hyg"] {
            parent = self.name(parent, component);
        }
        NameId(self.names.insert_full(Name::Num(parent, 0)).0)
    }

    fn path(&mut self, path: &str) -> Result<NameId> {
        let mut name = NameId(0);
        for part in path.split('.') {
            ensure!(!part.is_empty(), "invalid declaration name");
            name = self.name(name, part);
        }
        Ok(name)
    }

    fn chain(
        &mut self,
        term: UnaryTerm,
        zero: ExprId,
        succ: ExprId,
        var: ExprId,
    ) -> Result<ExprId> {
        let (mut value, count) = match term {
            UnaryTerm::Closed(n) => (zero, n),
            UnaryTerm::Open(n) => (var, n),
        };
        ensure!(
            self.exprs.len().saturating_add(count) < kernel::TERM_LIMIT,
            "proof term limit exceeded"
        );
        for _ in 0..count {
            value = self.node(Expr::App(succ, value));
        }
        Ok(value)
    }

    fn level(&mut self, level: Level) -> LevelId {
        let id = LevelId(self.levels.len());
        self.levels.push(level);
        id
    }

    fn node(&mut self, e: Expr) -> ExprId {
        let id = ExprId(self.exprs.len());
        self.exprs.push(e);
        id
    }

    fn apply(&mut self, head: ExprId, args: &[ExprId]) -> ExprId {
        args.iter().fold(head, |f, &x| self.node(Expr::App(f, x)))
    }

    fn binder(
        &mut self,
        name: NameId,
        domain: ExprId,
        body: ExprId,
        info: BinderInfo,
        lambda: bool,
    ) -> ExprId {
        let b = Binder {
            name,
            domain,
            body,
            info,
        };
        self.node(if lambda {
            Expr::Lam(b)
        } else {
            Expr::Forall(b)
        })
    }

    fn pi(&mut self, name: NameId, domain: ExprId, body: ExprId) -> ExprId {
        self.binder(name, domain, body, BinderInfo::Default, false)
    }
}

/// Preserve both the source path and variant order. The only erased field
/// wrapper here is the owning box already resolved by the AirR type checker.
pub fn emit_unary(path: &str, variants: [UnaryConstructor<'_>; 2]) -> Result<String> {
    emit(path, variants, None)
}

/// Include a transparent, checked definition together with its entire family.
pub fn emit_unary_definition(
    path: &str,
    variants: [UnaryConstructor<'_>; 2],
    name: &str,
    body: UnaryBody,
) -> Result<String> {
    emit(path, variants, Some((name, body)))
}

impl Builder {
    // Decimal syntax is checked here too, since an in-memory goal need
    // not have gone through the NDJSON reader.
    fn check_nat_literal(digits: &str) -> Result<()> {
        ensure!(
            digits.len() <= kernel::TERM_LIMIT,
            "natural literal digit limit exceeded"
        );
        ensure!(
            !digits.is_empty()
                && digits.bytes().all(|b| b.is_ascii_digit())
                && (digits == "0" || !digits.starts_with('0')),
            "invalid natural literal"
        );
        Ok(())
    }

    fn nat_literal(&mut self, digits: &str) -> Result<ExprId> {
        Self::check_nat_literal(digits)?;
        Ok(self.node(Expr::Nat(digits.into())))
    }
}

fn emit(
    path: &str,
    variants: [UnaryConstructor<'_>; 2],
    definition: Option<(&str, UnaryBody)>,
) -> Result<String> {
    let mut b = Builder::new();
    let name = definition.as_ref().map(|(name, _)| *name);
    unary(&mut b, path, variants, definition)?;
    b.finish(path, name)
}

fn unary<'a>(
    b: &mut Builder,
    path: &str,
    variants: [UnaryConstructor<'_>; 2],
    definitions: impl IntoIterator<Item = (&'a str, UnaryBody)>,
) -> Result<UnaryIds> {
    use UnaryConstructor::*;
    let (base, step) = match variants {
        [Base(_), Step(_)] => (0, 1),
        [Step(_), Base(_)] => (1, 0),
        _ => anyhow::bail!("expected one base and one recursive constructor"),
    };
    let root = NameId(0);
    let family = b.path(path)?;
    let labels = variants.map(|v| match v {
        Base(s) | Step(s) => s,
    });
    let ctors = b.constructors(family, labels)?;
    let rec = b.name(family, "rec");
    let u = b.name(root, "u");
    let motive = b.name(root, "motive");
    let t = b.name(root, "t");
    let standard = path == "Nat" && labels == ["zero", "succ"] && base == 0;
    let k = b.name(root, if standard { "n" } else { "k" });
    let ih = b.name(root, if standard { "n_ih" } else { "k_ih" });
    let minor_names = labels.map(|s| b.name(root, s));
    let one = b.level(Level::Succ(LevelId(0)));
    let universe = b.level(Level::Param(u));
    let sort = b.node(Expr::Sort(one));
    let data = b.node(Expr::Const(family, Box::new([])));
    let intro = ctors.map(|n| b.node(Expr::Const(n, Box::new([]))));
    let step_ty = b.pi(k, data, data);
    let output = b.node(Expr::Sort(universe));
    let motive_ty = b.pi(t, data, output);
    let v = [0, 1, 2, 3].map(|i| b.node(Expr::BVar(i)));

    // Each minor premise sees the motive below any preceding minor.
    let mut minors = [data; 2];
    minors[base] = b.apply(v[base], &[intro[base]]);
    let hypothesis_ty = b.apply(v[step + 1], &[v[0]]);
    let successor = b.apply(intro[step], &[v[1]]);
    let step_result = b.apply(v[step + 2], &[successor]);
    let with_ih = b.pi(ih, hypothesis_ty, step_result);
    minors[step] = b.pi(k, data, with_ih);
    let result = b.apply(v[3], &[v[0]]);
    let mut rec_ty = b.pi(t, data, result);
    for i in [1, 0] {
        rec_ty = b.pi(minor_names[i], minors[i], rec_ty);
    }
    rec_ty = b.binder(motive, motive_ty, rec_ty, BinderInfo::Implicit, false);

    // In the recursive branch the locals are motive, minor0, minor1, k.
    let recurse = b.node(Expr::Const(rec, Box::new([universe])));
    let call = b.apply(recurse, &[v[3], v[2], v[1], v[0]]);
    let body = b.apply(v[2 - step], &[v[0], call]);
    let mut rhs = [v[1 - base]; 2];
    rhs[step] = b.binder(k, data, body, BinderInfo::Default, true);
    let rules: [_; 2] = std::array::from_fn(|i| {
        let mut body = rhs[i];
        for j in [1, 0] {
            body = b.binder(minor_names[j], minors[j], body, BinderInfo::Default, true);
        }
        body = b.binder(motive, motive_ty, body, BinderInfo::Default, true);
        Rule {
            ctor: ctors[i],
            num_fields: u64::from(i == step),
            rhs: body,
        }
    });
    let mut ctor_types = [data; 2];
    ctor_types[step] = step_ty;
    b.group(Signature {
        family,
        rec,
        universes: vec![],
        num_params: 0,
        num_indices: 0,
        is_rec: true,
        k: false,
        ty: sort,
        ctor_types,
        motive_universe: Some(u),
        rec_ty,
        rules,
    })?;
    let nat = UnaryIds {
        data,
        zero: intro[base],
        succ: intro[step],
    };
    let mut arithmetic = None;
    for (path, body) in definitions {
        let name = b.path(path)?;
        let zero = intro[base];
        let succ = intro[step];
        let is_constant = matches!(body, UnaryBody::Constant(_) | UnaryBody::NatLiteral(_));
        let result = match body {
            UnaryBody::Fold(fold) => {
                ensure!(
                    standard,
                    "structural Nat recursion requires the standard Nat family"
                );
                let (add, mul) = if let Some(ops) = arithmetic {
                    ops
                } else {
                    let add = b.nat_operation(nat, one, None)?;
                    let mul = b.nat_operation(nat, one, Some(add))?;
                    arithmetic = Some((add, mul));
                    (add, mul)
                };
                b.nat_fold(name, &fold, nat, one, add, mul)?;
                continue;
            }
            UnaryBody::Constant(n) => b.chain(UnaryTerm::Closed(n), zero, succ, v[0])?,
            UnaryBody::NatLiteral(n) => b.nat_literal(&n)?,
            UnaryBody::Function(term) => b.chain(term, zero, succ, v[0])?,
            UnaryBody::Cases {
                base: initial,
                step: branch,
            } => {
                // D.rec.{1} (fun _ => D) ... t. The branch is
                // fun k ih => ..., so #1 is the predecessor.
                let elim = b.node(Expr::Const(rec, Box::new([one])));
                let motive = b.binder(t, data, data, BinderInfo::Default, true);
                let initial = b.chain(UnaryTerm::Closed(initial), zero, succ, v[0])?;
                let value = b.chain(branch, zero, succ, v[1])?;
                let with_ih = b.binder(ih, data, value, BinderInfo::Default, true);
                let mut cases = [initial; 2];
                cases[step] = b.binder(k, data, with_ih, BinderInfo::Default, true);
                b.apply(elim, &[motive, cases[0], cases[1], v[0]])
            }
        };
        let (ty, value) = if is_constant {
            (data, result)
        } else {
            (
                step_ty,
                b.binder(t, data, result, BinderInfo::Default, true),
            )
        };
        b.declare(
            name,
            vec![],
            ty,
            Kind::Definition {
                value,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
                all: vec![name],
            },
        )?;
    }
    Ok(nat)
}
