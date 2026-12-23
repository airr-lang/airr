//! Universal verification for a deliberately small, closed fragment of
//! ordinary functions. An unsupported effect must fail before erasure.
use super::{Compiler, Diagnostic, Expr, Instruction, Operator, Position, Statement, Ty, Value};
use crate::parser::{BindingKind, Clause, ContractTactic, Function, LogicalOp, TypeName};
use std::collections::{HashMap, HashSet};
#[cfg(feature = "compiler")]
mod baseline;
mod body;
mod bound;
mod call;
mod choice;
mod counterexample;
mod data;
mod defaults;
mod equality;
mod expression;
mod float;
mod goals;
#[cfg(feature = "compiler")]
mod lean;
mod lemma;
mod machine;
mod method;
mod observations;
mod order;
mod predicate;
mod prefix;
mod read;
mod record;
mod recurrence;
#[cfg(feature = "compiler")]
mod sample;
mod sequence;
mod session;
mod solver;
mod stability;
mod trace;
use airr_proof_ir::vc::float::Format;
use airr_proof_ir::vc::{Conditions, Sort, V};
pub(super) use body::verify;
pub(crate) use order::ordered_parameter;
pub(crate) use order::ordered_sequence;
pub(crate) use prefix::Rewrite;
pub(super) use sequence::LengthChange;
pub(crate) use session::ContractSession;
use solver::Solver;
use trace::Origin;

pub(crate) fn validate_contracts(project: &super::Project<'_>) -> Result<(), Diagnostic> {
    // A resource bound can refer to work done by an earlier declaration.
    // Collect its loop model even in a plain check without reporting flags.
    project.contracts.borrow_mut().track_costs = project.modules.iter().any(|module| {
        module
            .file
            .functions
            .iter()
            .any(|f| f.contract.resources.is_some())
    });
    record::validate(project)?;
    defaults::register(project)?;
    order::validate(project)?;
    // Validate all user declarations before even a const initializer can call
    // them. The implicit standard library is present in every script. Check
    // its generic helpers on first use, before applying their preconditions.
    for (owner, module) in project.modules.iter().enumerate() {
        if project.is_standard(owner) && !module.owned {
            continue;
        }
        for tr in &module.file.traits {
            for method in tr
                .methods
                .iter()
                .filter(|m| m.provided && m.function.contract.active())
            {
                verify(project, owner, &method.function).map_err(|e| e.in_file(&module.source))?;
            }
        }
        for i in 0..module.file.relations.len() {
            predicate::validate(project, owner, i).map_err(|e| e.in_file(&module.source))?;
        }
        for f in &module.file.lemmas {
            lemma::check_declaration(project, owner, f).map_err(|e| e.in_file(&module.source))?;
        }
        let methods = module
            .file
            .inherent
            .iter()
            .flat_map(|i| &i.methods)
            .chain(module.file.implementations.iter().flat_map(|i| &i.methods));
        for f in module.file.functions.iter().chain(methods) {
            verify(project, owner, f).map_err(|e| {
                #[cfg(feature = "compiler")]
                let e = sample::other_tables(project, owner, f, e);
                e.in_file(&module.source)
            })?;
        }
    }
    #[cfg(feature = "compiler")]
    if let Some(path) = &project.cfg.contract_file
        && project.cfg.editable.is_none()
    {
        let task = baseline::check(project, path).map_err(|why| error(Position::START, why))?;
        project.contracts.borrow_mut().protected_task = Some(task);
    }
    Ok(())
}

fn error(pos: Position, why: impl Into<String>) -> Diagnostic {
    Diagnostic::new("VerificationError", pos, why)
}

type Nodes<'a> = [(Expr<'a>, Position)];
type Env = std::collections::BTreeMap<String, Term>;

#[derive(serde::Serialize)]
struct Call<'a> {
    module: usize,
    // Keep the concrete types and original SSA identities, including
    // repeated arguments, for each instantiation of a contract.
    arguments: Vec<(usize, &'a Ty)>,
}

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
enum Term {
    Int(V),
    // Specification-only expression. No machine arithmetic after projection.
    Real(Box<airr_proof_ir::vc::float::real::Real>),
    // Format, numerical rank and raw bits when the rank denotes NaN.
    Float(Format, V, V),
    Word(Ty, V),
    Finite(V),
    Natural(V),
    BoundedResult {
        ok: V,
        value: V,
    },
    CheckedInt {
        ty: Ty,
        some: V,
        value: V,
    },
    Outcome {
        ty: Ty,
        err_ty: Ty,
        ok: V,
        value: V,
        error: V,
    },
    // Only on the expression stack until the surrounding type is known.
    #[serde(skip)]
    Constructor(choice::Constructor),
    Exit,
    Bool(V),
    Tuple(Vec<Term>),
    Element(String, V),
    ElementOption {
        element: String,
        some: V,
        value: V,
    },
    Record(Box<record::Record>),
    Enum(Box<data::Enumeration>),
    Abstract(Box<bound::Receiver>),
    Observations {
        receiver: Box<record::Record>,
        fields: Env,
    },
    Seq(Seq),
    Mask {
        data: V,
        len: V,
        op: Box<Operator>,
        rhs: V,
    },
    Domain(V, V),
    Unit,
}

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
struct Seq {
    data: V,
    len: V,
    element: String,
    // Multiplicities of whole elements. The model over-approximates
    // initial counts and uses exact updates, with no executable equality.
    counts: V,
}

impl Seq {
    fn at(&self, index: &V) -> Term {
        let v = self.data.read(index);
        if self.element == "i64" {
            Term::Int(v)
        } else if let Some(fmt) = float::format(&self.element) {
            Term::Float(fmt, fmt.rank_expression(&v), v)
        } else if let Some(t) = machine::unsigned(&self.element) {
            Term::Word(t, v)
        } else {
            Term::Element(self.element.clone(), v)
        }
    }

    // Fresh arrays model arbitrary typed inputs, including after a loop
    // or a mutable call. Nothing is known about cells outside the slice.
    fn element_range(&self, solver: &mut Solver) -> Option<V> {
        let t = if self.element == "i64" {
            Ty::I64
        } else {
            machine::unsigned(&self.element)?
        };
        let i = solver.fresh(Sort::Int);
        let range = machine::range(&t, &self.data.read(&i));
        Some(i.forall(i.index(&self.len).implies(range)))
    }

    fn check(&self, solver: &mut Solver, state: &State, pos: Position, i: &V) {
        solver.prove(state, pos, "index bounds", &i.index(&self.len));
    }

    fn write(&mut self, i: &V, value: &Term, pos: Position) -> Result<(), Diagnostic> {
        let old = self.at(i);
        old.same_sort(value, pos)?;
        let (x, y) = (old.scalar(pos)?, value.scalar(pos)?);
        self.data = self.data.write(i, y);
        self.counts = self.counts.transfer(x, y);
        Ok(())
    }

    fn swap(&mut self, i: &V, j: &V, pos: Position) -> Result<(), Diagnostic> {
        // Both right-hand sides refer to the entry state. Each write
        // removes the value in its own input state, including when i == j.
        let (left, right) = (self.at(i), self.at(j));
        self.write(i, &right, pos)?;
        self.write(j, &left, pos)
    }
}

impl Term {
    // Generic sequence cells are opaque integer identities. Embed a concrete
    // bool in that sort without assuming any bounds on an unknown cell.
    fn bool_element(value: &V) -> Self {
        Self::Element("bool".into(), value.choose(&V::from(1), &V::from(0)))
    }

    fn int(&self, pos: Position) -> Result<&V, Diagnostic> {
        if let Self::Int(s) = self {
            Ok(s)
        } else {
            Err(error(pos, "expected integer"))
        }
    }
    fn index(&self, pos: Position) -> Result<&V, Diagnostic> {
        if let Self::Finite(s) | Self::Natural(s) | Self::Word(Ty::Usize, s) = self {
            Ok(s)
        } else {
            self.int(pos)
        }
    }
    fn bool(&self, pos: Position) -> Result<&V, Diagnostic> {
        if let Self::Bool(s) = self {
            Ok(s)
        } else {
            Err(error(pos, "expected boolean proposition"))
        }
    }
    fn length(&self, pos: Position) -> Result<V, Diagnostic> {
        if let Self::Mask { len, .. } = self {
            return Ok(len.clone());
        }
        Ok(self.seq(pos)?.len.clone())
    }

    fn seq(&self, pos: Position) -> Result<&Seq, Diagnostic> {
        if let Self::Seq(s) = self {
            Ok(s)
        } else {
            Err(error(pos, "expected Seq"))
        }
    }
    fn scalar(&self, pos: Position) -> Result<&V, Diagnostic> {
        match self {
            Self::Int(s) | Self::Word(_, s) | Self::Bool(s) | Self::Element(_, s) => Ok(s),
            _ => Err(error(pos, "expected scalar")),
        }
    }
    fn incompatible(&self, other: &Self, pos: Position) -> Diagnostic {
        let label = |term: &Self| match term {
            Self::Word(t, _) => format!("{t:?}"),
            Self::Int(_) => "i64".into(),
            Self::Bool(_) => "bool".into(),
            Self::Natural(_) => "Nat".into(),
            Self::Float(f, ..) => f.name().to_owned(),
            Self::Seq(s) => format!("Vec<{}>", s.element),
            Self::Unit => "()".into(),
            Self::Tuple(_) => "tuple".into(),
            _ => "non-scalar".into(),
        };
        let (a, b) = (label(self), label(other));
        if a == b {
            return error(pos, "incompatible logical types");
        }
        let hint = if matches!((a.as_str(), b.as_str()), ("i64", "u64") | ("u64", "i64")) {
            ". An unsuffixed integer can default to i64. Use 1024u64 - 2*b when b is u64"
        } else {
            ""
        };
        error(
            pos,
            format!("incompatible logical types: {a} and {b}{hint}"),
        )
    }

    fn same_sort(&self, other: &Self, pos: Position) -> Result<(), Diagnostic> {
        match (self, other) {
            (Self::Unit, Self::Unit) => Ok(()),
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).try_for_each(|(x, y)| x.same_sort(y, pos))
            }
            (Self::Word(a, _), Self::Word(b, _)) if a == b => Ok(()),
            (Self::Float(a, ..), Self::Float(b, ..)) if a == b => Ok(()),
            (Self::Int(_), Self::Int(_)) | (Self::Bool(_), Self::Bool(_)) => Ok(()),
            (Self::BoundedResult { .. }, Self::BoundedResult { .. }) => Ok(()),
            (Self::CheckedInt { ty: a, .. }, Self::CheckedInt { ty: b, .. }) if a == b => Ok(()),
            (
                Self::Outcome {
                    ty: a, err_ty: e, ..
                },
                Self::Outcome {
                    ty: b, err_ty: f, ..
                },
            ) if a == b && e == f => Ok(()),
            (Self::Element(a, _), Self::Element(b, _)) if a == b => Ok(()),
            (Self::ElementOption { element: a, .. }, Self::ElementOption { element: b, .. })
                if a == b =>
            {
                Ok(())
            }
            (Self::Abstract(a), Self::Abstract(b)) if a.methods == b.methods && a.ty == b.ty => {
                Ok(())
            }
            (Self::Seq(a), Self::Seq(b)) if a.element == b.element => Ok(()),
            (Self::Record(a), Self::Record(b))
                if a.decl == b.decl && a.arguments == b.arguments =>
            {
                Ok(())
            }
            (Self::Enum(a), Self::Enum(b)) if a.decl == b.decl && a.arguments == b.arguments => {
                Ok(())
            }
            _ => Err(self.incompatible(other, pos)),
        }
    }
}

#[derive(Clone, Default)]
struct State {
    // Only the owning method may have an unfinished update to self.
    dirty: Option<Position>,
    in_match_arm: bool,
    vars: Env,
    elements: HashMap<String, String>,
    // Nominal types inferred when specializing generic proof bounds.
    concrete: std::collections::BTreeMap<String, Ty>,
    facts: Vec<V>,
    origins: std::collections::BTreeMap<usize, Origin>,
}

impl State {
    // Arguments are evaluated in the caller. Type variables and logical
    // names in a contract belong to its own declaration.
    fn scope(&self) -> Self {
        Self {
            facts: self.facts.clone(),
            origins: self.origins.clone(),
            ..Self::default()
        }
    }

    fn bind_element(&mut self, formal: &str, element: &str) -> bool {
        self.elements
            .entry(formal.into())
            .or_insert_with(|| element.into())
            == element
    }

    fn matches_element(&self, ty: &TypeName, element: &str) -> bool {
        matches!(ty, TypeName::Named(name) if self.elements.get(name).unwrap_or(name) == element)
    }

    fn assume(&mut self, fact: V, origin: Option<Origin>) {
        if let Some(origin) = origin {
            self.origins.insert(self.facts.len(), origin);
        }
        self.facts.push(fact);
    }

    fn get(&self, name: &str, pos: Position) -> Result<Term, Diagnostic> {
        self.vars
            .get(name)
            .cloned()
            .ok_or_else(|| error(pos, format!("unknown logical value {name}")))
    }
}

#[derive(Default)]
pub(super) struct Verification {
    pub(super) tail: Option<Box<airr_proof_ir::NatTail>>,
    #[cfg(feature = "compiler")]
    prefix: Option<Box<prefix::Body>>,
    calls: HashMap<Position, crate::modules::FunctionId>,
    stable: HashSet<String>,
    reassigned: HashSet<String>,
    resized: HashSet<String>,
    typed_result: bool,
    reduction: Option<float::Summary>,
    parallel_reduction: bool,
    recurrence: Option<Box<recurrence::Recurrence>>,
    sites: HashSet<(Position, Operator)>,
    record_writes: HashSet<(Position, usize, usize)>,
    vector_updates: HashMap<Position, LengthChange>,
    field_lengths: Option<HashMap<(String, String), LengthChange>>,
    // Keep comparisons until Lean has independently reconstructed the interval.
    input_guards: HashMap<Position, Vec<[i64; 2]>>,
    // None vetoes the site if any incoming path lacks the required guard.
    #[cfg(feature = "compiler")]
    float_identities: HashMap<Position, Option<(Format, Operator, i128)>>,
    read: Option<read::EntryRead>,
    pub(super) needs_length: bool,
    guards: EntryGuards,
}

// Each formula variable denotes a particular part of a checked argument.
// Backends must not infer the meaning of a payload from insertion order.
#[derive(Clone, Copy)]
pub(crate) enum GuardField {
    Scalar,
    FloatBits,
    Length,
    Data,
    Tag,
    Payload,
    Error,
}

#[derive(Default)]
pub(crate) struct EntryGuards {
    inputs: Vec<(V, usize, GuardField)>,
    pub(crate) conditions: Vec<V>,
}

impl EntryGuards {
    pub(crate) fn parameter(&self, x: &V) -> Option<(usize, GuardField)> {
        let (_, i, field) = self.inputs.iter().find(|(v, _, _)| v == x)?;
        Some((*i, *field))
    }

    // Verifier::clause encodes a half-open range as a guarded forall.
    // Both comparisons must bind this exact index. Evaluate the bounds
    // in the enclosing scope before binding the index in the body.
    pub(crate) fn range(id: usize, formula: &V) -> Option<(&V, &V, &V)> {
        use airr_proof_ir::vc::Node;
        let Node::Implies(domain, body) = formula.node() else {
            return None;
        };
        let Node::And(lower, upper) = domain.node() else {
            return None;
        };
        let (Node::Le(lo, i), Node::Lt(j, hi)) = (lower.node(), upper.node()) else {
            return None;
        };
        if i != j || !matches!(i.node(), Node::Var(k, Sort::Int) if *k == id) {
            return None;
        }
        Some((lo, hi, body))
    }
}

struct Verifier<'p, 'a> {
    sample: bool,
    #[cfg(feature = "compiler")]
    sample_cells: Option<Box<sample::Cells>>,
    method: Option<crate::modules::FunctionId>,
    // A named predicate or lemma resolves reads in its declaration scope.
    proof: Option<&'p Function<'a>>,
    // Local proofs are represented by unit statements at these source positions.
    local_proofs: Option<&'p HashMap<Position, Vec<Clause<'p>>>>,
    public_contract: bool,
    reads: observations::Reads,
    equality_types: HashSet<String>,
    footprint: Option<prefix::Footprint>,
    project: &'p super::Project<'a>,
    owner: usize,
    expanding: Vec<(usize, usize)>,
    invariant_stack: Vec<(usize, usize)>,
    formula_fuel: usize,
    checked: Verification,
    implicit: Option<String>,
    projection: Option<String>,
    solver: Solver,
    old: Env,
    output: Option<choice::Shape>,
    loop_depth: usize,
    early_exit: bool,
}

impl<'p, 'a> Verifier<'p, 'a> {
    fn new(project: &'p super::Project<'a>, owner: usize) -> Self {
        Self {
            sample: false,
            #[cfg(feature = "compiler")]
            sample_cells: None,
            method: None,
            proof: None,
            local_proofs: None,
            public_contract: false,
            reads: Default::default(),
            equality_types: HashSet::new(),
            footprint: None,
            project,
            owner,
            expanding: vec![],
            invariant_stack: vec![],
            formula_fuel: 1_000_000,
            checked: Verification::default(),
            implicit: None,
            projection: None,
            old: Env::new(),
            output: None,
            loop_depth: 0,
            early_exit: false,
            solver: Solver::new(&project.cfg),
        }
    }
    fn input(&mut self, s: &mut State, ty: &TypeName, pos: Position) -> Result<Term, Diagnostic> {
        if let Some(shape) = self.choice_type(self.owner, ty, pos)? {
            return Ok(self.solver.fresh_choice(&mut s.facts, shape));
        }
        Ok(match ty {
            TypeName::Named(n) if n == "i64" => {
                let v = self.solver.fresh(Sort::Int);
                s.facts.push(v.between(i64::MIN, i64::MAX));
                Term::Int(v)
            }
            TypeName::Named(n) if n == "bool" => Term::Bool(self.solver.fresh(Sort::Bool)),
            TypeName::Named(n) if let Some(fmt) = float::format(n) => {
                self.solver.fresh_float(fmt, &mut s.facts)
            }
            TypeName::Named(n) if let Some(t) = machine::unsigned(n) => {
                let v = self.solver.fresh(Sort::Int);
                s.facts.push(machine::range(&t, &v));
                Term::Word(t, v)
            }
            TypeName::Named(n)
                if self.solver.orders.contains_key(n) || self.equality_types.contains(n) =>
            {
                Term::Element(n.clone(), self.solver.fresh(Sort::Int))
            }
            _ if ty.bounded_parts().is_some() => Term::Finite(self.solver.fresh(Sort::Int)),
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "Vec" && arguments.len() == 1 => {
                self.sequence_input(s, arguments[0].to_string())
            }
            _ => return Err(error(pos, format!("unsupported contract parameter {ty}"))),
        })
    }

    fn sequence_input(&mut self, s: &mut State, element: String) -> Term {
        let len = self.solver.fresh(Sort::Int);
        s.facts.push(len.between(0, i64::MAX));
        self.sequence_with_length(s, element, len)
    }

    fn sequence_with_length(&mut self, s: &mut State, element: String, len: V) -> Term {
        let data = self.solver.fresh(Sort::Array);
        let seq = Seq {
            counts: data.counts(&len),
            data,
            len,
            element,
        };
        s.facts.extend(seq.element_range(&mut self.solver));
        Term::Seq(seq)
    }

    fn condition_inputs(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        caller: Option<Position>,
    ) -> Result<(), Diagnostic> {
        let c = &f.contract;
        if let Some((name, src)) = c.implicit {
            if name == "result" {
                return Err(error(f.pos, "reserved contract binding"));
            }
            self.implicit = Some(name.into());
            let n = s.get(src, f.pos)?.seq(f.pos)?.len.clone();
            if s.vars.insert(name.into(), Term::Int(n)).is_some() {
                return Err(error(f.pos, "duplicate length parameter"));
            }
        }
        self.old = s.vars.clone();
        if caller.is_none() {
            self.solver.labels.parameters(f, &s.vars);
        }
        for (slot, p) in f.parameters.iter().enumerate() {
            let name = p.name;
            let bound = if let Some(bound) = c.slices.get(name) {
                bound
            } else if let Some((_, bound)) = p.ty.as_ref().and_then(TypeName::bounded_parts) {
                bound
            } else {
                continue;
            };
            let n = match bound {
                TypeName::Named(n) => self
                    .old
                    .get(n)
                    .ok_or_else(|| error(f.pos, "unknown slice length"))?
                    .int(f.pos)?
                    .to_owned(),
                TypeName::Const(crate::parser::ConstLiteral::Integer(n))
                    if *n >= 0 && *n <= i64::MAX as i128 =>
                {
                    V::from(*n)
                }
                _ => {
                    return Err(error(
                        f.pos,
                        "expected a slice length or nonnegative constant",
                    ));
                }
            };
            if let Term::Finite(value) = &self.old[name] {
                self.checked.needs_length = true;
                if !matches!(bound,TypeName::Named(n) if c.implicit.is_some_and(|(length,_)|length==n))
                {
                    return Err(error(f.pos, "bounded index needs an implicit slice length"));
                }
                if caller.is_none() {
                    self.solver
                        .require(s, caller, value.index(&n), "finite index", slot);
                }
            } else {
                let len = &self.old[name].seq(f.pos)?.len;
                self.solver
                    .require(s, caller, len.eqv(n), "slice length", slot);
            }
        }
        if caller.is_none() && !c.requires.is_empty() {
            for (i, p) in f.parameters.iter().enumerate() {
                let mut bind =
                    |x: &V, field| self.checked.guards.inputs.push((x.clone(), i, field));
                match &self.old[p.name] {
                    Term::Int(x) | Term::Word(_, x) | Term::Bool(x) => bind(x, GuardField::Scalar),
                    Term::Float(_, x, bits) => {
                        bind(x, GuardField::Scalar);
                        bind(bits, GuardField::FloatBits);
                    }
                    Term::CheckedInt { some, value, .. } => {
                        bind(some, GuardField::Tag);
                        bind(value, GuardField::Payload);
                    }
                    Term::Outcome {
                        ok, value, error, ..
                    } => {
                        bind(ok, GuardField::Tag);
                        bind(value, GuardField::Payload);
                        bind(error, GuardField::Error);
                    }
                    Term::Seq(xs) => {
                        bind(&xs.len, GuardField::Length);
                        bind(&xs.data, GuardField::Data);
                    }
                    _ => (),
                }
            }
        }
        Ok(())
    }

    fn conditions(
        &mut self,
        f: &Function<'_>,
        s: &mut State,
        caller: Option<Position>,
    ) -> Result<(), Diagnostic> {
        self.condition_inputs(f, s, caller)?;
        if self.method_conditions(f, s, caller)? {
            return Ok(());
        }
        for (slot, clause) in f.contract.requires.iter().enumerate() {
            let goal = if self.proof.is_some() {
                self.law_clause(s, clause)?
            } else {
                self.clause(s, clause)?
            };
            if caller.is_none() {
                self.checked.guards.conditions.push(goal.clone());
            }
            self.solver.require(s, caller, goal, "requires", slot);
        }
        Ok(())
    }

    fn quantify(
        &mut self,
        s: &State,
        var: &str,
        domain: &Nodes<'_>,
        goal: &Nodes<'_>,
        pos: Position,
        exists: bool,
    ) -> Result<V, Diagnostic> {
        let Term::Domain(lo, hi) = self.eval(s, domain, true)? else {
            return Err(error(pos, "expected an index domain"));
        };
        let mut scope = s.clone();
        let i = self.solver.fresh(Sort::Int);
        self.solver.labels.index(&i, var);
        if scope
            .vars
            .insert(var.into(), Term::Int(i.clone()))
            .is_some()
        {
            return Err(error(pos, "index shadows a binding"));
        }
        let bounds = lo.le(&i).and(i.lt(&hi));
        scope.facts.push(bounds.clone());
        // A fresh scalar cannot represent a family of results. An indexed
        // reader must expand to an expression in this binder's own scope.
        let calls = self.solver.calls.len();
        let outer = std::mem::replace(&mut self.solver.indexed, true);
        let body = self.eval(&scope, goal, true);
        self.solver.indexed = outer;
        let body = body?;
        if self.solver.calls.len() != calls {
            return Err(error(
                pos,
                "cannot use a call summary under an index binder",
            ));
        }
        let body = body.bool(pos)?;
        if !exists && !outer
            && let Some(predicate) = self.vector_interval(s, &lo, &hi, &i, body)
        {
            return Ok(predicate);
        }
        // Only sample validation has concrete arguments. A small literal
        // interval can be checked exhaustively without changing the symbolic
        // contract used to verify the function or any of its callers.
        if self.sample && !outer
            && let (airr_proof_ir::vc::Node::Int(a), airr_proof_ir::vc::Node::Int(b)) =
                (lo.node(), hi.node())
            && (1..=32).contains(&b.saturating_sub(*a))
        {
            let mut all = V::boolean(!exists);
            for k in *a..*b {
                scope.vars.insert(var.into(), Term::Int(V::from(k)));
                self.solver.indexed = true;
                let value = self.eval(&scope, goal, true);
                self.solver.indexed = false;
                let value = value?;
                let item = value.bool(pos)?;
                all = if exists { all.or(item) } else { all.and(item) };
            }
            return Ok(all);
        }
        Ok(if exists {
            i.forall(bounds.implies(body.not())).not()
        } else {
            i.forall(bounds.implies(body))
        })
    }

    fn clause(&mut self, s: &State, clause: &Clause<'_>) -> Result<V, Diagnostic> {
        if let Some((var, domain)) = &clause.quantifier {
            self.quantify(s, var, domain, &clause.goal, clause.pos, false)
        } else {
            Ok(self.eval(s, &clause.goal, true)?.bool(clause.pos)?.clone())
        }
    }
}

impl Compiler<'_, '_> {
    pub(super) fn contract_proves(
        &self,
        module: usize,
        instruction: &Instruction,
        pos: Position,
    ) -> bool {
        let Instruction::Apply(
            op @ (Operator::Index
            | Operator::Slice
            | Operator::Add
            | Operator::Sub
            | Operator::Mul
            | Operator::Div
            | Operator::Rem
            | Operator::ShiftLeft
            | Operator::ShiftRight
            | Operator::Neg),
            _,
        ) = instruction
        else {
            return false;
        };
        self.verified_operator(module, pos, op)
    }

    pub(super) fn verified_operator(&self, module: usize, pos: Position, op: &Operator) -> bool {
        self.calls
            .last()
            .and_then(|frame| frame.function)
            .is_some_and(|id| {
                let (owner, f) = self.project.function(id);
                owner == module
                    && self
                        .project
                        .contracts
                        .borrow()
                        .verified(owner, f)
                        .is_some_and(|checked| checked.sites.contains(&(pos, op.clone())))
            })
    }

    pub(super) fn known_length(&self, id: usize) -> Option<usize> {
        self.projected_length(id, None)
    }

    fn projected_length<'b>(&'b self, mut id: usize, mut field: Option<&'b str>) -> Option<usize> {
        use super::places::OriginPart;
        // Walk from the use back to the source. A pop on empty is a no-op,
        // so remember removals separately from later additions.
        let (mut removed, mut extra) = (0usize, 0usize);
        let first = self.first_local_step();
        loop {
            id = self.original_id(id);
            if id < first {
                return None;
            }
            let finish = |len: usize| len.saturating_sub(removed).checked_add(extra);
            if let Some(name) = field.take() {
                // Use the same length for a receiver precondition and for
                // passing its vector directly to another procedure.
                if let Some(len) = self.vector_field_lengths.get(&id).and_then(|v| v.get(name)) {
                    return finish(*len);
                }
                let (origin, path) =
                    self.projection_origin_since(id, vec![OriginPart::Field(name.into())], first);
                if origin < first {
                    return None;
                }
                if path.is_empty() && origin < id {
                    id = origin;
                    continue;
                }
                let [OriginPart::Field(key)] = path.as_slice() else {
                    return None;
                };
                if let Instruction::Literal(Value::Struct(ty, values)) =
                    &self.steps[origin].instruction
                {
                    let slot = ty.0.fields.iter().position(|f| f.name == *key)?;
                    let Value::Vector(_, items) = &values.0[slot] else {
                        return None;
                    };
                    return finish(items.0.len());
                }
                return finish(*self.vector_field_lengths.get(&origin)?.get(key)?);
            }
            if let Some(&(source, change)) = self.vector_lengths.get(&id) {
                match change {
                    LengthChange::Same => (),
                    LengthChange::Push if removed > 0 => removed -= 1,
                    LengthChange::Push => extra = extra.checked_add(1)?,
                    LengthChange::Pop => removed = removed.checked_add(1)?,
                }
                id = source;
                continue;
            }
            let step = self.original(id);
            match &step.instruction {
                // Before element inference, c() is a deferred empty vector.
                Instruction::Literal(Value::Null)
                    if step.empty_group.is_some() || step.ty.vector_element().is_some() =>
                {
                    return finish(0);
                }
                Instruction::Apply(Operator::Vector, items) => {
                    return finish(items.len());
                }
                Instruction::Literal(Value::Vector(_, items)) => {
                    return finish(items.0.len());
                }
                Instruction::Apply(Operator::Field(name), args) => {
                    id = args[0];
                    field = Some(name);
                }
                Instruction::Apply(
                    Operator::SetElement | Operator::StoreElement | Operator::ReserveHint,
                    args,
                ) => id = args[0],
                Instruction::Apply(Operator::Append, args) => {
                    if removed > 0 {
                        removed -= 1;
                    } else {
                        extra = extra.checked_add(1)?;
                    }
                    id = args[0];
                }
                Instruction::Apply(Operator::Slice, args) => {
                    let fixed = |id| {
                        let (lo, hi) = self.bounds(id, 8);
                        (lo == hi).then_some(lo)
                    };
                    let n = fixed(args[2])? - fixed(args[1])?;
                    return finish(usize::try_from(n).ok()?);
                }
                _ => return None,
            }
        }
    }

    // Only the current SSA value can certify an order. In particular,
    // known_length can see through a write but sortedness cannot.
    fn sorted_i64_literal(&self, id: usize) -> bool {
        let first = self.first_local_step();
        if id < first {
            return false;
        }
        let number = |x: &Value| match x {
            Value::I64(n) => Some(*n),
            _ => None,
        };
        let sorted = |a: &Option<i64>, b: &Option<i64>| {
            matches!((a, b), (Some(x), Some(y)) if x <= y)
        };
        match &self.steps[id].instruction {
            Instruction::Literal(Value::Vector(_, items)) => {
                items.0.iter().map(number).is_sorted_by(sorted)
            }
            Instruction::Apply(Operator::Vector, items) => {
                items.iter().map(|&i| {
                    super::constants::scalar(&self.steps, first, i).as_ref().and_then(number)
                }).is_sorted_by(sorted)
            }
            _ => false,
        }
    }

    // Read only the current, local constructor. A prior value of a vector
    // can still establish its length after a write, but not its elements.
    fn aggregate_facts(&self, id: usize, term: &Term, facts: &mut Vec<V>) {
        fn literal(term: &Term, value: &Value, facts: &mut Vec<V>) {
            match (term, value) {
                (Term::Float(fmt, x, raw), v)
                    if let Some(Term::Float(t, known, bits)) = float::literal(v)
                        && *fmt == t =>
                {
                    if matches!(raw.node(), airr_proof_ir::vc::Node::Read(..))
                        && matches!(known.node(), airr_proof_ir::vc::Node::Int(n) if *n <= fmt.infinity())
                    {
                        facts.push(raw.eqv(bits));
                    }
                    facts.push(x.eqv(known))
                }
                (Term::Int(x), Value::I64(n)) => facts.push(x.eqv(*n)),
                (Term::Word(t, x), n)
                    if *t == n.ty()
                        && let Some(n) = n.unsigned() =>
                {
                    facts.push(x.eqv(i128::from(n)));
                }
                (Term::Bool(x), Value::Bool(b)) => facts.push(x.eqv(V::boolean(*b))),
                (Term::Element(t, x), Value::Bool(b)) if t == "bool" => {
                    facts.push(x.eqv(i64::from(*b)));
                }
                (Term::Tuple(fields), Value::Struct(t, items)) if t.is_tuple() => {
                    for (field, item) in fields.iter().zip(&items.0) {
                        literal(field, item, facts);
                    }
                }
                (Term::Record(record), Value::Struct(t, items)) => {
                    for (field, item) in t.0.fields.iter().zip(&items.0) {
                        if let Some(term) = record.fields.get(&field.name) {
                            literal(term, item, facts);
                        }
                    }
                }
                (Term::Enum(e), Value::Variant(_, tag, items)) => {
                    facts.push(e.tag.eqv(*tag));
                    for (field, item) in e.variants[*tag].iter().zip(&items.0) {
                        literal(field, item, facts);
                    }
                }
                (Term::Seq(xs), Value::Vector(_, items) | Value::Struct(_, items)) => {
                    for (i, item) in items.0.iter().enumerate() {
                        literal(&xs.at(&V::from(i)), item, facts);
                    }
                }
                _ => (),
            }
        }
        let origin = self.original_id(id);
        if origin < self.first_local_step() {
            return;
        }
        match (&self.steps[origin].instruction, term) {
            (Instruction::Literal(value), _) => literal(term, value, facts),
            (Instruction::Apply(Operator::Variant(_, tag), ids), Term::Enum(e)) => {
                facts.push(e.tag.eqv(*tag));
                for (field, &id) in e.variants[*tag].iter().zip(ids) {
                    self.aggregate_facts(id, field, facts);
                }
            }
            (Instruction::Apply(Operator::Variant(..), _), _) => {
                self.constructor_facts(origin, term, facts);
            }
            (Instruction::Apply(Operator::Construct(t), ids), Term::Record(record)) => {
                for (field, &id) in t.0.fields.iter().zip(ids) {
                    if let Some(term) = record.fields.get(&field.name) {
                        self.aggregate_facts(id, term, facts);
                    }
                }
            }
            (Instruction::Apply(Operator::Construct(t), ids), Term::Tuple(fields))
                if t.is_tuple() =>
            {
                for (field, &id) in fields.iter().zip(ids) {
                    self.aggregate_facts(id, field, facts);
                }
            }
            (Instruction::Apply(Operator::Vector | Operator::Construct(_), ids), Term::Seq(xs)) => {
                for (i, &id) in ids.iter().enumerate() {
                    self.aggregate_facts(id, &xs.at(&V::from(i)), facts);
                }
            }
            (_, Term::Int(x)) => {
                let (lo, hi) = self.bounds(origin, 8);
                facts.push(x.between(lo, hi));
            }
            _ => (),
        }
    }

    pub(super) fn verified_call(
        &self,
        caller: usize,
        pos: Position,
    ) -> Option<crate::modules::FunctionId> {
        let frame = self.calls.last()?.function?;
        let (module, body) = self.project.function(frame);
        if module != caller {
            return None;
        }
        self.project
            .contracts
            .borrow()
            .verified(module, body)?
            .calls
            .get(&pos)
            .copied()
    }

    pub(super) fn preconditions(
        &self,
        owner: usize,
        caller: usize,
        f: &Function<'_>,
        ids: &[usize],
        bounds: &HashMap<String, Vec<usize>>,
        types: &HashMap<String, Ty>,
        constants: &indexmap::IndexMap<String, Value>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        // A verified body discharged this exact call with its loop/branch
        // facts. Do not lose that context by replacing it with SSA ranges.
        if let Some(id) = self.verified_call(caller, pos) {
            let (expected, function) = self.project.function(id);
            if expected != owner || !std::ptr::eq(function, f) {
                return Err(error(pos, "verified call target changed"));
            }
            return Ok(());
        }
        let c = &f.contract;
        if c.requires.is_empty()
            && !method::public(self.project, owner, f)
                .is_some_and(|(_, signature)| !signature.contract.requires.is_empty())
            && c.slices.len() == usize::from(c.implicit.is_some())
            && !f
                .parameters
                .iter()
                .any(|p| p.ty.as_ref().and_then(TypeName::bounded_parts).is_some())
        {
            return Ok(());
        }
        let mut v = Verifier::new(self.project, owner);
        // Generated calls still prove their own preconditions. Keep literal
        // word arguments concrete as in sample::check, so a known shift does
        // not become a 64-way symbolic choice. Read the actual call operands,
        // never the expected result or the sample table.
        #[cfg(feature = "compiler")]
        if caller == 0
            && self.project.cfg.preview.sample_call(pos)
            && !ids.is_empty()
            && ids.iter().all(|&id| {
                self.literal_since(id, self.first_local_step())
                    .and_then(Value::unsigned)
                    .is_some()
            })
        {
            v.sample = true;
        }
        let mut s = State::default();
        for &name in &f.generics {
            if let Some(ty) = types.get(name)
                && (matches!(ty, Ty::Bool | Ty::I64)
                    || ty.unsigned_bits().is_some()
                    || !f.bounds.iter().any(|(t, _)| *t == name)
                        && matches!(self.project.nominal_item(ty),
                            Some(crate::modules::Item::Struct(m, _) | crate::modules::Item::Enum(m, _))
                                if !self.project.is_standard(m)))
            {
                s.elements
                    .insert(name.into(), record::element_key(self.project, ty, pos)?);
                s.concrete.insert(name.into(), ty.clone());
            }
        }
        for (name, value) in constants {
            let term = match value {
                Value::Bool(b) => Term::Bool(V::boolean(*b)),
                Value::I64(n) => Term::Int(V::from(*n)),
                Value::Usize(n) => Term::Word(Ty::Usize, V::from(*n)),
                _ => return Err(error(pos, "unsupported contract constant")),
            };
            s.vars.insert(name.clone(), term);
        }
        v.declare_bounds(&mut s, f)?;
        let mut inputs = HashMap::<usize, Term>::new();
        for (p, &id) in f.parameters.iter().zip(ids) {
            let mut value = v.parameter(&mut s, f, p)?;
            // Repeated reads of one SSA value have the same entry state.
            // A write or a subslice creates a new value with its own facts.
            let origin = self.original_id(id);
            if let Some(previous) = inputs.get(&origin)
                && previous.same_sort(&value, pos).is_ok()
            {
                value = previous.clone();
            } else {
                inputs.insert(origin, value.clone());
            }
            match &value {
                Term::Abstract(receiver) if !c.requires.is_empty() => {
                    if let Some(selected) = bounds.get(&receiver.ty) {
                        self.bound_facts(&mut v, &mut s, id, receiver, selected, pos)?;
                    }
                }
                Term::Record(record) => {
                    self.record_facts(id, record, &mut s, pos)?;
                    v.entry_invariants(&mut s, &value)?;
                }
                Term::Finite(x) => {
                    let Ty::Struct(record) = &self.steps[id].ty else {
                        return Err(error(pos, "expected bounded index"));
                    };
                    let Some(n) = record.nat_bound().and_then(|n| n.parse::<i64>().ok()) else {
                        return Err(error(pos, "index bound does not fit slice length"));
                    };
                    let (_, src) = c
                        .implicit
                        .ok_or_else(|| error(pos, "missing slice length"))?;
                    let vector = f.parameters.iter().position(|p| p.name == src).unwrap();
                    if self.known_length(ids[vector]) != Some(n as usize) {
                        return Err(error(
                            pos,
                            "cannot match index bound to current slice length",
                        ));
                    }
                    s.facts.push(x.index(&V::from(n)));
                }
                Term::Int(x) => {
                    let (lo, hi) = self.bounds(id, 8);
                    s.facts.push(x.between(lo, hi));
                }
                Term::Float(fmt, ..) => {
                    if float::width(&self.steps[id].ty) != Some(*fmt) {
                        return Err(error(pos, "floating-point argument type mismatch"));
                    }
                    self.aggregate_facts(origin, &value, &mut s.facts);
                }
                Term::Word(ty, x) => {
                    if ty != &self.steps[id].ty {
                        return Err(error(pos, "unsigned argument type mismatch"));
                    }
                    if let Instruction::Literal(literal) = &self.steps[origin].instruction
                        && let Some(n) = literal.unsigned()
                    {
                        if v.sample {
                            value = Term::Word(ty.clone(), V::from(i128::from(n)));
                        } else {
                            s.facts.push(x.eqv(i128::from(n)));
                        }
                    }
                }
                Term::Bool(x) => {
                    if origin >= self.first_local_step()
                        && let Instruction::Literal(Value::Bool(b)) =
                            &self.steps[origin].instruction
                    {
                        s.facts.push(x.eqv(V::boolean(*b)));
                    }
                }
                Term::CheckedInt { .. } | Term::ElementOption { .. } | Term::Outcome { .. } => {
                    self.constructor_facts(origin, &value, &mut s.facts);
                }
                Term::Tuple(_) | Term::Enum(_) => {
                    self.aggregate_facts(origin, &value, &mut s.facts);
                    v.entry_invariants(&mut s, &value)?;
                }
                Term::Seq(xs) => {
                    if let Some(len) = self.known_length(id) {
                        s.facts.push(xs.len.eqv(len));
                    }
                    if !c.requires.is_empty()
                        && (bound::scalar(&xs.element) || float::format(&xs.element).is_some())
                    {
                        self.aggregate_facts(origin, &value, &mut s.facts);
                    }
                    if !c.requires.is_empty()
                        && xs.element == "i64"
                        && self.sorted_i64_literal(origin)
                    {
                        let j = v.solver.fresh(Sort::Int);
                        let i = v.solver.fresh(Sort::Int);
                        let before = i.index(&j).implies(xs.data.read(&i).le(xs.data.read(&j)));
                        s.facts.push(j.forall(j.index(&xs.len).implies(i.forall(before))));
                    }
                }
                _ => (),
            }
            s.vars.insert(p.name.into(), value);
        }
        for (p, &xs) in f.parameters.iter().zip(ids) {
            if let Term::Record(record) = &s.vars[p.name] {
                // A saved argument can still refer to the current field,
                // as in end := v.count followed by v.insert(end, item).
                for (q, &i) in f.parameters.iter().zip(ids) {
                    if let Term::Int(index) = &s.vars[q.name]
                        && self.steps[i].ty == Ty::I64
                    {
                        self.record_argument(xs, record, i, index, &mut s.facts);
                    }
                }
            }
            if let Term::Seq(seq) = &s.vars[p.name] {
                for (q, &i) in f.parameters.iter().zip(ids) {
                    if let Term::Int(index) = &s.vars[q.name]
                        && self.steps[i].ty == Ty::I64
                    {
                        if self.proven_in_range(
                            &Instruction::Apply(Operator::Index, vec![xs, i]),
                            &Ty::I64,
                        ) {
                            s.facts.push(index.lt(&seq.len));
                        }
                        if self.original_id(i) >= self.first_local_step()
                            && let Instruction::Apply(Operator::Length, items) =
                                &self.original(i).instruction
                            && self.original_id(items[0]) == self.original_id(xs)
                        {
                            s.facts.push(index.eqv(&seq.len));
                        }
                    }
                }
            }
        }
        let start = v.solver.mark();
        v.solver.labels.parameters(f, &s.vars);
        v.conditions(f, &mut s, Some(pos))?;
        v.solver.site(start, pos, "call");
        let call = Call {
            module: caller,
            arguments: ids
                .iter()
                .map(|&id| (self.original_id(id), &self.steps[id].ty))
                .collect(),
        };
        v.solver.check(self.project, owner, f, Some(call)).map(drop)
    }
}
