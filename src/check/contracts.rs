//! Universal verification for a deliberately small, closed fragment of
//! ordinary functions. An unsupported effect must fail before erasure.
use super::{Compiler, Diagnostic, Expr, Instruction, Operator, Position, Statement, Ty, Value};
use crate::parser::{BindingKind, Clause, Function, LogicalOp, TypeName};
use std::collections::{HashMap, HashSet};
#[cfg(feature = "compiler")]
mod baseline;
mod body;
mod call;
mod choice;
mod counterexample;
mod expression;
mod goals;
mod lemma;
#[cfg(feature = "compiler")]
mod lean;
mod machine;
mod order;
mod predicate;
mod prefix;
mod read;
mod recurrence;
mod session;
mod solver;
mod stability;
mod trace;
use airr_proof_ir::vc::{Conditions, Sort, V};
pub(super) use body::verify;
pub(crate) use order::ordered_parameter;
pub(crate) use order::ordered_sequence;
pub(crate) use prefix::Rewrite;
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
    order::validate(project)?;
    // Validate all user declarations before even a const initializer can call
    // them. The implicit standard library is present in every script. Check
    // its generic helpers on first use, before applying their preconditions.
    for (owner, module) in project.modules.iter().enumerate() {
        if project.is_standard(owner) && !module.owned {
            continue;
        }
        for i in 0..module.file.relations.len() {
            predicate::validate(project, owner, i).map_err(|e| e.in_file(&module.source))?;
        }
        for f in &module.file.lemmas {
            lemma::validate(project, owner, f).map_err(|e| e.in_file(&module.source))?;
        }
        for f in &module.file.functions {
            verify(project, owner, f).map_err(|e| e.in_file(&module.source))?;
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
    Exit,
    Bool(V),
    Element(String, V),
    Seq(Seq),
    Mask { data: V, len: V, op: Box<Operator>, rhs: V },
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
    fn same_sort(&self, other: &Self, pos: Position) -> Result<(), Diagnostic> {
        match (self, other) {
            (Self::Word(a, _), Self::Word(b, _)) if a == b => Ok(()),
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
            (Self::Seq(a), Self::Seq(b)) if a.element == b.element => Ok(()),
            _ => Err(error(pos, "incompatible logical types")),
        }
    }
}

#[derive(Clone, Default)]
struct State {
    vars: Env,
    elements: HashMap<String, String>,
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
    scalar_result: bool,
    recurrence: Option<Box<recurrence::Recurrence>>,
    sites: HashSet<(Position, Operator)>,
    // Keep comparisons until Lean has independently reconstructed the interval.
    input_guards: HashMap<Position, Vec<[i64; 2]>>,
    read: Option<read::EntryRead>,
    pub(super) needs_length: bool,
    guards: EntryGuards,
}

// Each formula variable denotes a particular part of a checked argument.
// Backends must not infer the meaning of a payload from insertion order.
#[derive(Clone, Copy)]
pub(crate) enum GuardField {
    Scalar,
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
    footprint: Option<prefix::Footprint>,
    project: &'p super::Project<'a>,
    owner: usize,
    expanding: Vec<(usize, usize)>,
    formula_fuel: usize,
    checked: Verification,
    implicit: Option<String>,
    projection: Option<String>,
    solver: Solver,
    old: Env,
    output: Option<(Ty, Option<Ty>)>,
    loop_depth: usize,
    early_exit: bool,
}

impl<'p, 'a> Verifier<'p, 'a> {
    fn new(project: &'p super::Project<'a>, owner: usize) -> Self {
        Self {
            footprint: None,
            project,
            owner,
            expanding: vec![],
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
        if let Some((ty, err_ty)) = self.choice_type(self.owner, ty, pos)? {
            let ok = self.solver.fresh(Sort::Bool);
            let value = self.solver.fresh(Sort::Int);
            s.facts.push(machine::range(&ty, &value));
            return Ok(if let Some(err_ty) = err_ty {
                let error = self.solver.fresh(Sort::Int);
                s.facts.push(machine::range(&err_ty, &error));
                Term::Outcome {
                    ty,
                    err_ty,
                    ok,
                    value,
                    error,
                }
            } else {
                Term::CheckedInt {
                    ty,
                    some: ok,
                    value,
                }
            });
        }
        Ok(match ty {
            TypeName::Named(n) if n == "i64" => {
                let v = self.solver.fresh(Sort::Int);
                s.facts.push(v.between(i64::MIN, i64::MAX));
                Term::Int(v)
            }
            TypeName::Named(n) if n == "bool" => Term::Bool(self.solver.fresh(Sort::Bool)),
            TypeName::Named(n) if let Some(t) = machine::unsigned(n) => {
                let v = self.solver.fresh(Sort::Int);
                s.facts.push(machine::range(&t, &v));
                Term::Word(t, v)
            }
            TypeName::Named(n) if self.solver.orders.contains_key(n) => {
                Term::Element(n.clone(), self.solver.fresh(Sort::Int))
            }
            _ if ty.bounded_parts().is_some() => Term::Finite(self.solver.fresh(Sort::Int)),
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "Vec" && arguments.len() == 1 => {
                let len = self.solver.fresh(Sort::Int);
                s.facts.push(len.between(0, i64::MAX));
                let data = self.solver.fresh(Sort::Array);
                let seq = Seq {
                    counts: data.counts(&len),
                    data,
                    len,
                    element: arguments[0].to_string(),
                };
                s.facts.extend(seq.element_range(&mut self.solver));
                Term::Seq(seq)
            }
            _ => return Err(error(pos, format!("unsupported contract parameter {ty}"))),
        })
    }

    fn conditions(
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
        for (slot, clause) in c.requires.iter().enumerate() {
            let goal = self.clause(s, clause)?;
            if caller.is_none() {
                self.checked.guards.conditions.push(goal.clone());
            }
            self.solver.require(s, caller, goal, "requires", slot);
        }
        Ok(())
    }

    fn clause(&mut self, s: &State, clause: &Clause<'_>) -> Result<V, Diagnostic> {
        let mut scope = s.clone();
        let pos = clause.pos;
        let mut quantified = None;
        if let Some((var, domain)) = &clause.quantifier {
            let Term::Domain(lo, hi) = self.eval(s, domain, true)? else {
                return Err(error(pos, "expected an index domain"));
            };
            let i = self.solver.fresh(Sort::Int);
            self.solver.labels.index(&i, var);
            if scope
                .vars
                .insert((*var).into(), Term::Int(i.clone()))
                .is_some()
            {
                return Err(error(pos, "index shadows a binding"));
            }
            let bounds = lo.le(&i).and(i.lt(hi));
            scope.facts.push(bounds.clone());
            quantified = Some((i, bounds));
        }
        let value = self.eval(&scope, &clause.goal, true)?;
        let mut goal = value.bool(pos)?.to_owned();
        if let Some((i, bounds)) = quantified {
            goal = i.forall(bounds.implies(goal));
        }
        Ok(goal)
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

    pub(super) fn known_length(&self, mut id: usize) -> Option<usize> {
        let mut extra = 0usize;
        loop {
            id = self.original_id(id);
            if id < self.first_local_step() {
                return None;
            }
            if let Some(&source) = self.slice_lengths.get(&id) {
                id = source;
                continue;
            }
            let step = self.original(id);
            match &step.instruction {
                Instruction::Apply(Operator::Vector, items) => {
                    return items.len().checked_add(extra);
                }
                Instruction::Literal(Value::Vector(_, items)) => {
                    return items.0.len().checked_add(extra);
                }
                Instruction::Apply(
                    Operator::SetElement | Operator::StoreElement | Operator::ReserveHint,
                    args,
                ) => id = args[0],
                Instruction::Apply(Operator::Append, args) => {
                    extra = extra.checked_add(1)?;
                    id = args[0];
                }
                Instruction::Apply(Operator::Slice, args) => {
                    let fixed = |id| {
                        let (lo, hi) = self.bounds(id, 8);
                        (lo == hi).then_some(lo)
                    };
                    let n = fixed(args[2])? - fixed(args[1])?;
                    return usize::try_from(n).ok()?.checked_add(extra);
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
            && c.slices.len() == usize::from(c.implicit.is_some())
            && !f
                .parameters
                .iter()
                .any(|p| p.ty.as_ref().and_then(TypeName::bounded_parts).is_some())
        {
            return Ok(());
        }
        let mut v = Verifier::new(self.project, owner);
        v.declare_orders(f)?;
        let mut s = State::default();
        let mut inputs = HashMap::<usize, Term>::new();
        for (p, &id) in f.parameters.iter().zip(ids) {
            let mut value = v.input(
                &mut s,
                p.ty.as_ref()
                    .ok_or_else(|| error(pos, "missing parameter type"))?,
                pos,
            )?;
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
                Term::Word(ty, x) => {
                    if ty != &self.steps[id].ty {
                        return Err(error(pos, "unsigned argument type mismatch"));
                    }
                    if let Instruction::Literal(v) = &self.steps[origin].instruction
                        && let Some(n) = v.unsigned()
                    {
                        s.facts.push(x.eqv(i128::from(n)));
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
                Term::CheckedInt { .. } | Term::Outcome { .. } => {
                    self.constructor_facts(origin, &value, &mut s.facts);
                }
                Term::Seq(xs) => {
                    if let Some(len) = self.known_length(id) {
                        s.facts.push(xs.len.eqv(len));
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
