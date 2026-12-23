//! Expand selected read-only implementations on a symbolic snapshot.
//! A law sees the resulting observations, never the representation.
use super::*;
use crate::{
    modules::{FunctionId, Item, Project, ReadMethod, ReadReceiver, TraitId},
    parser::{Access, TraitImpl},
};

#[derive(serde::Serialize)]
pub(super) struct Instance {
    declaration: (usize, Position),
    receiver: String,
    methods: Vec<(usize, Position)>,
}

#[derive(Default)]
pub(super) struct Reads {
    pub(super) operations: HashMap<String, ReadMethod>,
    // Only a clause that collects guarded postconditions can use a loop
    // summary. Predicate expansion has no such scope of its own.
    lemma_clause: bool,
    // Effects of a verified loop reader on this law clause only.
    conclusions: Vec<(V, Option<Origin>)>,
    pub(super) stack: Vec<FunctionId>,
    source: Option<(usize, usize)>,
    steps: usize,
    entry: usize,
    exits: Vec<(V, Term)>,
}

impl Reads {
    // The ordinary block verifier retains branch facts on every early exit.
    // Recombine these values, without exporting any branch-local assumptions.
    pub(super) fn capture(&mut self, s: &State, result: &Term) -> bool {
        if self.stack.is_empty() {
            return false;
        }
        let guard = s.facts[self.entry..]
            .iter()
            .fold(V::boolean(true), |a, b| a.and(b));
        self.exits.push((guard, result.clone()));
        true
    }
}

fn receiver_bindings(
    project: &Project<'_>,
    owner: usize,
    receiver: &TypeName,
    generics: &[&str],
    record: &record::Record,
    pos: Position,
) -> Result<HashMap<String, Ty>, Diagnostic> {
    let args = match receiver {
        TypeName::Applied { arguments, .. } => arguments.as_slice(),
        _ => &[],
    };
    let pairs = args.iter().zip(record.arguments.iter().map(|arg| &arg.ty));
    let bindings = record::match_arguments(project, owner, generics, pairs, pos)?
        .ok_or_else(|| error(pos, "conflicting receiver type arguments"))?;
    Ok(generics
        .iter()
        .zip(bindings)
        .filter_map(|(&name, value)| Some((name.to_owned(), value?)))
        .collect())
}

// Instantiate the reader's own type parameters on the current snapshot.
// In particular, Lookup for MyVec<T> can be used by a law for MyVec<U>.
fn bind_reader_types(
    project: &Project<'_>,
    target: ReadMethod,
    receiver: &Term,
    scope: &mut State,
    pos: Position,
) -> Result<(), Diagnostic> {
    let Term::Record(record) = receiver else {
        return Err(error(pos, "expected a record for a read-only method"));
    };
    let id = target.definition;
    let (ty, generics) = match id {
        FunctionId::Default(trait_id, _) => {
            // Instantiate the impl first, then enter the trait's namespace.
            // For example Lookup<U> for MyVec<U> can provide Lookup<E>'s
            // default on MyVec<i64>, where both U and E denote i64.
            let (m, b) = target
                .source
                .expect("a default reader needs a concrete impl");
            let imp = &project.modules[m].file.implementations[b];
            let types = receiver_bindings(project, m, &imp.receiver, &imp.generics, record, pos)?;
            let key = |ty| {
                let ty = project.bound_type(m, ty, &types, None, pos)?;
                record::element_key(project, &ty, pos)
            };
            for (i, &name) in project.trait_decl(trait_id).parameters.iter().enumerate() {
                let arg = imp.trait_name.arguments.get(i).unwrap_or(&imp.receiver);
                scope.elements.insert(name.into(), key(arg)?);
            }
            if let Some(item) = project.implementation_item(m, b, types)? {
                scope.elements.insert(
                    "Self::Item".into(),
                    record::element_key(project, &item, pos)?,
                );
            }
            return Ok(());
        }
        FunctionId::Inherent(m, b, _) => {
            let imp = &project.modules[m].file.inherent[b];
            (&imp.receiver, &imp.generics)
        }
        FunctionId::Override(m, b, _) => {
            let imp = &project.modules[m].file.implementations[b];
            let types = receiver_bindings(project, m, &imp.receiver, &imp.generics, record, pos)?;
            if let Some(item) = project.implementation_item(m, b, types)? {
                scope.elements.insert(
                    "Self::Item".into(),
                    record::element_key(project, &item, pos)?,
                );
            }
            (&imp.receiver, &imp.generics)
        }
        _ => return Ok(()),
    };
    if let TypeName::Applied { arguments, .. } = ty {
        for (arg, actual) in arguments.iter().zip(&record.arguments) {
            if let TypeName::Named(n) = arg
                && generics.contains(&n.as_str())
                && !scope.bind_element(n, &actual.element)
            {
                return Err(error(pos, "conflicting receiver type arguments"));
            }
        }
    }
    if record
        .fields
        .values()
        .any(|field| matches!(field, Term::Seq(_) | Term::ElementOption { .. }))
    {
        let (owner, f) = project.function(id);
        let types = f
            .parameters
            .iter()
            .skip(1)
            .filter_map(|p| p.ty.as_ref())
            .chain(&f.returns);
        for ty in types {
            if let TypeName::Named(n) = ty
                && n != "Self::Item"
                && !scope.elements.contains_key(n)
                && record::declaration(project, owner, ty, pos)?.is_some()
            {
                let resolved = record::resolve(project, owner, ty, generics, pos)?;
                let key = record::element_key(project, &resolved, pos)?;
                if record.stores(&key) {
                    scope.bind_element(n, &key);
                }
            }
        }
    }
    Ok(())
}

pub(super) fn matches_reader_type(scope: &State, ty: Option<&TypeName>, value: &Term) -> bool {
    let Some(TypeName::Named(name)) = ty else {
        return false;
    };
    let actual = scope.elements.get(name).unwrap_or(name);
    match value {
        Term::Int(_) => actual == "i64",
        Term::Bool(_) => actual == "bool",
        Term::Element(element, _) => scope.elements.get(name) == Some(element),
        Term::Word(t, _) => machine::unsigned(actual).as_ref() == Some(t),
        _ => false,
    }
}

pub(super) fn inspect(block: &[Statement<'_>]) -> Result<(), Diagnostic> {
    for stmt in block {
        if stmt.reference || stmt.pattern.is_some() || !stmt.destination.is_empty() {
            return Err(error(
                stmt.position().unwrap_or(Position::START),
                "expected a pure read-only method",
            ));
        }
        inspect_expr(&stmt.expression)?;
    }
    Ok(())
}

fn inspect_expr(nodes: &Nodes<'_>) -> Result<(), Diagnostic> {
    for (expr, pos) in nodes {
        match expr {
            Expr::Name(_)
            | Expr::Number { .. }
            | Expr::TypedNumber(_)
            | Expr::Field(_)
            | Expr::IndexBase(_)
            | Expr::Index { range: false }
            | Expr::Return
            | Expr::ArgumentValue(_)
            | Expr::DottedName { .. }
            | Expr::Unary(Operator::Not | Operator::Neg)
            | Expr::Binary(
                Operator::Eq
                | Operator::Ne
                | Operator::Lt
                | Operator::Le
                | Operator::Gt
                | Operator::Ge
                | Operator::Add
                | Operator::Sub
                | Operator::Mul,
            ) => (),
            Expr::Callee { dotted: true, .. } => (),
            Expr::Method {
                arguments,
                types,
                field_first: false,
                ..
            }
            | Expr::Call {
                dotted: true,
                arguments,
                types,
                ..
            } if types.is_empty()
                && arguments
                    .iter()
                    .all(|a| a.label.is_none() && a.access == Access::Read) =>
            {
                ()
            }
            Expr::If { yes, no } => {
                inspect(yes)?;
                inspect(no.as_deref().unwrap_or_default())?;
            }
            Expr::While { condition, body } => {
                inspect_expr(condition)?;
                inspect(body)?;
            }
            Expr::Match(arms) => {
                for arm in arms {
                    inspect(&arm.body)?;
                }
            }
            Expr::Logical { rhs, .. } => inspect(std::slice::from_ref(rhs))?,
            _ => return Err(error(*pos, "expected a pure read-only method expression")),
        }
    }
    Ok(())
}

impl Verifier<'_, '_> {
    pub(super) fn law_clause(
        &mut self,
        s: &mut State,
        clause: &Clause<'_>,
    ) -> Result<V, Diagnostic> {
        self.read_expression(s, |v, s| v.clause(s, clause))
    }

    // Both proposition clauses and explicit theorem arguments may call a
    // verified loop reader. Keep its conclusions local to the same guard.
    pub(super) fn read_expression<R>(
        &mut self,
        s: &mut State,
        read: impl FnOnce(&mut Self, &State) -> Result<R, Diagnostic>,
    ) -> Result<R, Diagnostic> {
        self.reads.entry = s.facts.len();
        self.reads.lemma_clause = self.proof.is_some();
        let goal = read(self, s);
        self.reads.lemma_clause = false;
        let goal = goal?;
        for (fact, origin) in self.reads.conclusions.drain(..) {
            s.assume(fact, origin);
        }
        Ok(goal)
    }

    pub(super) fn law_read(
        &mut self,
        s: &State,
        receiver: &record::Record,
        fields: &Env,
        name: &str,
        args: &[Term],
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        if args.is_empty()
            && let Some(result) = fields.get(name)
        {
            return Ok(result.clone());
        }
        let target = *self
            .reads
            .operations
            .get(name)
            .ok_or_else(|| error(pos, format!("expected a read-only operation {name}")))?;
        self.observe(
            s,
            &Term::Record(Box::new(receiver.clone())),
            target,
            args,
            pos,
        )
    }

    pub(super) fn read_method(
        &mut self,
        s: &State,
        (value, receiver_name): (&Term, Option<&str>),
        name: &str,
        args: &[Term],
        pos: Position,
        logic: bool,
    ) -> Result<Term, Diagnostic> {
        if logic && let Some(f) = self.proof {
            // The same snapshot may be passed as both a generic and a
            // specialized argument. Preserve the formal selected by v.m().
            let mut types = f
                .parameters
                .iter()
                .filter(|p| match receiver_name {
                    Some(n) => p.name == n,
                    None => s.vars.get(p.name) == Some(value),
                })
                .filter_map(|p| p.ty.as_ref());
            let ty = types
                .next()
                .filter(|ty| types.all(|other| other == *ty))
                .ok_or_else(|| error(pos, "expected an unambiguous record parameter"))?;
            let scope = ReadReceiver::proof(self.owner, f, ty);
            let target = self
                .project
                .read_method_target(scope, name, args.len(), pos)?;
            if !self.reads.operations.is_empty() && self.reads.operations.get(name) != Some(&target)
            {
                return Err(error(
                    pos,
                    format!("method {name} differs from the selected trait operation"),
                ));
            }
            return self.observe(s, value, target, args, pos);
        }
        let caller = self
            .method
            .ok_or_else(|| error(pos, "expected a method on self"))?;
        if s.vars.get("self") != Some(value) && self.old.get("self") != Some(value) {
            return Err(error(pos, "expected a method on self"));
        }
        if !logic && s.dirty.is_some() {
            self.restore_receiver(&mut s.clone())?;
        }
        // A public clause or a default body denotes its own trait's
        // operations, even when a same-named inherent method is visible.
        let source = match caller {
            FunctionId::Override(m, block, _) if self.public_contract => Some((m, block)),
            FunctionId::Default(..) => self.reads.source,
            _ => None,
        };
        let target = if let Some((m, block)) = source {
            let imp = &self.project.modules[m].file.implementations[block];
            let definition = if let Some(slot) = imp.methods.iter().position(|f| f.name == name) {
                FunctionId::Override(m, block, slot)
            } else {
                let id = self.project.trait_id(m, &imp.trait_name, imp.pos)?;
                let slot = self
                    .project
                    .trait_decl(id)
                    .methods
                    .iter()
                    .position(|method| method.provided && method.function.name == name)
                    .ok_or_else(|| error(pos, format!("expected trait method {name}")))?;
                FunctionId::Default(id, slot)
            };
            ReadMethod { definition, source }
        } else {
            let scope = self.project.method_receiver(caller, pos)?;
            self.project
                .read_method_target(scope, name, args.len(), pos)?
        };
        // The abstract verification of a default already checks the trait
        // slot at lowering. Do not bind a shared call site to one override.
        if !logic && !matches!(caller, FunctionId::Default(..)) {
            self.checked.calls.insert(pos, target.definition);
            self.project
                .contracts
                .borrow_mut()
                .observed_calls
                .insert((caller, pos), target.definition);
        }
        self.observe(s, value, target, args, pos)
    }

    pub(super) fn observe(
        &mut self,
        s: &State,
        value: &Term,
        target: ReadMethod,
        args: &[Term],
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let project = self.project;
        let id = target.definition;
        let (owner, f) = project.function(id);
        if matches!(id, FunctionId::Default(..)) {
            if !f.contract.active() || target.source.is_none() {
                return Err(error(
                    pos,
                    "expected a verified default method on a concrete impl",
                ));
            }
            verify(project, owner, f).map_err(|e| e.in_file(&project.modules[owner].source))?;
        }
        if self.reads.stack.contains(&id) || self.reads.stack.len() >= 32 {
            return Err(error(
                pos,
                "recursive call or depth exceeded in pure read-only method",
            ));
        }
        self.reads.steps += 1;
        if self.reads.steps > 4096 {
            return Err(error(pos, "read-only method expansion limit exceeded"));
        }
        // A direct getter can return a full tagged field. Resolve its payload
        // in the impl's namespace, including generic and nested receivers.
        let choice = if let (
            FunctionId::Inherent(m, b, _),
            Term::Record(r),
            Some(ty @ TypeName::Applied { .. }),
        ) = (id, value, &f.returns)
            && !f.is_generic()
            && f.contract.loops.is_empty()
        {
            let imp = &project.modules[m].file.inherent[b];
            let types = receiver_bindings(project, m, &imp.receiver, &imp.generics, r, pos)?;
            let output = project.bound_type(m, ty, &types, None, f.pos)?;
            self.field_choice(&output, f.pos)?
        } else {
            None
        };
        if f.is_generic()
            || f.is_async
            || f.allow_panic
            || f.infer_raises
            || f.raises.is_some()
            || f.contract.decreases.is_some()
            || !f.contract.proofs.is_empty()
            || !f.contract.loops.is_empty()
                && !self.solver.indexed
                && self.reads.operations.get(f.name) != Some(&target)
                && !(self.reads.lemma_clause
                    && self.expanding.is_empty()
                    && !f.contract.ensures.is_empty())
            || args.is_empty()
                && (!f.contract.requires.is_empty()
                    || method::public(project, owner, f)
                        .is_some_and(|(_, p)| !p.contract.requires.is_empty()))
            || !matches!(&f.parameters[..], [p, rest @ ..] if p.name == "self" && p.reference && !p.mutable && rest.len() == args.len())
            || !matches!(&f.returns, Some(TypeName::Named(_))) && choice.is_none()
        {
            return Err(error(
                f.pos,
                "expected a pure read-only method with a supported signature",
            ));
        }
        inspect(&f.body).map_err(|e| e.in_file(&project.modules[owner].source))?;
        let mut input = s.scope();
        bind_reader_types(project, target, value, &mut input, pos)?;
        input.vars.insert("self".into(), value.clone());
        for (p, arg) in f.parameters[1..].iter().zip(args) {
            let element;
            let arg = if let Term::Record(r) = arg
                && let Some(x) = r.element()
            {
                element = x;
                &element
            } else {
                arg
            };
            let actual = match (p.ty.as_ref(), arg) {
                (Some(TypeName::Named(n)), Term::Bool(b))
                    if input.elements.get(n).is_some_and(|t| t == "bool")
                        && matches!(value, Term::Record(r) if r.arguments.iter().any(|a| a.element == "bool")) =>
                {
                    Term::bool_element(b)
                }
                _ => arg.clone(),
            };
            if !matches_reader_type(&input, p.ty.as_ref(), arg)
                || p.mutable
                || p.reference
                || p.default.is_some()
                || p.name == "result"
                || input.vars.insert(p.name.into(), actual).is_some()
            {
                return Err(error(
                    pos,
                    format!("invalid read-only argument for {}", f.name),
                ));
            }
        }
        // Share the formula namespace but isolate locals, exits, overflow sites
        // and old(self) from the caller.
        let mut child = Verifier::new(project, owner);
        child.method = Some(id);
        child.output = choice;
        child.reads.source = target.source;
        child.reads.stack = self.reads.stack.clone();
        child.reads.stack.push(id);
        child.reads.steps = self.reads.steps;
        std::mem::swap(&mut self.solver, &mut child.solver);
        child.declare_comparisons(f, &input)?;
        if !f.contract.loops.is_empty() {
            // A symbolic iteration is not the final return value. Verify
            // every loop and exit independently, then use the same checked
            // summary as a normal call with no writeback.
            verify(project, owner, f).map_err(|e| e.in_file(&project.modules[owner].source))?;
            let first = child.solver.mark();
            for arg in args {
                if let Term::Int(n) = arg {
                    // This contract was checked for machine inputs only.
                    child.solver.prove(
                        s,
                        pos,
                        "read-only argument range",
                        &n.between(i64::MIN, i64::MAX),
                    );
                }
            }
            if child.solver.indexed {
                let result = child.indexed_reader(f, input, pos)?;
                child.solver.site(first, pos, "call");
                std::mem::swap(&mut self.solver, &mut child.solver);
                self.reads.steps = child.reads.steps;
                return Ok(result);
            }
            let mut output = s.scope();
            let result = child.apply_summary(&mut output, input, id, first, pos, vec![], f)?;
            std::mem::swap(&mut self.solver, &mut child.solver);
            self.reads.steps = child.reads.steps;
            // Short-circuiting can guard the precondition of this call.
            // Do not export any conclusions outside the same branch.
            let path = &s.facts[self.reads.entry..];
            for (i, fact) in output.facts.into_iter().enumerate().skip(s.facts.len()) {
                let guarded = path.iter().rev().fold(fact, |v, guard| guard.implies(v));
                self.reads
                    .conclusions
                    .push((guarded, output.origins.get(&i).copied()));
            }
            return Ok(result);
        }
        // Discharge the callee's public preconditions at this use, before
        // its body can rely on them. Do not assume its postconditions.
        child.conditions(f, &mut input, Some(pos))?;
        child.reads.entry = input.facts.len();
        let mut result = child
            .block(f, &mut input, &f.body)
            .map_err(|e| e.in_file(&project.modules[owner].source))?;
        std::mem::swap(&mut self.solver, &mut child.solver);
        self.reads.steps = child.reads.steps;
        for (guard, exit) in child.reads.exits.into_iter().rev() {
            result = if result == Term::Exit {
                exit
            } else {
                body::join(&guard, &exit, &result, f.pos)?
            };
        }
        let valid = if child.output.is_some() {
            result.choice() == child.output
        } else {
            matches_reader_type(&input, f.returns.as_ref(), &result)
        };
        if !valid {
            return Err(error(f.pos, "unexpected read-only method result"));
        }
        project
            .contracts
            .borrow_mut()
            .observations
            .insert((owner, f.pos));
        Ok(result)
    }

    // The verified equation defines the answer for each admissible input.
    // Evaluate its RHS without a result binding, so a circular equation such
    // as result == result cannot invent an answer or leak a fact out of scope.
    fn indexed_reader(
        &mut self,
        f: &Function<'_>,
        mut input: State,
        pos: Position,
    ) -> Result<Term, Diagnostic> {
        let bad = || {
            error(
                pos,
                "indexed query needs a verified result == value or result <-> predicate",
            )
        };
        // A postcondition on the final value of a reassigned parameter
        // cannot be instantiated with its entry value.
        if !self
            .project
            .contracts
            .borrow()
            .verified(self.owner, f)
            .is_some_and(|summary| summary.typed_result && summary.reassigned.is_empty())
        {
            return Err(bad());
        }
        self.conditions(f, &mut input, Some(pos))?;
        for clause in &f.contract.ensures {
            if clause.quantifier.is_none()
                && let [
                    (Expr::Name(n), _),
                    rhs @ ..,
                    (Expr::Iff | Expr::Binary(Operator::Eq), _),
                ] = clause.goal.as_slice()
                && n == "result"
            {
                let value = self.eval(&input, rhs, true)?;
                if matches_reader_type(&input, f.returns.as_ref(), &value) {
                    return Ok(value);
                }
            }
        }
        Err(bad())
    }
}

pub(super) fn prove(
    project: &Project<'_>,
    owner: usize,
    imp: &TraitImpl<'_>,
    id: TraitId,
    required: &[TraitId],
) -> Result<(), Diagnostic> {
    let selected = project.law_methods(
        ReadReceiver::implementation(owner, imp),
        id,
        required,
        imp.pos,
    )?;
    let Some(Item::Struct(m, i)) = project.nominal_item(&selected.receiver) else {
        return Err(error(imp.pos, "expected a struct for borrowed trait laws"));
    };
    let decl = project.trait_decl(id);
    order::match_laws(project, owner, decl, imp, selected.item.as_ref())?;
    let definitions = selected.definitions;
    if decl.laws.is_empty() {
        return Ok(());
    }
    let receiver = record::resolve(project, owner, &imp.receiver, &imp.generics, imp.pos)?;
    let mut operations = HashMap::new();
    let mut getters = Vec::new();
    for &target in &definitions {
        let (module, f) = project.function(target.definition);
        if f.parameters.len() == 1 {
            getters.push((target, f));
            continue;
        }
        inspect(&f.body).map_err(|e| e.in_file(&project.modules[module].source))?;
        operations.insert(f.name.to_owned(), target);
        // A law may exercise only one index. Verify this override for all
        // admitted inputs, without imposing purity on unrelated impls.
        if let FunctionId::Override(m, block, _) = target.definition {
            project
                .contracts
                .borrow_mut()
                .methods
                .entry((module, f.pos))
                .or_insert_with(|| method::Method {
                    receiver: project.modules[m].file.implementations[block]
                        .receiver
                        .clone(),
                    definition: target.definition,
                    signature: None,
                });
        }
    }
    for law in &decl.laws {
        let proof = imp.laws.iter().find(|p| p.name == law.name).unwrap();
        let mut v = Verifier::new(project, id.owner);
        let mut s = State::default();
        v.reads.operations.clone_from(&operations);
        for p in &law.parameters {
            // The generic theorem quantifies over Int. Do not assume i64
            // bounds here or it would be stronger than the checked law.
            if let Some(TypeName::Named(n)) = &p.ty
                && n != "Self"
            {
                let arg = match n.as_str() {
                    "i64" => Term::Int(v.solver.fresh(Sort::Int)),
                    "bool" => Term::Bool(v.solver.fresh(Sort::Bool)),
                    "Self::Item" => {
                        let ty = selected
                            .item
                            .as_ref()
                            .ok_or_else(|| error(law.pos, "missing associated type Item"))?;
                        let resolved = record::resolve(project, owner, ty, &imp.generics, law.pos)?;
                        let element = record::element_key(project, &resolved, law.pos)?;
                        // Keep a vector element in the same logical sort as
                        // Seq::at, even for an impl specialized to Vec<bool>.
                        let receiver_arg = matches!(&imp.receiver, TypeName::Applied { arguments, .. }
                            if arguments.contains(ty));
                        if element == "i64"
                            || element == "bool" && !receiver_arg
                            || machine::unsigned(&element).is_some()
                        {
                            v.input(&mut s, ty, law.pos)?
                        } else {
                            Term::Element(element, v.solver.fresh(Sort::Int))
                        }
                    }
                    _ => return Err(error(law.pos, "invalid read-only law parameter")),
                };
                s.vars.insert(p.name.into(), arg);
                continue;
            }
            let value = v.record_input(&mut s, (m, i), Some(&receiver))?;
            v.invariants(&mut s, &value, None)?;
            v.solver.labels.record(p.name, &value);
            let mut results = Env::new();
            for &(definition, f) in &getters {
                let output = v.observe(&s, &value, definition, &[], f.pos)?;
                results.insert(f.name.into(), output);
            }
            let Term::Record(receiver) = value else {
                unreachable!()
            };
            s.vars.insert(
                p.name.into(),
                Term::Observations {
                    receiver,
                    fields: results,
                },
            );
        }
        v.solver.labels.parameters(law, &s.vars);
        for premise in &law.contract.requires {
            let fact = v.law_clause(&mut s, premise)?;
            s.facts.push(fact);
        }
        let goal = v.law_clause(&mut s, &law.contract.ensures[0])?;
        let start = v.solver.prove(&s, proof.pos, "trait law", &goal);
        v.solver.site(start, proof.pos, "trait law");
        v.solver.record_law = Some(Instance {
            declaration: (id.owner, law.pos),
            receiver: imp.receiver.to_string(),
            methods: definitions
                .iter()
                .map(|&id| {
                    let (module, f) = project.function(id.definition);
                    (module, f.pos)
                })
                .collect(),
        });
        v.solver.check(project, owner, proof, None)?;
    }
    Ok(())
}
