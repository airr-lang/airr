//! A named proposition is elaborated in its defining module, with a fresh
//! lexical scope. Only evaluated arguments and the caller's facts cross it.
use super::*;
use crate::modules::Project;
use airr_proof_ir::vc::Node;

#[derive(Clone, serde::Serialize)]
pub(super) struct Use {
    name: String,
    pub(super) call: Position,
    caller: usize,
    pub(super) owner: usize,
    pub(super) definition: Position,
    #[serde(skip)]
    pub(super) arguments: Vec<Term>,
    body: Position,
    first: usize,
    end: usize,
    pub(super) formula: V,
}

impl Use {
    fn explain(&self, project: &Project<'_>, e: &mut Diagnostic) {
        let module = &project.modules[self.owner];
        let pos = self.body;
        let condition: String = module
            .source_text
            .lines()
            .nth(pos.line.saturating_sub(1))
            .unwrap_or("")
            .trim()
            .chars()
            .take(200)
            .collect();
        e.message.push_str(&format!(
            "\n  predicate {} called at {}:{}:{}, condition at {}:{}:{}  {}",
            self.name,
            project.modules[self.caller].source,
            self.call.line,
            self.call.column,
            module.source,
            pos.line,
            pos.column,
            condition
        ));
    }
}

pub(super) fn explain(project: &Project<'_>, solver: &Solver, e: &mut Diagnostic) {
    if solver.predicates.is_empty() {
        return;
    }
    // V clones share their nodes. Use identity only for source reporting,
    // so two distinct calls that elaborate to equal formulas stay distinct.
    let mut nodes = HashSet::new();
    let mut operations = HashSet::new();
    let mut stack = Vec::new();
    for goal in &solver.conditions.goals {
        if (goal.line, goal.column) == (e.pos.line, e.pos.column) {
            operations.insert(goal.operation);
            stack.push(&goal.conclusion);
            stack.extend(&goal.facts);
        }
    }
    while let Some(v) = stack.pop() {
        if !nodes.insert(std::ptr::from_ref(v.node())) {
            continue;
        }
        match v.node() {
            Node::And(a, b) | Node::Or(a, b) | Node::Implies(a, b) | Node::Eq(a, b) => {
                stack.extend([a, b])
            }
            Node::Not(a) | Node::All(_, a) => stack.push(a),
            _ => (),
        }
    }
    let mut seen = HashSet::new();
    for site in solver.predicates.iter().rev() {
        if (nodes.contains(&std::ptr::from_ref(site.formula.node()))
            || operations
                .iter()
                .any(|id| (site.first..site.end).contains(id)))
            && seen.insert((site.caller, site.call))
        {
            site.explain(project, e);
            if seen.len() == 16 {
                break;
            }
        }
    }
}

// Return whether a record or a vector of records occurs in this signature.
pub(super) fn signature(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<bool, Diagnostic> {
    let mut names = HashSet::new();
    let mut has_record = false;
    let mut record_parameters = HashSet::new();
    let mut elements = Vec::new();
    if let Some((length, _)) = f.contract.implicit {
        names.insert(length);
    }
    for p in &f.parameters {
        if p.mutable
            || p.default.is_some()
            || matches!(p.name, "result" | "true" | "false" | "NULL")
            || !names.insert(p.name)
        {
            return Err(error(
                f.pos,
                "expected distinct read-only predicate parameters",
            ));
        }
        match p.ty.as_ref() {
            Some(TypeName::Named(n))
                if matches!(n.as_str(), "Nat" | "i64" | "bool")
                    || float::format(n).is_some()
                    || machine::unsigned(n).is_some() =>
            {
                ()
            }
            Some(TypeName::Applied {
                constructor,
                arguments,
            }) if p.reference
                && constructor == "Vec"
                && matches!(&arguments[..], [TypeName::Named(n)] if matches!(n.as_str(),"i64"|"bool")
                    || machine::unsigned(n).is_some() || f.generics.contains(&n.as_str())) =>
            {
                ()
            }
            Some(TypeName::Named(n)) if f.generics.contains(&n.as_str()) => {
                elements.push((p.name, n.as_str()));
            }
            Some(ty)
                if match record::vector_item(ty) {
                    Some(item) => {
                        p.reference && record::declaration(project, owner, item, f.pos)?.is_some()
                    }
                    None => record::declaration(project, owner, ty, f.pos)?.is_some(),
                } =>
            {
                has_record = true;
                // record_input resolves the complete type, including every
                // nested argument, in this declaration's own module.
                for &t in &f.generics {
                    if ty.any_name(&|n| n == t) {
                        record_parameters.insert(t);
                    }
                }
            }
            _ => {
                return Err(error(
                    f.pos,
                    format!("unsupported predicate parameter {}", p.name),
                ));
            }
        }
    }
    // Infer an opaque element only through a record in the same signature.
    // A standalone type variable may belong to a different proof language.
    for (name, ty) in elements {
        if !record_parameters.contains(ty) {
            return Err(error(
                f.pos,
                format!("unsupported predicate parameter {name}"),
            ));
        }
    }
    let equality = project.contracts.borrow().equality_trait;
    if !f.const_parameters.is_empty()
        || f.bounds.iter().any(|(t, bound)| {
            !bound.arguments.is_empty()
                || !bound.equalities.is_empty()
                || bound.call_signature
                || !(order::is_preorder(project, owner, bound, f.pos)
                    || record_parameters.contains(t)
                        && equality.is_some_and(|id| {
                            project.trait_id(owner, bound, f.pos).ok() == Some(id)
                        }))
        })
        || f.generics
            .iter()
            .any(|t| !record_parameters.contains(t) && !f.bounds.iter().any(|(name, _)| name == t))
    {
        return Err(error(
            f.pos,
            "expected a record element, a concrete type or a supported comparison bound",
        ));
    }
    Ok(has_record)
}

pub(super) fn parameters<'p, 'a>(
    v: &mut Verifier<'p, 'a>,
    f: &'p Function<'a>,
) -> Result<State, Diagnostic> {
    let mut state = State::default();
    v.declare_bounds(&mut state, f)?;
    let mut inputs = Vec::new();
    for p in &f.parameters {
        let ty = p.ty.as_ref().unwrap();
        let mut term = if ty.is_nat() {
            let n = v.solver.fresh(Sort::Int);
            state.facts.push(V::from(0).le(&n));
            Term::Int(n)
        } else if let TypeName::Named(n) = ty
            && f.generics.contains(&n.as_str())
        {
            Term::Element(n.clone(), v.solver.fresh(Sort::Int))
        } else {
            v.parameter(&mut state, f, p)?
        };
        if let Term::Record(r) = &mut term
            && f.parameters.len() > 1
        {
            r.identity = Some(v.solver.fresh(Sort::Int));
        }
        inputs.push((p.name, term));
    }
    // The container that supplies an element's layout may come last.
    for (name, mut term) in inputs {
        if let Term::Record(r) = &mut term {
            v.bind_element_fields(r, f.pos)?;
            v.invariants(&mut state, &term, None)?;
        }
        state.vars.insert(name.into(), term);
    }
    v.proof = Some(f);
    Ok(state)
}

// Check even unused declarations. Only definedness obligations are proved
// here. The formula itself is a definition, never an assumed theorem.
pub(super) fn validate(
    project: &Project<'_>,
    owner: usize,
    index: usize,
) -> Result<(), Diagnostic> {
    let (f, body) = &project.modules[owner].file.relations[index];
    signature(project, owner, f)?;
    let mut v = Verifier::new(project, owner);
    v.expanding.push((owner, index));
    let mut state = parameters(&mut v, f)?;
    v.conditions(f, &mut state, None)?;
    let formula = v.clause(&state, body)?;
    v.solver
        .conditions
        .check_expression(&formula, Sort::Bool, &mut v.formula_fuel)
        .map_err(|e| error(body.pos, e.to_string()))?;
    if v.solver.mark() != 0 {
        v.solver.check(project, owner, f, None)?;
    }
    Ok(())
}

impl Verifier<'_, '_> {
    // Both predicates and lemmas may select readers using their declared
    // bounds. Check those bounds on the actual element types before use.
    pub(super) fn check_proof_bounds(
        &mut self,
        scope: &State,
        owner: usize,
        f: &Function<'_>,
        at: Position,
    ) -> Result<(), Diagnostic> {
        for (t, bound) in &f.bounds {
            let Some(actual) = scope.elements.get(*t) else {
                continue;
            };
            let id = self.project.trait_id(owner, bound, f.pos)?;
            let equality = self.project.contracts.borrow().equality_trait == Some(id);
            let valid = if let Some(ty) = scope.concrete.get(*t) {
                if self.project.candidates(id, ty, Some(&[]), at)?.len() != 1 {
                    let bound = self.project.trait_decl(id).name;
                    return Err(error(at, format!("{} requires {bound} for {ty:?}", f.name)));
                }
                if equality {
                    self.equality_types.insert(actual.clone());
                } else if !self.solver.orders.contains_key(actual) {
                    let rank = self.solver.fresh(Sort::Array);
                    self.solver.orders.insert(actual.clone(), rank);
                }
                true
            } else if equality {
                if self.equality_types.contains(actual) {
                    continue;
                }
                let concrete = match actual.as_str() {
                    "i64" => Some(Ty::I64),
                    "bool" => Some(Ty::Bool),
                    _ => machine::unsigned(actual),
                };
                match concrete {
                    Some(ty) => self.project.candidates(id, &ty, Some(&[]), at)?.len() == 1,
                    None => false,
                }
            } else {
                actual == "i64" || self.solver.orders.contains_key(actual)
            };
            if !valid {
                let bound = self.project.trait_decl(id).name;
                return Err(error(
                    at,
                    format!("{} requires {bound} for {actual}", f.name),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn predicate(
        &mut self,
        state: &State,
        (owner, index): (usize, usize),
        name: &str,
        mut args: Vec<Term>,
        at: Position,
    ) -> Result<Term, Diagnostic> {
        let (f, body) = &self.project.modules[owner].file.relations[index];
        signature(self.project, owner, f)?;
        if self.expanding.contains(&(owner, index)) {
            return Err(error(at, format!("recursive predicate {name}")));
        }
        if self.expanding.len() >= 32 || self.solver.predicates.len() + self.expanding.len() >= 4096
        {
            return Err(error(at, "predicate expansion limit exceeded"));
        }
        if args.len() != f.parameters.len() {
            return Err(error(
                at,
                format!("predicate {name} expects {} arguments", f.parameters.len()),
            ));
        }
        let first = self.solver.mark();
        let mut scope = state.scope();
        let mut elements = vec![];
        for (p, arg) in f.parameters.iter().zip(&mut args) {
            let ty = p.ty.as_ref().unwrap();
            self.project_record_argument(owner, f, ty, arg, at)?;
            // A chain can double an argument on every call even when the
            // last predicate ignores it. Bound it before substitution.
            let mut check = |x: &V, sort| {
                self.solver
                    .conditions
                    .check_expression(x, sort, &mut self.formula_fuel)
                    .map_err(|e| error(at, format!("predicate {name}: {e}")))
            };
            let element = matches!(ty, TypeName::Named(n) if f.generics.contains(&n.as_str()));
            let snapshot;
            if element {
                // Its record can occur later in the parameter list.
                elements.push(p);
            }
            let arg = if element
                && let Term::Record(r) = arg
                && let Some(x) = r.element()
            {
                snapshot = x;
                &snapshot
            } else {
                arg
            };
            match (ty, arg) {
                (_, Term::Element(_, x)) if element => check(x, Sort::Int)?,
                (TypeName::Named(n), Term::Int(x)) if n == "Nat" => {
                    check(x, Sort::Int)?;
                    let bound = V::from(0).le(x);
                    if !state.facts.contains(&bound)
                        && !matches!(x.node(),Node::Int(n) if *n >= 0)
                        && !state
                            .vars
                            .values()
                            .any(|t| matches!(t,Term::Seq(s) if s.len == *x))
                    {
                        self.solver
                            .prove(state, at, "predicate Nat argument", &bound);
                    }
                }
                (TypeName::Named(n), Term::Int(x)) if n == "i64" || element => {
                    check(x, Sort::Int)?;
                    let bound = x.between(i64::MIN, i64::MAX);
                    if !state.facts.contains(&bound)
                        && !matches!(x.node(),Node::Int(n) if i64::try_from(*n).is_ok())
                    {
                        self.solver
                            .prove(state, at, "predicate i64 argument", &bound);
                    }
                }
                (TypeName::Named(n), Term::Word(t, x))
                    if element || machine::unsigned(n).as_ref() == Some(t) =>
                {
                    check(x, Sort::Int)?;
                    let bound = machine::range(t, x);
                    if !state.facts.contains(&bound) {
                        self.solver
                            .prove(state, at, "predicate integer argument", &bound);
                    }
                }
                (TypeName::Named(n), Term::Bool(x)) if n == "bool" || element => {
                    check(x, Sort::Bool)?
                }
                (TypeName::Named(n), Term::Float(fmt, rank, bits)) if n == fmt.name() => {
                    check(rank, Sort::Int)?;
                    check(bits, Sort::Int)?;
                }
                (
                    TypeName::Applied {
                        constructor,
                        arguments,
                    },
                    Term::Seq(xs),
                ) if constructor == "Vec" => {
                    // Keep the caller's element identity and rank array. Each
                    // formal type variable must have one consistent actual.
                    check(&xs.len, Sort::Int)?;
                    check(&xs.data, Sort::Array)?;
                    check(&xs.counts, Sort::Array)?;
                    let item = &arguments[0];
                    let needs_order = matches!(item, TypeName::Named(t) if f.bounds.iter().any(|(n, bound)| {
                        *n == t && order::is_preorder(self.project, owner, bound, f.pos)
                    }));
                    if (needs_order
                        && xs.element != "i64"
                        && !self.solver.orders.contains_key(&xs.element))
                        || !self.match_sequence_item(owner, f, &mut scope, item, &xs.element)?
                    {
                        return Err(error(
                            at,
                            format!("predicate {name} expects {}: {ty}", p.name),
                        ));
                    }
                }
                (_, Term::Record(r))
                    if record::declaration(self.project, owner, ty, f.pos)? == Some(r.decl)
                        && r.matches(self.project, owner, ty, f, &mut scope)? =>
                {
                    ()
                }
                _ => {
                    return Err(error(
                        at,
                        format!("predicate {name} expects {}: {ty}", p.name),
                    ));
                }
            }
            scope.vars.insert(p.name.into(), arg.clone());
        }
        self.check_proof_bounds(&scope, owner, f, at)?;
        for p in elements {
            if !observations::matches_reader_type(&scope, p.ty.as_ref(), &scope.vars[p.name]) {
                return Err(error(
                    at,
                    format!(
                        "incompatible element for predicate {name} parameter {}",
                        p.name
                    ),
                ));
            }
        }
        if let Some((length, base)) = f.contract.implicit {
            let len = scope.get(base, at)?.seq(at)?.len.clone();
            scope.vars.insert(length.into(), Term::Int(len));
        }
        // Goal numbers are part of replay. Use declaration order.
        for p in &f.parameters {
            let Some(bound) = f.contract.slices.get(p.name) else {
                continue;
            };
            let length = match bound {
                TypeName::Named(n) => scope.get(n, at)?.int(at)?.clone(),
                TypeName::Const(crate::parser::ConstLiteral::Integer(n)) => V::from(*n),
                _ => return Err(error(at, "invalid predicate slice length")),
            };
            let actual = &scope.vars[p.name].seq(at)?.len;
            if actual != &length {
                self.solver
                    .prove(state, at, "predicate slice length", &actual.eqv(length));
            }
        }
        let caller = std::mem::replace(&mut self.owner, owner);
        let proof = self.proof.replace(f);
        self.expanding.push((owner, index));
        let result = self.clause(&scope, body);
        self.expanding.pop();
        self.proof = proof;
        self.owner = caller;
        let formula = result.map_err(|e| {
            error(
                at,
                format!(
                    "predicate {name}: {}",
                    e.at(&self.project.modules[owner].source)
                ),
            )
        })?;
        self.solver
            .conditions
            .check_expression(&formula, Sort::Bool, &mut self.formula_fuel)
            .map_err(|e| error(at, format!("predicate {name}: {e}")))?;
        self.solver.predicates.push(Use {
            name: name.into(),
            call: at,
            caller,
            owner,
            definition: f.pos,
            arguments: args,
            body: body.pos,
            first,
            end: self.solver.mark(),
            formula: formula.clone(),
        });
        Ok(Term::Bool(formula))
    }
}

impl Verifier<'_, '_> {
    // Contract elaboration already expanded named predicates. Follow the
    // exact call nodes rather than looking for equal formulas elsewhere.
    // The opened sequent gets its own certificate. The original, closed
    // statement is still checked independently and is the only result
    // exported to the enclosing program.
    pub(super) fn open_contract_goal(
        &mut self,
        state: &State,
        clause: &Clause<'_>,
        goal: &V,
    ) -> Result<(), Diagnostic> {
        use crate::parser::ContractStep;
        if clause.steps.is_empty() {
            return Ok(());
        }
        let mut current = goal;
        let mut introduced = Vec::new();
        let mut scope = state.clone();
        let mut opened = HashSet::new();
        let mut names = HashSet::new();
        let mut last = clause.pos;
        for step in &clause.steps {
            match step {
                ContractStep::Unfold(name, at) => {
                    let Some(crate::modules::Item::Relation(owner, i)) =
                        self.project.resolve_item(self.owner, name, *at, None)?
                    else {
                        return Err(error(
                            *at,
                            format!("expected a contract predicate, found {name}"),
                        ));
                    };
                    let pos = self.project.modules[owner].file.relations[i].0.pos;
                    if !self.solver.predicates.iter().any(|p| {
                        (p.owner, p.definition) == (owner, pos)
                            && std::ptr::eq(p.formula.node(), current.node())
                    }) || !opened.insert((owner, pos, std::ptr::from_ref(current.node())))
                    {
                        return Err(error(
                            *at,
                            format!("cannot unfold {name} at the current goal"),
                        ));
                    }
                    last = *at;
                }
                ContractStep::Intro(name, at) => {
                    if state.vars.contains_key(*name) || !names.insert(*name) {
                        return Err(error(
                            *at,
                            format!("duplicate contract proof binding {name}"),
                        ));
                    }
                    current = match current.node() {
                        Node::All(i, body) => {
                            self.solver.labels.binder(*i, name);
                            introduced.push(*i);
                            body
                        }
                        Node::Implies(p, q) => {
                            scope.assume(p.clone(), None);
                            q
                        }
                        _ => {
                            return Err(error(*at, "intro expects a universal goal or implication"));
                        }
                    };
                    last = *at;
                }
            }
        }
        let first = self
            .solver
            .prove(&scope, last, "opened contract goal", current);
        self.solver.conditions.goals[first].introduced = introduced;
        self.solver.site(first, last, "contract steps");
        Ok(())
    }
}
