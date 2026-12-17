//! A named proposition is elaborated in its defining module, with a fresh
//! lexical scope. Only evaluated arguments and the caller's facts cross it.
use super::*;
use crate::modules::Project;
use airr_proof_ir::vc::Node;

#[derive(serde::Serialize)]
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
    formula: V,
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

pub(super) fn signature(
    project: &Project<'_>,
    owner: usize,
    f: &Function<'_>,
) -> Result<(), Diagnostic> {
    if !f.const_parameters.is_empty()
        || f.generics.len() != f.bounds.len()
        || f.generics.iter().zip(&f.bounds).any(|(t, (name, bound))| {
            t != name || !order::is_preorder(project, owner, bound, f.pos)
        })
    {
        return Err(error(
            f.pos,
            "expected concrete or TotalPreorder predicate parameter types",
        ));
    }
    let mut names = HashSet::new();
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
            _ => {
                return Err(error(
                    f.pos,
                    format!("unsupported predicate parameter {}", p.name),
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn inputs(v: &mut Verifier<'_, '_>, f: &Function<'_>) -> Result<State, Diagnostic> {
    v.declare_orders(f)?;
    let mut state = State::default();
    for p in &f.parameters {
        let ty = p.ty.as_ref().unwrap();
        let term = if ty.is_nat() {
            let n = v.solver.fresh(Sort::Int);
            state.facts.push(V::from(0).le(&n));
            Term::Int(n)
        } else {
            v.input(&mut state, ty, f.pos)?
        };
        state.vars.insert(p.name.into(), term);
    }
    v.conditions(f, &mut state, None)?;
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
    let state = inputs(&mut v, f)?;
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
    pub(super) fn predicate(
        &mut self,
        state: &State,
        (owner, index): (usize, usize),
        name: &str,
        args: Vec<Term>,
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
        for (p, arg) in f.parameters.iter().zip(&args) {
            let ty = p.ty.as_ref().unwrap();
            // A chain can double an argument on every call even when the
            // last predicate ignores it. Bound it before substitution.
            let mut check = |x: &V, sort| {
                self.solver
                    .conditions
                    .check_expression(x, sort, &mut self.formula_fuel)
                    .map_err(|e| error(at, format!("predicate {name}: {e}")))
            };
            match (ty, arg) {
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
                (TypeName::Named(n), Term::Int(x)) if n == "i64" => {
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
                    if machine::unsigned(n).as_ref() == Some(t) =>
                {
                    check(x, Sort::Int)?;
                    let bound = machine::range(t, x);
                    if !state.facts.contains(&bound) {
                        self.solver
                            .prove(state, at, "predicate integer argument", &bound);
                    }
                }
                (TypeName::Named(n), Term::Bool(x)) if n == "bool" => check(x, Sort::Bool)?,
                (TypeName::Applied { arguments, .. }, Term::Seq(xs)) => {
                    // Keep the caller's element identity and rank array. Each
                    // formal type variable must have one consistent actual.
                    let formal = arguments[0].to_string();
                    let matches = if f.generics.contains(&formal.as_str()) {
                        (xs.element == "i64" || self.solver.orders.contains_key(&xs.element))
                            && scope.bind_element(&formal, &xs.element)
                    } else {
                        formal == xs.element
                    };
                    if !matches {
                        return Err(error(
                            at,
                            format!("predicate {name} expects {}: {ty}", p.name),
                        ));
                    }
                    check(&xs.len, Sort::Int)?;
                    check(&xs.data, Sort::Array)?;
                    check(&xs.counts, Sort::Array)?;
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
        self.expanding.push((owner, index));
        let result = self.clause(&scope, body);
        self.expanding.pop();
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
