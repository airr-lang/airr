//! Read-only contract lemmas. A declaration has its own universal VC unit.
//! At a use site, prove the instantiated hypotheses first, then recheck the
//! original conclusion with just those hypotheses and the input bounds.
use super::*;
use crate::modules::{Item, Project};

#[derive(serde::Serialize)]
pub(super) struct Use {
    name: String,
    pub(super) owner: usize,
    pub(super) definition: Position,
    call: Position,
    arguments: Env,
    requires: Vec<usize>,
    pub(super) conclusion: usize,
}

pub(super) struct Pattern<'a> {
    owner: usize,
    definition: Position,
    names: Vec<&'a str>,
}

// Invert only a direct application of a named predicate to distinct formals.
// This makes inference unambiguous even if the body ignores an argument.
fn pattern<'a>(
    project: &Project<'_>,
    owner: usize,
    f: &'a Function<'_>,
) -> Result<Pattern<'a>, Diagnostic> {
    let post = &f.contract.ensures[0];
    let bad = || {
        error(
            post.pos,
            "lemma conclusion must apply a predicate to distinct parameters exactly once",
        )
    };
    let [
        (Expr::Callee { .. }, _),
        args @ ..,
        (
            Expr::Call {
                name,
                dotted: false,
                ..
            },
            _,
        ),
    ] = post.goal.as_slice()
    else {
        return Err(bad());
    };
    let Some(Item::Relation(module, index)) = project.resolve_item(owner, name, post.pos, None)?
    else {
        return Err(bad());
    };
    let pred = &project.modules[module].file.relations[index].0;
    if post.quantifier.is_some() || args.len() != pred.parameters.len() * 2 {
        return Err(bad());
    }
    let mut params: HashMap<_, _> = f.parameters.iter().map(|p| (p.name, &p.ty)).collect();
    let mut names = vec![];
    for (pair, p) in args.chunks_exact(2).zip(&pred.parameters) {
        let [(Expr::Name(n), _), (Expr::ArgumentValue(1), _)] = pair else {
            return Err(bad());
        };
        if params.remove(n.as_str()) != Some(&p.ty) {
            return Err(bad());
        }
        names.push(n.as_str());
    }
    // Infer only the direct predicate arguments. Other scalar parameters
    // must be supplied by name and receive the same input bounds on use.
    if params.values().any(|ty| {
        !matches!(ty, Some(TypeName::Named(n))
        if matches!(n.as_str(), "Nat" | "i64" | "bool") || machine::unsigned(n).is_some())
    }) {
        return Err(bad());
    }
    Ok(Pattern {
        owner: module,
        definition: pred.pos,
        names,
    })
}

pub(super) fn validate<'a>(
    project: &Project<'_>,
    owner: usize,
    f: &'a Function<'_>,
) -> Result<Pattern<'a>, Diagnostic> {
    predicate::signature(project, owner, f)?;
    let pat = pattern(project, owner, f)?;
    if project.contracts.borrow().verified(owner, f).is_none() {
        let mut v = Verifier::new(project, owner);
        let state = predicate::inputs(&mut v, f)?;
        let post = &f.contract.ensures[0];
        let start = v.solver.mark();
        let conclusion = v.clause(&state, post)?;
        let id = v.solver.prove(&state, post.pos, "ensures", &conclusion);
        v.solver.lemma_goal = Some((owner, id));
        v.solver.site(start, post.pos, "ensures");
        v.solver.check(project, owner, f, None)?;
        project
            .contracts
            .borrow_mut()
            .record_body(owner, f, v.checked);
    }
    Ok(pat)
}

impl Verifier<'_, '_> {
    pub(super) fn apply_lemma(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        before: usize,
    ) -> Result<usize, Diagnostic> {
        let application = clause.apply.as_ref().expect("apply tactic");
        let (name, at) = (application.name.as_str(), application.pos);
        let Some(Item::Lemma(owner, index)) =
            self.project.resolve_item(self.owner, name, at, None)?
        else {
            return Err(error(
                at,
                format!("expected a contract lemma, found {name}"),
            ));
        };
        let module = &self.project.modules[owner];
        let f = &module.file.lemmas[index];
        // An import can be used before its defining module is visited.
        let pat = validate(self.project, owner, f).map_err(|e| e.in_file(&module.source))?;
        // Nested calls finish first. Only the outermost predicate can match.
        let mismatch = || {
            error(
                at,
                format!("conclusion of {name} does not match the local goal"),
            )
        };
        let Some((Expr::Call { dotted: false, .. }, pos)) = clause.goal.last() else {
            return Err(mismatch());
        };
        let target = self.solver.predicates[before..]
            .last()
            .ok_or_else(mismatch)?;
        if clause.quantifier.is_some()
            || *pos != target.call
            || (target.owner, target.definition) != (pat.owner, pat.definition)
        {
            return Err(mismatch());
        }
        let mut vars: Env = pat
            .names
            .into_iter()
            .zip(&target.arguments)
            .map(|(n, t)| (n.into(), t.clone()))
            .collect();
        let first = self.solver.mark();
        for (parameter, expression) in &application.arguments {
            let Some(p) = f.parameters.iter().find(|p| p.name == *parameter) else {
                return Err(error(at, format!("unknown lemma parameter {parameter}")));
            };
            if vars.contains_key(*parameter) {
                return Err(error(
                    at,
                    format!("duplicate or inferred lemma argument {parameter}"),
                ));
            }
            let value = self.eval(s, expression, true)?;
            match (&p.ty, &value) {
                (Some(TypeName::Named(n)), Term::Int(_)) if n == "i64" || n == "Nat" => (),
                (Some(TypeName::Named(n)), Term::Word(t, _))
                    if machine::unsigned(n).as_ref() == Some(t) =>
                {
                    ()
                }
                (Some(TypeName::Named(n)), Term::Bool(_)) if n == "bool" => (),
                _ => return Err(error(at, format!("invalid lemma argument {parameter}"))),
            }
            vars.insert((*parameter).into(), value);
        }
        for p in &f.parameters {
            if !vars.contains_key(p.name) {
                return Err(error(at, format!("missing lemma argument {}", p.name)));
            }
        }
        let mut scope = s.scope();
        for p in &f.parameters {
            if let (Some(TypeName::Applied { arguments, .. }), Term::Seq(xs)) =
                (&p.ty, &vars[p.name])
                && let [TypeName::Named(t)] = arguments.as_slice()
                && f.generics.contains(&t.as_str())
                && !scope.bind_element(t, &xs.element)
            {
                return Err(mismatch());
            }
        }
        scope.vars = vars;
        // Re-establish every type bound the standalone proof received.
        for (i, p) in f.parameters.iter().enumerate() {
            let bound = match &scope.vars[p.name] {
                Term::Int(x) if p.ty.as_ref().is_some_and(TypeName::is_nat) => V::from(0).le(x),
                Term::Int(x) => x.between(i64::MIN, i64::MAX),
                Term::Word(t, x) => machine::range(t, x),
                Term::Seq(xs) => {
                    let len = xs.len.between(0, i64::MAX);
                    match xs.element_range(&mut self.solver) {
                        Some(elements) => len.and(elements),
                        None => len,
                    }
                }
                Term::Bool(_) => continue,
                _ => return Err(error(at, "unsupported lemma argument")),
            };
            self.solver
                .require(&mut scope, Some(at), bound, "lemma input bound", i);
        }
        let caller = std::mem::replace(&mut self.owner, owner);
        let old = std::mem::take(&mut self.old);
        let implicit = self.implicit.take();
        let result = self.conditions(f, &mut scope, Some(at));
        self.owner = caller;
        self.old = old;
        self.implicit = implicit;
        result.map_err(|e| error(at, format!("applying {name}: {}", e.at(&module.source))))?;
        let mut requires = vec![];
        for g in &mut self.solver.conditions.goals[first..] {
            g.line = at.line;
            g.column = at.column;
            if g.kind == "requires" {
                requires.push(g.operation);
                g.kind = format!("requires #{} of {name}", requires.len());
            }
        }
        // No unrelated branch facts or assumed postconditions can discharge
        // the application. The original goal (including its binder) is fixed.
        let mut specialized = State::default();
        for (i, fact) in scope.facts.into_iter().enumerate().skip(s.facts.len()) {
            specialized.assume(fact, scope.origins.get(&i).copied());
        }
        specialized.vars = scope.vars;
        let conclusion = self
            .solver
            .prove(&specialized, clause.pos, "local proof", goal);
        self.solver.site(first, at, "apply");
        self.solver.lemmas.push(Use {
            name: name.into(),
            owner,
            definition: f.pos,
            call: at,
            arguments: specialized.vars,
            requires,
            conclusion,
        });
        Ok(conclusion)
    }
}
