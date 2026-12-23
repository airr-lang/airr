//! Read-only contract lemmas. A declaration has its own universal VC unit.
//! At a use site, prove the instantiated hypotheses first, then recheck the
//! original conclusion with just those hypotheses and the input bounds.
use super::*;
use crate::modules::{Item, Project};
use crate::parser::{Application, ContractSearch};
mod integer;
mod observation;

#[derive(serde::Serialize)]
pub(super) struct Use {
    name: String,
    pub(super) owner: usize,
    pub(super) definition: Position,
    call: Position,
    arguments: Env,
    requires: Vec<usize>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    premises: Vec<usize>,
    pub(super) conclusion: usize,
}

// Regenerated from the kernel check and the concrete impls, including on
// replay. The archive supplies proofs only for the remaining safety goals.
#[derive(serde::Serialize)]
pub(super) struct Theorem {
    name: String,
    root: String,
    owner: usize,
    definition: Position,
    call: Position,
    instances: Vec<(usize, usize)>,
    arguments: Env,
    premises: Vec<(usize, V)>,
    conclusion: V,
    #[serde(skip_serializing_if = "Option::is_none")]
    applied_goal: Option<V>,
}

pub(super) struct Pattern<'a> {
    owner: usize,
    definition: Position,
    names: Vec<&'a str>,
}

impl Pattern<'_> {
    // Validate explicit arguments even if another candidate would succeed
    // first. A typo in the rule list must not turn into a silent fallback.
    fn arguments<'a>(
        &self,
        f: &'a Function<'_>,
        application: &Application<'_>,
        allow_missing: bool,
    ) -> Result<Vec<&'a crate::parser::Parameter<'a>>, Diagnostic> {
        let at = application.pos;
        let mut supplied: HashSet<_> = self.names.iter().copied().collect();
        let mut parameters = Vec::new();
        for &(name, _) in &application.arguments {
            let Some(p) = f.parameters.iter().find(|p| p.name == name) else {
                return Err(error(at, format!("unknown lemma parameter {name}")));
            };
            if !supplied.insert(name) {
                return Err(error(
                    at,
                    format!("duplicate or inferred lemma argument {name}"),
                ));
            }
            parameters.push(p);
        }
        for p in &f.parameters {
            if !allow_missing && !supplied.contains(p.name) {
                return Err(error(at, format!("missing lemma argument {}", p.name)));
            }
        }
        Ok(parameters)
    }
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
        let Some(actual) = params.remove(n.as_str()) else {
            return Err(bad());
        };
        // The predicate checker unifies generic record arguments when
        // validating the statement. A use checks the lemma's own arguments
        // again, so a specialization cannot leak to a different element type.
        if actual != &p.ty {
            let (Some(a), Some(b)) = (actual, &p.ty) else {
                return Err(bad());
            };
            if !matches!(b, TypeName::Named(n) if pred.generics.contains(&n.as_str())) {
                let (a, b) = match (record::vector_item(a), record::vector_item(b)) {
                    (Some(x), Some(y)) => (x, y),
                    (None, None) => (a, b),
                    _ => return Err(bad()),
                };
                let decl = record::declaration(project, owner, a, f.pos)?;
                if decl.is_none() || decl != record::declaration(project, module, b, pred.pos)? {
                    return Err(bad());
                }
            }
        }
        names.push(n.as_str());
    }
    // Infer only the direct predicate arguments. Additional values must
    // be scalars. Each proposed value is checked as a named argument.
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

// Direct statements about structs and closed float propositions don't
// need a named predicate. Rule search and apply need an invertible pattern.
pub(super) fn check_declaration<'a>(
    project: &Project<'a>,
    owner: usize,
    f: &Function<'a>,
) -> Result<(), Diagnostic> {
    let has_record = predicate::signature(project, owner, f)?;
    if (has_record || f.contract.ensures[0].tactic.is_float()) && f.contract.search_rules.is_empty()
    {
        return prove(project, owner, f);
    }
    pattern(project, owner, f)?;
    prove(project, owner, f)
}

fn validate<'p, 'a>(
    project: &Project<'a>,
    owner: usize,
    f: &'p Function<'a>,
) -> Result<Pattern<'p>, Diagnostic> {
    predicate::signature(project, owner, f)?;
    let pat = pattern(project, owner, f)?;
    prove(project, owner, f)?;
    Ok(pat)
}

fn prove<'a>(project: &Project<'a>, owner: usize, f: &Function<'a>) -> Result<(), Diagnostic> {
    let key = (owner, f.pos);
    {
        let mut session = project.contracts.borrow_mut();
        if session.verified(owner, f).is_some() {
            return Ok(());
        }
        if session.checking.len() >= 32 || !session.checking.insert(key) {
            return Err(error(
                f.pos,
                "recursive lemma application or depth exceeded",
            ));
        }
    }
    let result = crate::with_stack(|| {
        let mut v = Verifier::new(project, owner);
        let mut state = predicate::parameters(&mut v, f)?;
        if let Some(exact) = &f.contract.exact {
            v.apply_exact(&mut state, f, exact)?;
        } else {
            v.conditions(f, &mut state, None)?;
            let post = &f.contract.ensures[0];
            let start = v.solver.mark();
            let origin = if post.tactic.is_float() {
                Origin::Goal(v.float_claim(&state, post)?.1)
            } else if let Some(apply) = &post.apply
                && let Some((path, name)) = apply.name.rsplit_once("::")
                && let Some(Item::Trait(id)) = project.resolve_item(owner, path, apply.pos, None)?
            {
                Origin::Goal(v.apply_observation(&mut state, f, post, apply, id, name)?)
            } else {
                let before = v.solver.predicates.len();
                let conclusion = v.law_clause(&mut state, post)?;
                v.open_contract_goal(&state, post, &conclusion)?;
                if let Some(apply) = &post.apply {
                    v.apply_lemma(&state, post, &conclusion, before, apply)?
                } else {
                    Origin::Goal(v.solver.prove(&state, post.pos, "ensures", &conclusion))
                }
            };
            if post.tactic == ContractTactic::Native {
                v.solver.native_steps.extend(start..v.solver.mark());
            }
            if let Origin::Goal(id) = origin {
                v.solver.lemma_goal = Some((owner, id));
            }
            v.solver.site(start, post.pos, "ensures");
        }
        v.solver.check(project, owner, f, None)?;
        project
            .contracts
            .borrow_mut()
            .record_body(owner, f, v.checked);
        Ok(())
    });
    project.contracts.borrow_mut().checking.remove(&key);
    result
}

fn accepts(ty: &Option<TypeName>, value: &Term) -> bool {
    let Some(TypeName::Named(n)) = ty else {
        return false;
    };
    match value {
        Term::Int(_) => n == "i64" || n == "Nat",
        Term::Word(t, _) => machine::unsigned(n).as_ref() == Some(t),
        Term::Bool(_) => n == "bool",
        _ => false,
    }
}

// The iterator is a mixed-radix counter. Its size depends only on the
// number of parameters and locals, never on their Cartesian product.
struct Candidate<'s, 'a> {
    application: &'s Application<'a>,
    predicate: (usize, Position),
    penalty: i64,
    choices: Vec<(&'s str, Vec<&'s str>)>,
}

impl Candidate<'_, '_> {
    fn variants(&self) -> usize {
        self.choices
            .iter()
            .fold(1usize, |n, (_, xs)| n.saturating_mul(xs.len()))
    }

    fn instantiate(&self, mut index: usize) -> Application<'_> {
        let pos = self.application.pos;
        let mut arguments = self.application.arguments.clone();
        arguments.extend(self.choices.iter().map(|(parameter, locals)| {
            let name = locals[index % locals.len()];
            index /= locals.len();
            (*parameter, vec![(Expr::Name(name.into()), pos)])
        }));
        Application {
            name: self.application.name.clone(),
            pos,
            arguments,
        }
    }
}

// A plan records choices only. Never transfer an SSA term, an assumption,
// or an operation id from the trial verifier into the caller.
struct Plan {
    candidate: usize,
    variant: usize,
    premises: std::collections::BTreeMap<usize, Plan>,
}

struct Search<'s, 'a> {
    candidates: &'s [Candidate<'s, 'a>],
    root: &'s State,
    owner: usize,
    old: &'s Env,
    implicit: &'s Option<String>,
    automatic: bool,
    remaining: usize,
    exhausted: bool,
    active: Vec<(usize, Vec<Term>)>,
    committing: bool,
}

impl Search<'_, '_> {
    fn select(
        &mut self,
        v: &Verifier<'_, '_>,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        before: usize,
    ) -> Result<Option<Plan>, Diagnostic> {
        let Some(target) = v.lemma_target(clause, before) else {
            return Ok(None);
        };
        if self.active.len() >= 12 {
            return Ok(None);
        }
        let candidates = self.candidates;
        for (i, c) in candidates.iter().enumerate() {
            if c.predicate != (target.owner, target.definition) {
                continue;
            }
            if self.active.iter().any(|(rule, _)| *rule == i) {
                // A shrinking prefix may use the same theorem again, but
                // never unfold the very same call or an already closed one.
                if self
                    .active
                    .iter()
                    .any(|(rule, args)| *rule == i && args == &target.arguments)
                {
                    continue;
                }
                let mut direct = v.solver.conditions.clone();
                let id = direct.goals.len();
                direct.push(
                    clause.pos.line,
                    clause.pos.column,
                    "requires",
                    &s.facts,
                    goal,
                );
                if direct.prove(id).and_then(|p| direct.verify(id, &p)).is_ok() {
                    continue;
                }
            }
            for variant in 0..c.variants() {
                if self.remaining == 0 {
                    self.exhausted = true;
                    return Ok(None);
                }
                self.remaining -= 1;
                let mut plan = Plan {
                    candidate: i,
                    variant,
                    premises: Default::default(),
                };
                // A guessed argument is always speculative, even on a safe rule.
                let committed = !self.automatic
                    && self.active.is_empty()
                    && c.penalty == 0
                    && c.choices.is_empty();
                let mut trial = Verifier::new(v.project, self.owner);
                trial.old.clone_from(self.old);
                trial.implicit.clone_from(self.implicit);
                trial.solver.conditions.clone_from(&v.solver.conditions);
                trial.solver.orders.clone_from(&v.solver.orders);
                trial.solver.views.clone_from(&v.solver.views);
                trial.equality_types.clone_from(&v.equality_types);
                trial.solver.predicates.push(target.clone());
                let first = trial.solver.mark();
                self.active.push((i, target.arguments.clone()));
                let last =
                    crate::with_stack(|| trial.execute_plan(s, clause, goal, 0, self, &mut plan));
                self.active.pop();
                let last = last?;
                let vc = trial
                    .solver
                    .conditions
                    .validated()
                    .map_err(|why| error(c.application.pos, why.to_string()))?;
                if committed
                    || (first..=last).all(|j| vc.prove(j).and_then(|p| vc.verify(j, &p)).is_ok())
                {
                    return Ok(Some(plan));
                }
            }
        }
        Ok(None)
    }
}

impl Verifier<'_, '_> {
    fn lemma_target(&self, clause: &Clause<'_>, before: usize) -> Option<&predicate::Use> {
        self.solver.predicates[before..].last().filter(|target| {
            clause.quantifier.is_none()
                && matches!(clause.goal.last(), Some((Expr::Call { dotted: false, .. }, pos)) if *pos == target.call)
        })
    }

    pub(super) fn search_lemmas(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        before: usize,
        search: &ContractSearch<'_>,
    ) -> Result<usize, Diagnostic> {
        let at = search.pos;
        if search.automatic && self.lemma_target(clause, before).is_none() {
            return Ok(self.solver.prove(s, clause.pos, "local proof", goal));
        }
        let registered =
            self.project
                .registered_rules(self.owner, at, None, &search.sets, |name| {
                    s.vars.contains_key(name)
                })?;
        let automatic: Vec<_> = registered
            .iter()
            .map(|&(name, penalty)| {
                (
                    Application {
                        name: name.into(),
                        pos: at,
                        arguments: vec![],
                    },
                    penalty,
                )
            })
            .collect();
        let mut candidates = Vec::new();
        let mut explicit = HashSet::new();
        for (rule, cost) in search
            .rules
            .iter()
            .map(|r| (r, None))
            .chain(automatic.iter().map(|(r, cost)| (r, Some(*cost))))
        {
            let Some(Item::Lemma(m, i)) = self
                .project
                .resolve_item(self.owner, &rule.name, at, None)?
            else {
                return Err(error(
                    at,
                    format!("expected a contract lemma, found {}", rule.name),
                ));
            };
            let f = &self.project.modules[m].file.lemmas[i];
            let pat = pattern(self.project, m, f)?;
            let mut choices = Vec::new();
            if cost.is_none() {
                pat.arguments(f, rule, true)?;
                explicit.insert((m, i));
            } else if explicit.contains(&(m, i)) {
                continue;
            }
            for p in f.parameters.iter().filter(|p| {
                !pat.names.contains(&p.name)
                    && !rule.arguments.iter().any(|(name, _)| *name == p.name)
            }) {
                let locals = s
                    .vars
                    .get_key_value(p.name)
                    .into_iter()
                    .chain(s.vars.iter().filter(|(n, _)| n.as_str() != p.name))
                    .filter(|(_, t)| accepts(&p.ty, t))
                    .map(|(n, _)| n.as_str())
                    .collect();
                choices.push((p.name, locals));
            }
            candidates.push(Candidate {
                application: rule,
                predicate: (pat.owner, pat.definition),
                penalty: cost.unwrap_or(10),
                choices,
            });
        }
        candidates.sort_by_key(|r| r.penalty);
        let old = self.old.clone();
        let implicit = self.implicit.clone();
        let mut tree = Search {
            candidates: &candidates,
            root: s,
            owner: self.owner,
            old: &old,
            implicit: &implicit,
            automatic: search.automatic,
            remaining: search.max_attempts,
            active: vec![],
            exhausted: false,
            committing: false,
        };
        if let Some(mut plan) = tree.select(self, s, clause, goal, before)? {
            tree.committing = true;
            return self.execute_plan(s, clause, goal, before, &mut tree, &mut plan);
        }
        let i = self.solver.prove(s, clause.pos, "local proof", goal);
        if tree.exhausted {
            let n = search.max_attempts;
            if search.automatic {
                self.solver.auto_limits.push((clause.pos, n));
            } else {
                let vc = &self.solver.conditions;
                return Err(
                    error(at, format!("contract search attempt limit reached ({n})"))
                        .with_proof_state(goals::state(vc, Some(&self.solver), &vc.goals[i])),
                );
            }
        }
        Ok(i)
    }

    fn execute_plan(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        before: usize,
        tree: &mut Search<'_, '_>,
        plan: &mut Plan,
    ) -> Result<usize, Diagnostic> {
        let c = &tree.candidates[plan.candidate];
        let guessed;
        let application = if c.choices.is_empty() {
            c.application
        } else {
            guessed = c.instantiate(plan.variant);
            &guessed
        };
        // Nested requirements are elaborated in the lemma's module. All
        // rule names and explicit argument expressions belong to the caller.
        let owner = std::mem::replace(&mut self.owner, tree.owner);
        let old = std::mem::replace(&mut self.old, tree.old.clone());
        let implicit = std::mem::replace(&mut self.implicit, tree.implicit.clone());
        let result = self.apply_selected(s, clause, goal, before, application, Some((tree, plan)));
        self.owner = owner;
        self.old = old;
        self.implicit = implicit;
        result
    }

    pub(super) fn apply_lemma(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        before: usize,
        application: &Application<'_>,
    ) -> Result<Origin, Diagnostic> {
        if let Some(Item::Proof(owner, index)) =
            self.project
                .resolve_item(self.owner, &application.name, application.pos, None)?
        {
            return self.apply_integer(s, clause, goal, application, owner, index);
        }
        self.apply_selected(s, clause, goal, before, application, None)
            .map(Origin::Goal)
    }

    fn apply_selected(
        &mut self,
        s: &State,
        clause: &Clause<'_>,
        goal: &V,
        before: usize,
        application: &Application<'_>,
        mut search: Option<(&mut Search<'_, '_>, &mut Plan)>,
    ) -> Result<usize, Diagnostic> {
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
        let parameters = pat.arguments(f, application, false)?;
        let mut vars: Env = pat
            .names
            .into_iter()
            .zip(&target.arguments)
            .map(|(n, t)| (n.into(), t.clone()))
            .collect();
        let first = self.solver.mark();
        for ((parameter, expression), p) in application.arguments.iter().zip(parameters) {
            let caller = search.as_ref().map_or(s, |(tree, _)| tree.root);
            let value = self.eval(caller, expression, true)?;
            if !accepts(&p.ty, &value) {
                return Err(error(at, format!("invalid lemma argument {parameter}")));
            }
            vars.insert((*parameter).into(), value);
        }
        let mut scope = s.scope();
        for p in &f.parameters {
            if let Some(TypeName::Named(t)) = &p.ty
                && f.generics.contains(&t.as_str())
                && let Term::Record(r) = &vars[p.name]
                && let Some(x) = r.element()
            {
                vars.insert(p.name.into(), x);
            }
            if let (Some(ty), Term::Record(r)) = (&p.ty, &vars[p.name])
                && (record::declaration(self.project, owner, ty, f.pos)? != Some(r.decl)
                    || !r.matches(self.project, owner, ty, f, &mut scope)?)
            {
                return Err(mismatch());
            }
            if let Term::Seq(xs) = &vars[p.name]
                && let Some(item) = p.ty.as_ref().and_then(record::vector_item)
                && !self.match_sequence_item(owner, f, &mut scope, item, &xs.element)?
            {
                return Err(mismatch());
            }
        }
        self.check_proof_bounds(&scope, owner, f, at)?;
        for p in &f.parameters {
            if let Some(TypeName::Named(n)) = &p.ty
                && f.generics.contains(&n.as_str())
                && !observations::matches_reader_type(&scope, p.ty.as_ref(), &vars[p.name])
            {
                return Err(mismatch());
            }
        }
        scope.vars = vars;
        // Re-establish every type bound the standalone proof received.
        for (i, p) in f.parameters.iter().enumerate() {
            let value = scope.get(p.name, at)?;
            let mut require = |field: &Term| -> Result<(), Diagnostic> {
                let bound = match field {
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
                    Term::Bool(_) | Term::Element(..) => return Ok(()),
                    _ => return Err(error(at, "unsupported lemma argument")),
                };
                self.solver
                    .require(&mut scope, Some(at), bound, "lemma input bound", i);
                Ok(())
            };
            if let Term::Record(r) = &value {
                for field in r.fields.values() {
                    require(field)?;
                }
                self.invariants(&mut scope, &value, Some(at))?;
            } else {
                require(&value)?;
            }
        }
        let caller = std::mem::replace(&mut self.owner, owner);
        let proof = self.proof.replace(f);
        let old = std::mem::take(&mut self.old);
        let implicit = self.implicit.take();
        let result = (|| {
            self.condition_inputs(f, &mut scope, Some(at))?;
            for (slot, premise) in f.contract.requires.iter().enumerate() {
                let before = self.solver.predicates.len();
                let need = self.law_clause(&mut scope, premise)?;
                if let Some((tree, plan)) = &mut search {
                    if !tree.committing
                        && self.lemma_target(premise, before).is_some()
                        && !scope.facts.contains(&need)
                        && let Some(child) = tree.select(self, &scope, premise, &need, before)?
                    {
                        plan.premises.insert(slot, child);
                    }
                    if let Some(child) = plan.premises.get_mut(&slot) {
                        let id = crate::with_stack(|| {
                            self.execute_plan(&scope, premise, &need, before, tree, child)
                        })?;
                        if let Some(trace) = &mut self.solver.trace {
                            trace.discharges.insert(id, slot);
                        }
                        self.solver.conditions.goals[id].kind = "requires".into();
                        scope.assume(need, Some(Origin::Goal(id)));
                        continue;
                    }
                }
                self.solver
                    .require(&mut scope, Some(at), need, "requires", slot);
            }
            Ok::<_, Diagnostic>(())
        })();
        self.owner = caller;
        self.proof = proof;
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
            premises: vec![],
            conclusion,
        });
        Ok(conclusion)
    }
}
