use super::*;
use airr_proof_ir::ProofPath;
use indexmap::IndexMap;
use std::mem::{Discriminant, discriminant};
mod payload;
mod scopes;
mod search;

pub(super) enum Backend {
    Single(Goal),
    Steps(Refinement),
}

#[derive(Clone)]
enum Handle {
    Root(Term),
    Part(usize),
    Theorem(usize),
    Refl(usize),
    Goal(usize),
    Candidate {
        id: usize,
        goal: usize,
        reply: Reply,
    },
}

#[derive(Clone)]
enum Reply {
    Scalar(i64),
    Vector(Vec<i64>),
    Bytes(Vec<u8>),
    Matrix(Rc<airr_host_std::proof_search::ExactMatrix>),
    Expr(usize),
}

impl Handle {
    fn key(&self) -> (Discriminant<Self>, usize) {
        (
            discriminant(self),
            match self {
                Self::Root(t) => t.index(),
                Self::Candidate { id, .. } => *id,
                Self::Part(i) | Self::Theorem(i) | Self::Refl(i) | Self::Goal(i) => *i,
            },
        )
    }
}

struct Snapshot {
    cut: usize,
    closed: Option<Term>,
    state: Option<usize>,
}

pub(in crate::check::constants) struct Writable {
    pub(super) backend: Backend,
    pub(super) closed: Option<Term>,
    pub(super) options: airr_proof_ir::SearchOptions,
    pub(super) report: String,
    pub(super) search: Option<Box<airr_proof_ir::SearchReport>>,
    pub(super) tracing: bool,
    cache_siblings: bool,
    pub(super) solver_names: Vec<String>,
    arguments: Vec<Vec<ProofPath>>,
    lemmas: HashMap<String, HashMap<String, usize>>,
    instances: Vec<usize>,
    explicit: usize,
    next: usize,
    handles: IndexMap<usize, Handle>,
    indices: HashMap<(Discriminant<Handle>, usize), usize>,
    states: IndexMap<usize, Snapshot>,
    scopes: Vec<scopes::Scope>,
    tree: Option<search::Tree>,
}

fn indexed(ty: RecordType, slot: usize) -> Value {
    Value::Struct(ty, Values(vec![Value::Usize(slot)]))
}

fn slot(arg: &Value) -> Checked<usize> {
    if let Value::Struct(_, fields) = arg
        && let [Value::Usize(i)] = &fields.0[..]
    {
        return Ok(*i);
    }
    bail!("invalid proof handle")
}

impl Writable {
    pub(in super::super) fn reusable_search(&self) -> bool {
        self.cache_siblings && self.options.solvers.is_empty()
    }

    pub(in super::super) fn record_program_cache(&mut self, hit: bool) {
        self.search
            .get_or_insert_with(Default::default)
            .program_cache_hit = Some(hit);
        if self.tracing
            || self
                .options
                .config
                .iter()
                .any(|(key, value)| key == "timing" && *value == 1)
        {
            self.report.push_str(if hit {
                "  program_cache=hit\n"
            } else {
                "  program_cache=miss\n"
            });
        }
    }

    pub(super) fn new(backend: Backend) -> Self {
        Self {
            backend,
            closed: None,
            options: Default::default(),
            report: String::new(),
            search: None,
            tracing: false,
            cache_siblings: false,
            solver_names: Vec::new(),
            arguments: vec![],
            lemmas: HashMap::new(),
            instances: vec![],
            explicit: 0,
            next: 0,
            handles: IndexMap::new(),
            indices: HashMap::new(),
            states: IndexMap::new(),
            scopes: vec![],
            tree: None,
        }
    }

    /// Each actual is one resolved prefix term. Keep theorem arguments opaque
    /// until apply/close can infer their parameters from the current target.
    pub(super) fn arguments(&mut self, call: &ProofCall) -> Checked<Vec<Value>> {
        let mut terms = call.arguments.as_slice();
        let mut values = vec![];
        while !terms.is_empty() {
            let mut end = 0;
            let mut pending = 1;
            while pending > 0 {
                let part = terms.get(end).context("incomplete proof argument")?;
                pending = pending - 1 + part.arity;
                end += 1;
            }
            values.push(self.register(Handle::Theorem(self.arguments.len())));
            self.arguments.push(terms[..end].to_vec());
            terms = &terms[end..];
        }
        ensure!(
            values.len() == call.action.arity,
            "unexpected proof argument count"
        );
        self.explicit = self.arguments.len();
        if let airr_proof_ir::StepKind::Context {
            lemmas,
            instances,
            search,
            ..
        } = &call.kind
        {
            self.instances.clone_from(instances);
            if let Some(options) = search {
                self.options.clone_from(options);
                self.tracing = options.config.iter().any(|(k, v)| k == "trace" && *v == 1);
                self.cache_siblings = !options.config.iter().any(|(k, v)| k == "cache" && *v == 0);
            }
            for (owner, name, path) in lemmas {
                self.lemmas
                    .entry(owner.clone())
                    .or_default()
                    .insert(name.clone(), self.arguments.len());
                self.arguments.push(vec![ProofPath {
                    text: path.clone(),
                    token: call.action.token,
                    arity: 0,
                }]);
            }
        }
        Ok(values)
    }

    fn register(&mut self, item: Handle) -> Value {
        let ty = match item {
            Handle::Goal(_) => mvar(),
            Handle::Candidate { .. } => candidate(),
            _ => expr(),
        };
        let id = *self.indices.entry(item.key()).or_insert_with(|| {
            let id = self.next;
            self.next += 1;
            self.handles.insert(id, item);
            id
        });
        indexed(ty, id)
    }

    fn handle(&self, arg: &Value) -> Checked<Handle> {
        self.handles
            .get(&slot(arg)?)
            .cloned()
            .context("invalid or expired proof expression")
    }

    // Identity comparisons and hypothesis projections use ordinary field
    // instructions. They must reject stale handles just like method calls.
    pub(in crate::check::constants) fn validate_projection(
        &self,
        input: &Value,
        field: &Value,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let Value::Struct(ty, _) = input else {
            return Ok(());
        };
        if ty.0.module != MODULE {
            return Ok(());
        }
        let expression = match ty.0.name.as_str() {
            "Expr" => input,
            "Hypothesis" => field,
            _ => return Ok(()),
        };
        self.handle(expression)
            .map(|_| ())
            .map_err(|e| Diagnostic::new("ProofError", pos, e.to_string()))
    }

    pub(super) fn work(&self, op: ProofOp) -> usize {
        match (&self.backend, op) {
            (Backend::Single(g), ProofOp::FindLocal | ProofOp::Locals | ProofOp::Close) => {
                g.hypotheses().size_hint().0
            }
            (
                Backend::Steps(ctx),
                ProofOp::FindLocal
                | ProofOp::Locals
                | ProofOp::Close
                | ProofOp::Rewrite
                | ProofOp::SimpRule,
            ) => ctx.hypotheses().len(),
            (Backend::Steps(ctx), ProofOp::LocalDecls | ProofOp::LocalInstances) => {
                ctx.local_count()
            }
            (
                Backend::Steps(ctx),
                ProofOp::Goals
                | ProofOp::SameGoals
                | ProofOp::UnsolvedGoals
                | ProofOp::Done
                | ProofOp::GoalTarget
                | ProofOp::NewGoal
                | ProofOp::MkMVar
                | ProofOp::MkFreshExprMVar
                | ProofOp::CheckedAssign
                | ProofOp::Finish,
            ) => ctx.goals().size_hint().0,
            _ => 0,
        }
    }

    fn local(&mut self, (ty, term): (Handle, Handle)) -> Value {
        Value::Struct(
            hypothesis(),
            Values(vec![self.register(ty), self.register(term)]),
        )
    }

    fn snapshot(&mut self) -> Checked<usize> {
        let id = self.next;
        self.next += 1;
        let state = match &mut self.backend {
            Backend::Single(_) => None,
            Backend::Steps(ctx) => Some(ctx.save()?),
        };
        self.states.insert(
            id,
            Snapshot {
                cut: self.handles.len(),
                closed: self.closed.clone(),
                state,
            },
        );
        Ok(id)
    }

    fn restore(&mut self, id: usize) -> Checked<()> {
        let (index, _, state) = self
            .states
            .get_full(&id)
            .context("invalid or expired proof snapshot")?;
        if let (Backend::Steps(ctx), Some(saved)) = (&mut self.backend, state.state) {
            ctx.restore(saved)?;
        }
        self.closed = state.closed.clone();
        let cut = state.cut;
        self.states.truncate(index + 1);
        self.forget_handles(cut);
        Ok(())
    }

    fn forget_handles(&mut self, cut: usize) {
        // Keep pre-existing handles stable. Never recycle an AirR index,
        // even if the refiner reuses an underlying slot after rollback.
        while self.handles.len() > cut {
            let (_, handle) = self.handles.pop().unwrap();
            self.indices.remove(&handle.key());
        }
    }

    fn target(&self) -> Option<Handle> {
        match &self.backend {
            Backend::Single(goal) => self.closed.is_none().then(|| Handle::Root(goal.target())),
            Backend::Steps(ctx) => ctx.target().map(Handle::Part),
        }
    }

    fn main_goal(&self) -> Option<usize> {
        match &self.backend {
            Backend::Single(_) => self.closed.is_none().then_some(0),
            Backend::Steps(ctx) => ctx.goals().next(),
        }
    }

    fn numeral(&mut self, value: Handle) -> Checked<Option<i64>> {
        Ok(match (&mut self.backend, value) {
            (Backend::Single(g), Handle::Root(t)) => g.nat_value(&t)?,
            (Backend::Steps(ctx), Handle::Part(x)) => ctx.nat_value(x)?,
            (_, Handle::Theorem(i)) => match &self.arguments[i][..] {
                [n] if n.arity == 0 && n.text.bytes().all(|c| c.is_ascii_digit()) => {
                    n.text.parse().ok()
                }
                _ => None,
            },
            _ => None,
        })
    }

    fn hypotheses(&self) -> Vec<(Handle, Handle)> {
        match &self.backend {
            Backend::Single(g) => g
                .hypotheses()
                .map(|(ty, h)| (Handle::Root(ty), Handle::Root(h)))
                .collect(),
            Backend::Steps(ctx) => ctx
                .hypotheses()
                .iter()
                .map(|&(ty, h)| (Handle::Part(ty), Handle::Part(h)))
                .collect(),
        }
    }

    fn is_def_eq(&mut self, a: &Handle, b: &Handle) -> Checked<bool> {
        match (&mut self.backend, a, b) {
            (Backend::Single(g), Handle::Root(x), Handle::Root(y)) => g.is_def_eq(x, y),
            (Backend::Steps(ctx), Handle::Part(x), Handle::Part(y)) => ctx.is_def_eq(*x, *y),
            _ => Ok(a.key() == b.key()),
        }
    }

    // Two calls to the same rule have different source tokens. Compare the
    // resolved applications without elaborating (or assigning) their arguments.
    fn same_rule(&self, a: Handle, b: Handle) -> bool {
        match (a, b) {
            (Handle::Theorem(i), Handle::Theorem(j)) => {
                let (left, right) = (&self.arguments[i], &self.arguments[j]);
                left.len() == right.len()
                    && left
                        .iter()
                        .zip(right)
                        .all(|(p, q)| p.arity == q.arity && p.text == q.text)
            }
            (Handle::Theorem(i), Handle::Part(x)) | (Handle::Part(x), Handle::Theorem(i)) => {
                matches!((&self.backend, self.arguments[i].as_slice()),
                    (Backend::Steps(ctx), [p]) if i < self.explicit && p.arity == 0
                        && ctx.local_slot(&p.text) == Some(x))
            }
            (a, b) => a.key() == b.key(),
        }
    }

    fn close(&mut self, candidate: Handle, op: ProofOp) -> Checked<Result<(), String>> {
        match (&mut self.backend, candidate) {
            (Backend::Steps(ctx), Handle::Theorem(i)) if op == ProofOp::ApplyInferred => {
                ctx.apply_inferred(&self.arguments[i])
            }
            (Backend::Steps(ctx), Handle::Theorem(i)) => {
                ctx.apply(&self.arguments[i], op == ProofOp::Apply)
            }
            (Backend::Steps(ctx), Handle::Part(x)) if op == ProofOp::ApplyInferred => {
                ctx.apply_expr_inferred(x)
            }
            (Backend::Steps(ctx), Handle::Part(x)) => ctx.close_expr(x),
            (Backend::Steps(ctx), Handle::Refl(i)) => {
                let Some(Handle::Part(x)) = self.handles.get(&i) else {
                    bail!("invalid reflexivity argument")
                };
                ctx.close_refl(*x)
            }
            (Backend::Single(g), Handle::Root(x)) => {
                let Some((ty, _)) = g.hypotheses().find(|(_, term)| term.index() == x.index())
                else {
                    return Ok(Err("expected a local proof".into()));
                };
                if !g.is_def_eq(&g.target(), &ty)? {
                    return Ok(Err("local proof type mismatch".into()));
                }
                self.closed = Some(x);
                Ok(Ok(()))
            }
            (Backend::Single(g), Handle::Refl(i)) => {
                let Some(Handle::Root(x)) = self.handles.get(&i) else {
                    bail!("invalid reflexivity argument")
                };
                if let Some([a, b]) = g.equality_sides()
                    && g.is_def_eq(&a, x)?
                    && g.is_def_eq(&b, x)?
                    && let Some(proof) = g.mk_app("Eq::refl", x)?
                {
                    self.closed = Some(proof);
                    Ok(Ok(()))
                } else {
                    Ok(Err("Eq::refl does not match the goal".into()))
                }
            }
            _ => Ok(Err("expected a proof term".into())),
        }
    }

    // Keep by-block arguments deferred for apply. The expression API needs
    // their actual terms, resolved against this invocation's telescope.
    fn resolve(&mut self, arg: &Value) -> Checked<Result<usize, String>> {
        let handle = self.handle(arg)?;
        let Backend::Steps(ctx) = &mut self.backend else {
            return Ok(Err("expression construction requires a proof step".into()));
        };
        match handle {
            Handle::Part(x) => Ok(Ok(x)),
            Handle::Refl(i) => {
                let Some(Handle::Part(x)) = self.handles.get(&i) else {
                    bail!("invalid reflexivity argument")
                };
                ctx.mk_refl_expr(*x)
            }
            Handle::Theorem(i) => ctx.resolve_expr(&self.arguments[i], i >= self.explicit),
            _ => Ok(Err("expected a resolved proof expression".into())),
        }
    }

    fn arithmetic_rules(
        &mut self,
        values: &Values,
    ) -> Checked<Result<(&mut Refinement, Vec<&str>), String>> {
        let mut rules = Vec::with_capacity(values.0.len());
        for value in &values.0 {
            let Handle::Theorem(i) = self.handle(value)? else {
                return Ok(Err("expected a named lemma".into()));
            };
            let [p] = &self.arguments[i][..] else {
                return Ok(Err("expected an unapplied lemma".into()));
            };
            rules.push(p.text.as_str());
        }
        let Backend::Steps(ctx) = &mut self.backend else {
            return Ok(Err("arithmetic requires a proof step".into()));
        };
        Ok(Ok((ctx, rules)))
    }

    fn expression(
        &mut self,
        op: ProofOp,
        out: &Ty,
        args: &[&Value],
    ) -> Checked<Result<Value, String>> {
        use ProofOp::*;
        let mut terms = [0; 2];
        for (term, arg) in terms.iter_mut().zip(args) {
            *term = match self.resolve(arg)? {
                Ok(x) => x,
                Err(why) => return Ok(Err(why)),
            };
        }
        let Backend::Steps(ctx) = &mut self.backend else {
            return Ok(Err("expression construction requires a proof step".into()));
        };
        let [x, y] = terms;
        let result = match op {
            DefEq => return Ok(Ok(Value::Bool(ctx.is_def_eq(x, y)?))),
            DefEqReadonly => return Ok(Ok(Value::Bool(ctx.is_def_eq_readonly(x, y)?))),
            SameTerm => return Ok(Ok(Value::Bool(ctx.same_term(x, y)?))),
            CanUnify => return Ok(Ok(Value::Bool(ctx.can_unify(x, y)?))),
            AsApp => {
                let Ty::Struct(pair) = out else {
                    bail!("expected an application pair")
                };
                return Ok(ctx
                    .as_app(x)?
                    .map(|(f, arg)| {
                        Value::Struct(
                            pair.clone(),
                            Values(vec![
                                self.register(Handle::Part(f)),
                                self.register(Handle::Part(arg)),
                            ]),
                        )
                    })
                    .ok_or_else(|| "expected an application".into()));
            }
            ConstName => {
                return Ok(ctx
                    .const_name(x)?
                    .map(|s| Value::String(s.into()))
                    .ok_or_else(|| "expected a constant".into()));
            }
            InferType => ctx.infer_type(x)?,
            MkApp => ctx.mk_app(x, y)?,
            ForallDomain | ExistsDomain => ctx.binder_domain(x, op == ExistsDomain)?,
            InstantiateForall | InstantiateExists => {
                ctx.instantiate_binder(x, y, op == InstantiateExists)?
            }
            MkForall | MkLambda => ctx.abstract_local(x, y, op == MkLambda)?,
            InstantiateMVars => Ok(ctx.instantiate_mvars(x)?),
            _ => unreachable!(),
        };
        Ok(result.map(|id| self.register(Handle::Part(id))))
    }

    // Ordinary tactic failures become Err. Invalid handles, kernel errors and
    // exhausted budgets bypass AirR recovery and abort the entire invocation.
    pub(super) fn run(
        &mut self,
        op: ProofOp,
        out: &Ty,
        args: &[&Value],
        budget: &Budget,
        pos: Position,
    ) -> Checked<Result<Value, String>> {
        use ProofOp::*;
        if let Some(reason) = self.tree.as_ref().and_then(|s| s.exhausted)
            && !matches!(
                op,
                CallbackResult
                    | EndScope
                    | Focus
                    | FocusAndDone
                    | IntrosAndDone
                    | SearchTree
                    | TrySolvers
                    | AllGoals
                    | OrElse
                    | LiftMetaTactic
                    | WithoutModifyingState
            )
        {
            return Ok(Err(reason.into()));
        }
        let charge_bytes = |n| {
            budget
                .charge(n, pos)
                .map_err(|e| anyhow::Error::msg(e.message))
        };
        for arg in args {
            if let Value::Struct(s, _) = arg
                && matches!(s.0.name.as_str(), "Expr" | "MVarId")
            {
                self.handle(arg)?;
            }
        }
        if let Backend::Steps(ctx) = &mut self.backend {
            match op {
                Target | MainGoal => ctx.prune_solved_goals(false),
                UnsolvedGoals | Done => ctx.prune_solved_goals(true),
                _ => (),
            }
        }
        let target = self.target();
        Ok(match op {
            CandidateValue
            | CandidateValues
            | CandidateBytes
            | CandidateEntry
            | CandidateExpr
            | CandidateScaledValues => {
                let Some(Handle::Candidate { goal, reply, .. }) = self.handles.get(&slot(args[0])?)
                else {
                    bail!("invalid or expired proof candidate")
                };
                ensure!(
                    Some(*goal) == self.main_goal(),
                    "proof candidate belongs to a different goal"
                );
                match (op, reply) {
                    (CandidateValue, Reply::Scalar(code)) => Ok(Value::I64(*code)),
                    (CandidateExpr, Reply::Expr(id)) => Ok(self.register(Handle::Part(*id))),
                    (CandidateValues, Reply::Vector(values)) => Ok(Value::Vector(
                        Element::I64,
                        Values(values.iter().copied().map(Value::I64).collect()),
                    )),
                    (CandidateBytes, Reply::Bytes(data)) => {
                        charge_bytes(data.len())?;
                        Ok(Value::Vector(
                            Element::U8,
                            Values(data.iter().copied().map(Value::U8).collect()),
                        ))
                    }
                    (CandidateEntry | CandidateScaledValues, Reply::Matrix(matrix)) => {
                        payload::project(matrix, op, args, out, budget, pos)?
                    }
                    _ => Err("proof candidate has a different response type".into()),
                }
            }
            HasWorker => {
                let Value::String(name) = args[1] else {
                    bail!("expected a proof worker name")
                };
                Ok(Value::Bool(budget.search.has_worker(name)?))
            }
            Fail | FailWithWorker => {
                let Value::String(message) = args[1] else {
                    bail!("invalid failure message")
                };
                Err(message.to_string())
            }
            SearchTree => Ok(Value::Bool(self.begin_search(args)?)),
            RulePenalties => Ok(Value::Vector(
                Element::I64,
                Values(
                    self.options
                        .penalties
                        .iter()
                        .copied()
                        .map(Value::I64)
                        .collect(),
                ),
            )),
            SearchOption => {
                let [_, Value::String(key), default] = args else {
                    bail!("invalid search option")
                };
                Ok(
                    match self.options.config.iter().find(|(k, _)| k == key.as_str()) {
                        None => (*default).clone(),
                        Some((_, n)) if matches!(default, Value::Bool(_)) => Value::Bool(*n != 0),
                        Some((_, n)) => Value::I64(*n),
                    },
                )
            }
            IndexRules | SearchNode | ResumeNode | NextRule => {
                self.frontier_operation(op, args, out)?
            }
            Focus
            | TrySolvers
            | FocusAndDone
            | IntrosAndDone
            | AllGoals
            | OrElse
            | LiftMetaTactic
            | WithoutModifyingState => Ok(Value::Bool(self.begin_scope(op)?)),
            CallbackResult => Ok(Value::Bool(self.accept_callback(args[1])?)),
            EndScope => self.end_scope()?.map(|()| Value::Null),
            NewGoal | MkMVar | MkFreshExprMVar | CheckedAssign | Finish => {
                self.meta_operation(op, args)?
            }
            Save => Ok(indexed(saved(), self.snapshot()?)),
            Restore | SameGoals => {
                let id = slot(args[1])?;
                ensure!(
                    self.scopes.last().is_none_or(|s| id > s.mark),
                    "proof snapshot outside its scope"
                );
                if op == Restore {
                    self.restore(id)?;
                    Ok(Value::Null)
                } else {
                    let state = self
                        .states
                        .get(&id)
                        .context("invalid or expired proof snapshot")?;
                    let saved = state.state.context("missing proof step")?;
                    let Backend::Steps(ctx) = &mut self.backend else {
                        bail!("missing proof step")
                    };
                    Ok(Value::Bool(ctx.same_goals(saved)?))
                }
            }
            Done if target.is_some() => Err("unsolved proof goal".into()),
            Done => Ok(Value::Null),
            Goals | UnsolvedGoals => {
                let ids = match &self.backend {
                    Backend::Single(_) => target.map(|_| 0).into_iter().collect::<Vec<_>>(),
                    Backend::Steps(ctx) => ctx.goals().collect(),
                };
                let values = ids
                    .into_iter()
                    .map(|id| self.register(Handle::Goal(id)))
                    .collect();
                Ok(Value::Vector(Element::Struct(mvar()), Values(values)))
            }
            _ if target.is_none() => Err("no remaining proof goal".into()),
            MainGoal => {
                let id = self.main_goal().context("missing main goal")?;
                Ok(self.register(Handle::Goal(id)))
            }
            Offload => {
                let (Value::String(name), Value::I64(input), Value::String(device)) =
                    (args[1], args[2], args[3])
                else {
                    bail!("invalid search request")
                };
                let goal = self.main_goal().context("missing main goal")?;
                let code = budget.search.request(name, device, *input)?;
                // Requests are synchronous. Each reply gets a fresh handle
                // even for identical integers. Restore cuts it with the branch.
                match code {
                    None => Err(format!("no proof worker bound for {}", name.as_str())),
                    Some(code) => Ok(self.register(Handle::Candidate {
                        id: self.next,
                        goal,
                        reply: Reply::Scalar(code),
                    })),
                }
            }
            OffloadVector => {
                let (Value::String(name), Value::Vector(Element::I64, values)) = (args[1], args[2])
                else {
                    bail!("invalid vector search request")
                };
                // Check the v1 frame bound before copying a tactic-owned vector.
                if values.0.len() > 256 {
                    return Ok(Err("proof search accepts at most 256 integers".into()));
                }
                let goal = self.main_goal().context("missing main goal")?;
                let input = values
                    .0
                    .iter()
                    .map(|value| match value {
                        Value::I64(n) => Ok(*n),
                        _ => bail!("expected an integer vector"),
                    })
                    .collect::<Checked<Vec<_>>>()?;
                let reply = budget.search.request_vector(name, &input)?;
                Ok(self.register(Handle::Candidate {
                    id: self.next,
                    goal,
                    reply: Reply::Vector(reply),
                }))
            }
            OffloadBytes | OffloadMatrix | OffloadSparse | OffloadExpr => {
                self.exchange(op, args, budget, pos)?
            }
            NatValue => self
                .numeral(self.handle(args[1])?)?
                .map(Value::I64)
                .ok_or_else(|| "expected a natural literal fitting i64".into()),
            Witness => {
                let Backend::Steps(ctx) = &mut self.backend else {
                    return Ok(Err("expected an existential proof step".into()));
                };
                match args[1] {
                    Value::I64(n) if *n < 0 => Err("expected a nonnegative witness".into()),
                    Value::I64(n) => ctx.witness(*n as u64)?.map(|_| Value::Null),
                    Value::Nat(n) => {
                        charge_bytes(n.len())?;
                        ctx.witness_nat_literal(n)?.map(|_| Value::Null)
                    }
                    _ => bail!("invalid natural witness"),
                }
            }
            Target => Ok(self.register(target.unwrap())),
            Lemma | MkConst => {
                let (Value::String(owner), Value::String(name)) = (args[1], args[2]) else {
                    bail!("expected a lemma name")
                };
                let Some(&id) = self
                    .lemmas
                    .get(owner.as_str())
                    .and_then(|m| m.get(name.as_str()))
                else {
                    return Ok(Err(
                        "declare a literal ctx.lemma or ctx.mk_const in the tactic body".into(),
                    ));
                };
                if op == MkConst {
                    let mut types = vec![];
                    if let Some(Value::Vector(_, values)) = args.get(3) {
                        for value in &values.0 {
                            let ty = match self.resolve(value)? {
                                Ok(ty) => ty,
                                Err(reason) => return Ok(Err(reason)),
                            };
                            types.push(ty);
                        }
                    }
                    let Backend::Steps(ctx) = &mut self.backend else {
                        bail!("missing proof step for constant")
                    };
                    ctx.mk_const(&self.arguments[id][0].text, &types)?
                        .map(|x| self.register(Handle::Part(x)))
                } else {
                    Ok(self.register(Handle::Theorem(id)))
                }
            }
            NatLinearRows => {
                let Backend::Steps(ctx) = &mut self.backend else {
                    return Ok(Err("arithmetic requires a proof step".into()));
                };
                ctx.nat_linear_rows()?.map(|rows| {
                    Value::Vector(
                        Element::I64,
                        Values(rows.into_iter().map(Value::I64).collect()),
                    )
                })
            }
            IntegerElimination
            | NatPolynomialElimination
            | NormalizeNat
            | NatCombination
            | NatScaledCombination
            | NatLpCombination
            | NatSos => {
                let Value::Vector(_, values) = args[1] else {
                    bail!("expected a list of rules")
                };
                let (ctx, rules) = match self.arithmetic_rules(values)? {
                    Ok(pair) => pair,
                    Err(why) => return Ok(Err(why)),
                };
                if op == IntegerElimination {
                    ctx.integer_elimination(&rules)?.map(|()| Value::Null)
                } else if op == NatPolynomialElimination {
                    ctx.nat_polynomial_elimination(&rules)?
                        .map(|()| Value::Null)
                } else if matches!(op, NatLpCombination | NatSos) {
                    let Value::String(name) = args[2] else {
                        bail!("expected a proof worker name")
                    };
                    let search = |rows: &[i64]| budget.search.request_vector(name, rows);
                    if op == NatSos {
                        ctx.nat_sos(&rules, search)?.map(|()| Value::Null)
                    } else {
                        let rows = match ctx.nat_linear_rows()? {
                            Ok(rows) => rows,
                            Err(e) => return Ok(Err(e)),
                        };
                        ctx.nat_scaled_combination(&rules, &search(&rows)?)?
                            .map(|()| Value::Null)
                    }
                } else if matches!(op, NatCombination | NatScaledCombination) {
                    let Value::Vector(_, weights) = args[2] else {
                        bail!("expected a list of weights")
                    };
                    let weights = weights
                        .0
                        .iter()
                        .map(|value| match value {
                            Value::I64(n) => Ok(*n),
                            _ => bail!("expected natural number weights"),
                        })
                        .collect::<Checked<Vec<_>>>()?;
                    if op == NatScaledCombination {
                        ctx.nat_scaled_combination(&rules, &weights)?
                    } else {
                        ctx.nat_combination(&rules, &weights)?
                    }
                    .map(|()| Value::Null)
                } else {
                    ctx.normalize_nat(&rules)?.map(|()| Value::Null)
                }
            }
            GoalTarget => {
                let Handle::Goal(id) = self.handle(args[1])? else {
                    bail!("invalid goal handle")
                };
                let ty = match &self.backend {
                    Backend::Single(_) => target,
                    Backend::Steps(ctx) => ctx.goal_target(id).map(Handle::Part),
                };
                ty.map(|t| self.register(t))
                    .ok_or_else(|| "proof goal already solved".into())
            }
            LocalDecls | LocalInstances => {
                let Backend::Steps(ctx) = &mut self.backend else {
                    return Ok(Err("local declarations require a proof step".into()));
                };
                let entries = if op == LocalInstances {
                    ctx.local_decls_at(&self.instances)?
                } else {
                    ctx.local_decls()?
                };
                let values = entries
                    .into_iter()
                    .map(|(ty, term)| self.local((Handle::Part(ty), Handle::Part(term))))
                    .collect();
                Ok(Value::Vector(Element::Struct(hypothesis()), Values(values)))
            }
            Locals => {
                let values = self
                    .hypotheses()
                    .into_iter()
                    .map(|h| self.local(h))
                    .collect();
                Ok(Value::Vector(Element::Struct(hypothesis()), Values(values)))
            }
            FindLocal => {
                let ty = self.handle(args[1])?;
                let Ty::Enum(option) = out else {
                    bail!("expected an option")
                };
                let mut found = None;
                for hyp in self.hypotheses().into_iter().rev() {
                    if self.is_def_eq(&ty, &hyp.0)? {
                        found = Some(self.local(hyp));
                        break;
                    }
                }
                Ok(variant(
                    option,
                    if found.is_some() { "Some" } else { "None" },
                    found.into_iter().collect(),
                ))
            }
            AsEq => {
                let x = self.handle(args[0])?;
                let Ty::Struct(pair) = out else {
                    bail!("expected an equality pair")
                };
                let sides = match (&mut self.backend, x) {
                    (Backend::Single(g), Handle::Root(t)) if t.index() == g.target().index() => {
                        g.equality_sides().map(|p| p.map(Handle::Root))
                    }
                    (Backend::Steps(ctx), Handle::Part(t)) => {
                        ctx.sides(t)?.map(|p| p.map(Handle::Part))
                    }
                    _ => None,
                };
                if let Some(sides) = sides {
                    Ok(Value::Struct(
                        pair.clone(),
                        Values(sides.into_iter().map(|x| self.register(x)).collect()),
                    ))
                } else {
                    Err("expected an equality goal".into())
                }
            }
            DefEq | DefEqReadonly | CanUnify if matches!(self.backend, Backend::Single(_)) => Ok(
                Value::Bool(self.is_def_eq(&self.handle(args[1])?, &self.handle(args[2])?)?),
            ),
            MkNat => {
                let Backend::Steps(ctx) = &mut self.backend else {
                    return Ok(Err("natural construction requires a proof step".into()));
                };
                let result = match args[1] {
                    Value::I64(n) => ctx.mk_nat(*n)?,
                    Value::Nat(n) => {
                        charge_bytes(n.len())?;
                        Ok(ctx.mk_nat_literal(n)?)
                    }
                    _ => bail!("expected a natural literal"),
                };
                result.map(|x| self.register(Handle::Part(x)))
            }
            AsApp | ConstName | InferType | MkApp | ForallDomain | ExistsDomain
            | InstantiateForall | InstantiateExists | MkForall | MkLambda | InstantiateMVars
            | DefEq | DefEqReadonly | SameTerm | CanUnify => {
                self.expression(op, out, &args[1..])?
            }
            SameTarget => match (self.handle(args[1])?, &mut self.backend) {
                (Handle::Part(old), Backend::Steps(ctx)) => Ok(Value::Bool(ctx.same_target(old)?)),
                (Handle::Root(old), Backend::Single(g)) => {
                    Ok(Value::Bool(old.index() == g.target().index()))
                }
                _ => Err("expected a previous target".into()),
            },
            SameRule => Ok(Value::Bool(
                self.same_rule(self.handle(args[1])?, self.handle(args[2])?),
            )),
            HasMVars => match self.resolve(args[1])? {
                Ok(term) => {
                    let Backend::Steps(ctx) = &mut self.backend else {
                        bail!("missing proof step")
                    };
                    Ok(Value::Bool(ctx.has_mvars(term)?))
                }
                Err(reason) => Err(reason),
            },
            IsSimpRule => {
                let rule = self.handle(args[1])?;
                let Backend::Steps(ctx) = &mut self.backend else {
                    bail!("missing proof step")
                };
                Ok(Value::Bool(match rule {
                    Handle::Part(id) => ctx.is_equality_rule(Some(id), "")?,
                    Handle::Theorem(i) => {
                        let name = &self.arguments[i][0].text;
                        let local = (i < self.explicit).then(|| ctx.local_slot(name)).flatten();
                        ctx.is_equality_rule(local, name)?
                    }
                    _ => false,
                }))
            }
            Rewrite | SimpRule => match (self.handle(args[1])?, &mut self.backend) {
                (Handle::Theorem(i), Backend::Steps(ctx)) if op == SimpRule => {
                    if self.options.penalties.get(i) == Some(&-3) {
                        let head = ProofPath {
                            text: ".symm".into(),
                            arity: 1,
                            token: self.arguments[i][0].token,
                        };
                        let mut reversed = vec![head];
                        reversed.extend_from_slice(&self.arguments[i]);
                        ctx.simp_rule(&reversed)?.map(Value::Bool)
                    } else {
                        ctx.simp_rule(&self.arguments[i])?.map(Value::Bool)
                    }
                }
                (Handle::Part(h), Backend::Steps(ctx)) if op == SimpRule => {
                    ctx.simp_local(h)?.map(Value::Bool)
                }
                (Handle::Theorem(i), Backend::Steps(ctx)) => {
                    ctx.rewrite(&self.arguments[i])?.map(Value::Bool)
                }
                (Handle::Part(h), Backend::Steps(ctx)) => ctx.rewrite_local(h)?.map(Value::Bool),
                (_, Backend::Single(_)) => Err("rewriting requires a proof step".into()),
                _ => Err("expected an equality rule".into()),
            },
            Simplify => match &mut self.backend {
                Backend::Steps(ctx) => ctx.simplify()?.map(Value::Bool),
                // A standalone tactic returns a complete proof term. It
                // cannot leave a smaller goal for a following step.
                Backend::Single(g) => {
                    if let Some([a, b]) = g.equality_sides()
                        && g.is_def_eq(&a, &b)?
                        && let Some(proof) = g.mk_app("Eq::refl", &a)?
                    {
                        self.closed = Some(proof);
                        Ok(Value::Bool(true))
                    } else {
                        Ok(Value::Bool(false))
                    }
                }
            },
            Refl => match self.handle(args[1])? {
                Handle::Root(_) | Handle::Part(_) => {
                    Ok(self.register(Handle::Refl(slot(args[1])?)))
                }
                _ => Err("cannot infer Eq::refl argument".into()),
            },
            Close | Apply | ApplyInferred => {
                self.close(self.handle(args[1])?, op)?.map(|_| Value::Null)
            }
        })
    }
}
