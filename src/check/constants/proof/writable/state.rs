use super::*;
use airr_proof_ir::ProofPath;
use indexmap::IndexMap;
use std::mem::{Discriminant, discriminant};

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
    Candidate { id: usize, goal: usize, code: i64 },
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
    search: Search,
    arguments: Vec<Vec<ProofPath>>,
    lemmas: HashMap<String, usize>,
    next: usize,
    handles: IndexMap<usize, Handle>,
    indices: HashMap<(Discriminant<Handle>, usize), usize>,
    states: IndexMap<usize, Snapshot>,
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
    pub(super) fn new(backend: Backend, project: &Project<'_>) -> Self {
        Self {
            backend,
            closed: None,
            search: Search::new(project),
            arguments: vec![],
            lemmas: HashMap::new(),
            next: 0,
            handles: IndexMap::new(),
            indices: HashMap::new(),
            states: IndexMap::new(),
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
        if let airr_proof_ir::StepKind::Context { lemmas, .. } = &call.kind {
            for (name, path) in lemmas {
                self.lemmas.insert(name.clone(), self.arguments.len());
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
                ProofOp::FindLocal | ProofOp::Locals | ProofOp::Close | ProofOp::Rewrite,
            ) => ctx.hypotheses().len(),
            (Backend::Steps(ctx), ProofOp::Goals | ProofOp::GoalTarget) => {
                ctx.goals().size_hint().0
            }
            _ => 0,
        }
    }

    fn local(&mut self, (ty, term): (Handle, Handle)) -> Value {
        Value::Struct(
            hypothesis(),
            Values(vec![self.register(ty), self.register(term)]),
        )
    }

    fn snapshot(&mut self) -> Checked<Value> {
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
        Ok(indexed(saved(), id))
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
        // Keep pre-existing handles stable. Never recycle an AirR index,
        // even if the refiner reuses an underlying slot after rollback.
        while self.handles.len() > state.cut {
            let (_, handle) = self.handles.pop().unwrap();
            self.indices.remove(&handle.key());
        }
        self.states.truncate(index + 1);
        Ok(())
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

    fn close(&mut self, candidate: Handle, apply: bool) -> Checked<Result<(), String>> {
        match (&mut self.backend, candidate) {
            (Backend::Steps(ctx), Handle::Theorem(i)) => ctx.apply(&self.arguments[i], apply),
            (Backend::Steps(ctx), Handle::Part(x)) => ctx.close_local(x),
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

    // Ordinary tactic failures become Err. Invalid handles, kernel errors and
    // exhausted budgets bypass AirR recovery and abort the entire invocation.
    pub(super) fn run(
        &mut self,
        op: ProofOp,
        out: &Ty,
        args: &[&Value],
    ) -> Checked<Result<Value, String>> {
        use ProofOp::*;
        for arg in args {
            if let Value::Struct(s, _) = arg
                && matches!(s.0.name.as_str(), "Expr" | "MVarId")
            {
                self.handle(arg)?;
            }
        }
        let target = self.target();
        Ok(match op {
            CandidateValue => {
                let Some(Handle::Candidate { goal, code, .. }) = self.handles.get(&slot(args[0])?)
                else {
                    bail!("invalid or expired proof candidate")
                };
                ensure!(
                    Some(*goal) == self.main_goal(),
                    "proof candidate belongs to a different goal"
                );
                Ok(Value::I64(*code))
            }
            Fail => {
                let Value::String(message) = args[1] else {
                    bail!("invalid failure message")
                };
                Err(message.to_string())
            }
            Save => Ok(self.snapshot()?),
            Restore => {
                self.restore(slot(args[1])?)?;
                Ok(Value::Null)
            }
            Done if target.is_some() => Err("unsolved proof goal".into()),
            Done => Ok(Value::Null),
            Goals => {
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
                let code = self
                    .search
                    .request(name, device, *input)
                    .map_err(anyhow::Error::msg)?;
                // Requests are synchronous. Each reply gets a fresh handle
                // even for identical integers. Restore cuts it with the branch.
                match code {
                    None => Err(format!("no proof worker bound for {}", name.as_str())),
                    Some(code) => Ok(self.register(Handle::Candidate {
                        id: self.next,
                        goal,
                        code,
                    })),
                }
            }
            NatValue => self
                .numeral(self.handle(args[1])?)?
                .map(Value::I64)
                .ok_or_else(|| "expected a natural literal fitting i64".into()),
            Witness => {
                let Value::I64(n) = args[1] else {
                    bail!("invalid natural witness")
                };
                match (&mut self.backend, u64::try_from(*n)) {
                    (_, Err(_)) => Err("expected a nonnegative witness".into()),
                    (Backend::Steps(ctx), Ok(n)) => ctx.witness(n)?.map(|_| Value::Null),
                    _ => Err("expected an existential proof step".into()),
                }
            }
            Target => Ok(self.register(target.unwrap())),
            Lemma => {
                let Value::String(name) = args[1] else {
                    bail!("expected a lemma name")
                };
                let Some(&id) = self.lemmas.get(name.as_str()) else {
                    return Ok(Err("declare a literal ctx.lemma in the tactic body".into()));
                };
                Ok(self.register(Handle::Theorem(id)))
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
            NormalizeNat | NatCombination => {
                let Value::Vector(_, values) = args[1] else {
                    bail!("expected a list of rules")
                };
                let mut rules = vec![];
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
                if op == NatCombination {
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
                    ctx.nat_combination(&rules, &weights)?.map(|()| Value::Null)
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
            DefEq => Ok(Value::Bool(
                self.is_def_eq(&self.handle(args[1])?, &self.handle(args[2])?)?,
            )),
            SameTarget => match (self.handle(args[1])?, &mut self.backend) {
                (Handle::Part(old), Backend::Steps(ctx)) => Ok(Value::Bool(ctx.same_target(old)?)),
                (Handle::Root(old), Backend::Single(g)) => {
                    Ok(Value::Bool(old.index() == g.target().index()))
                }
                _ => Err("expected a previous target".into()),
            },
            Rewrite => match (self.handle(args[1])?, &mut self.backend) {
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
            Close | Apply => self
                .close(self.handle(args[1])?, op == Apply)?
                .map(|_| Value::Null),
        })
    }
}
