//! First-order refinement of applications in an existing telescope.
//! Metavariables live only in a single attempt. The emitted candidate
//! contains ordinary Proof IR nodes and still needs a full kernel check.
use super::*;
use anyhow::bail;
use state::Quantifier;
mod classical;
mod context;
pub use context::Refinement;
mod functions;
mod induction;
mod lean;
mod naturals;
mod polynomial;
pub use lean::{LeanAssist, LeanGoal};
mod products;
mod quantifiers;
mod reals;
mod rewrite;
mod subtypes;
mod suggest;

type Id = usize;
type Annotation<'a> = dyn Fn(&mut Builder, &[ProofPath], &IndexMap<String, usize>, &[(NameId, ExprId)]) -> Result<ExprId>
    + 'a;
type Observe<'a> = dyn FnMut(&str, StepEvent<'_>, &dyn Fn() -> ProofState) + 'a;
pub(super) struct Select<'a> {
    pub assist: Option<LeanAssist<'a>>,
    pub options: &'a ProofOptions,
    pub local: &'a mut dyn FnMut(&str, &ProofPath, Pending) -> Result<Option<usize>>,
    pub context:
        &'a mut dyn FnMut(&str, &ProofCall, Refinement) -> Result<(Refinement, Result<(), String>)>,
}

/// Observations are read-only. States are rendered only if a client wants
/// this particular event. Alternatives are numbered from one.
pub enum StepEvent<'a> {
    Begin(usize),
    /// Only requested by an explicit editor stop point.
    Target(Option<SearchGoal>),
    Before(&'a ProofPath),
    After(&'a ProofPath),
    /// The script ran out of steps with pending goals. This precedes
    /// Failed, and lets an editor distinguish a prefix from a rejected step.
    Unsolved(Option<usize>),
    Failed {
        token: Option<usize>,
        error: &'a anyhow::Error,
        retry: bool,
    },
}

#[derive(Debug)]
pub struct ProofStepLocation {
    pub declaration: String,
    pub token: usize,
    pub insertion: bool,
    pub state: Option<ProofState>,
}

impl std::fmt::Display for ProofStepLocation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} at token {}", self.declaration, self.token)
    }
}

#[derive(Clone, Copy)]
enum Part {
    Hole(Option<Id>),
    Local(usize),
    Bound(usize),
    Leaf(ExprId),
    App(Id, Id),
    Arrow(Id, Id),
    Quantified(Quantifier, NameId, Id, Id),
    Lambda(Id, Id),
    // A subgoal may be closed before its sibling introduces more lets.
    // Remember where its own local binders start in the original telescope.
    Intro {
        outer: usize,
        domain: Id,
        body: Id,
    },
    Let {
        name: NameId,
        domain: Id,
        value: Id,
        body: Id,
    },
}

// Only an ordinary mismatch may try the next alternative.
#[derive(Debug)]
struct Mismatch(String);
impl std::fmt::Display for Mismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Mismatch {}

struct Script<'a, 'b> {
    path: &'a str,
    // The conclusion and its telescope before any branch-local bindings.
    statement: (ExprId, usize),
    select: Select<'a>,
    remaining: Vec<lean::Open>,
    observe: &'a mut Observe<'b>,
}

struct Attempt<'a> {
    b: &'a mut Builder,
    annotation: Option<&'a Annotation<'a>>,
    locals: IndexMap<String, usize>,
    telescope: Vec<(NameId, ExprId)>,
    opening: Option<ExprId>,
    nat: ExprId,
    parts: Vec<Part>,
    goals: Vec<(Id, Id)>,
    active: Option<Id>,
    fuel: &'a mut usize,
    step: Option<usize>,
    insertion: Option<usize>,
}

impl Builder {
    pub(super) fn refine(
        &mut self,
        path: &str,
        claim: &Claim<'_>,
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        ty: ExprId,
        nat: ExprId,
        select: &mut Select<'_>,
        observe: &mut Observe<'_>,
        annotation: &Annotation<'_>,
    ) -> Result<ExprId> {
        let mut fuel = kernel::TERM_LIMIT;
        let checkpoint = self.exprs.len();
        let names = self.names.len();
        let mut run = |calls: &[ProofCall], alternative: usize, last: bool| {
            fuel = fuel
                .checked_sub(locals.len())
                .context("proof refinement work limit exceeded")?;
            let mut a = Attempt {
                b: self,
                annotation: Some(annotation),
                locals: locals.clone(),
                telescope: telescope.to_vec(),
                opening: None,
                nat,
                parts: Vec::new(),
                goals: Vec::new(),
                active: None,
                fuel: &mut fuel,
                step: None,
                insertion: None,
            };
            observe(path, StepEvent::Begin(alternative), &ProofState::default);
            let end = claim.script_ends.get(alternative - 1).copied();
            let result = a.run(path, ty, calls, end, last, select, observe);
            if let Err(error) = &result {
                let retry = !last && error.is::<Mismatch>();
                observe(
                    path,
                    StepEvent::Failed {
                        token: a.step,
                        error,
                        retry,
                    },
                    &|| a.state(),
                );
            }
            let state = result.as_ref().err().and_then(|e| {
                (last || !e.is::<Mismatch>()).then(|| {
                    e.downcast_ref::<ProofState>()
                        .cloned()
                        .unwrap_or_else(|| a.state())
                })
            });
            let insertion = a.insertion;
            let step = insertion.or(a.step);
            if result.is_err() {
                self.exprs.truncate(checkpoint);
                self.names.truncate(names);
            }
            match step {
                Some(token) => result.with_context(|| ProofStepLocation {
                    declaration: path.into(),
                    token,
                    insertion: insertion.is_some(),
                    state,
                }),
                None if calls.is_empty() => result.context(state.unwrap_or_default()),
                None => result,
            }
        };
        match &claim.evidence {
            ClaimEvidence::Term(body) => run(
                &[ProofCall {
                    action: ProofPath {
                        text: "exact".into(),
                        arity: 1,
                        token: body.first().context("missing proof")?.token,
                    },
                    arguments: body.clone(),
                    kind: StepKind::Call,
                }],
                1,
                true,
            ),
            ClaimEvidence::Steps(alternatives) => {
                let mut last = None;
                for (i, calls) in alternatives.iter().enumerate() {
                    match run(calls, i + 1, i + 1 == alternatives.len()) {
                        Err(e) if e.is::<Mismatch>() => last = Some(e),
                        outcome => return outcome,
                    }
                }
                Err(last.context("empty proof block")?)
            }
            _ => bail!("missing proof expression"),
        }
    }
}

impl Attempt<'_> {
    fn tick(&mut self) -> Result<()> {
        *self.fuel = self
            .fuel
            .checked_sub(1)
            .context("proof refinement work limit exceeded")?;
        Ok(())
    }
    fn push(&mut self, p: Part) -> Result<Id> {
        self.tick()?;
        let i = self.parts.len();
        self.parts.push(p);
        Ok(i)
    }
    // A domain in a telescope sees exactly the preceding slots. Reification
    // replaces its de Bruijn indices with the caller's variables or holes.
    fn read(&mut self, x: ExprId, slots: &[Id], depth: usize) -> Result<Id> {
        self.read_under(x, slots, depth, 0)
    }

    fn read_under(&mut self, x: ExprId, slots: &[Id], depth: usize, under: u64) -> Result<Id> {
        ensure!(depth < 64, "proof refinement depth limit exceeded");
        self.tick()?;
        match self.b.exprs[x.0] {
            Expr::BVar(i) if i < under => self.push(Part::Bound(i as usize)),
            Expr::BVar(i) => slots
                .iter()
                .rev()
                .nth(usize::try_from(i - under)?)
                .copied()
                .context("unbound proof variable"),
            Expr::App(f, y) => {
                if let Some(op) = self.scalar_operation(f, y) {
                    return self.leaf(Expr::Const(op, Box::new([])));
                }
                if let Some((inst, lhs)) = self.nat_gt(f) {
                    let lt =
                        self.leaf(Expr::Const(self.global("LT.lt")?, Box::new([LevelId(0)])))?;
                    let nat = self.push(Part::Leaf(self.nat))?;
                    let inst = self.push(Part::Leaf(inst))?;
                    let a = self.read_under(lhs, slots, depth + 1, under)?;
                    let b = self.read_under(y, slots, depth + 1, under)?;
                    return self.applications(lt, &[nat, inst, b, a]);
                }
                if let Some(id) = self.natural_notation(f, y)? {
                    return Ok(id);
                }
                if let Some(b) = state::existential(&self.b.names, &self.b.exprs, f, y) {
                    let (name, domain, body) = (b.name, b.domain, b.body);
                    let domain = self.read_under(domain, slots, depth + 1, under)?;
                    let body = self.read_under(body, slots, depth + 1, under + 1)?;
                    return self.push(Part::Quantified(Quantifier::Exists, name, domain, body));
                }
                let f = self.read_under(f, slots, depth + 1, under)?;
                let y = self.read_under(y, slots, depth + 1, under)?;
                self.data_app(f, y, depth)
            }
            Expr::Forall(ref binder) | Expr::Lam(ref binder) => {
                let (name, domain, body) = (binder.name, binder.domain, binder.body);
                let real_sequence = self.b.is_real(body) && self.same_leaf(domain, self.nat);
                let domain = self.read_under(domain, slots, depth + 1, under)?;
                let body = self.read_under(body, slots, depth + 1, under + 1)?;
                if matches!(self.b.exprs[x.0], Expr::Lam(_)) {
                    // A set expression can itself occur as a family member.
                    self.push(Part::Lambda(domain, body))
                } else if real_sequence {
                    let marker = self.b.name(NameId(0), ProofPath::FUNCTION);
                    self.push(Part::Quantified(Quantifier::Forall, marker, domain, body))
                } else if name == NameId(0) || !self.data_domain(domain)? {
                    self.push(Part::Arrow(domain, body))
                } else {
                    self.push(Part::Quantified(Quantifier::Forall, name, domain, body))
                }
            }
            Expr::Const(..) | Expr::Nat(_) | Expr::Sort(_) => self.push(Part::Leaf(x)),
            _ => bail!("expected a first-order domain in proof application"),
        }
    }
    // Imported arithmetic lemmas use the type class projection, while
    // source expressions use Nat.mul, Int.mul etc. Reduce only the standard
    // homogeneous instances. The kernel checks their definitional equality.
    fn scalar_operation(&self, f: ExprId, instance: ExprId) -> Option<NameId> {
        let Expr::App(inst, dictionary) = self.b.exprs[instance.0] else {
            return None;
        };
        let Expr::Const(dictionary, _) = self.b.exprs[dictionary.0] else {
            return None;
        };
        let Expr::App(inst, ty) = self.b.exprs[inst.0] else {
            return None;
        };
        let Expr::Const(inst, _) = self.b.exprs[inst.0] else {
            return None;
        };
        let mut op = f;
        for _ in 0..3 {
            let Expr::App(g, t) = self.b.exprs[op.0] else {
                return None;
            };
            if !self.same_leaf(t, ty) {
                return None;
            }
            op = g;
        }
        let Expr::Const(op, _) = self.b.exprs[op.0] else {
            return None;
        };
        let mul =
            self.global("HMul.hMul").ok() == Some(op) && self.global("instHMul").ok() == Some(inst);
        let (dict, name) = if self.same_leaf(ty, self.nat) {
            if mul {
                ("instMulNat", "Nat.mul")
            } else {
                ("instAddNat", "Nat.add")
            }
        } else if self.b.is_int(ty) {
            if mul {
                ("Int.instMul", "Int.mul")
            } else {
                ("Int.instAdd", "Int.add")
            }
        } else {
            return None;
        };
        if !mul && (self.global("HAdd.hAdd").ok()? != op || self.global("instHAdd").ok()? != inst) {
            return None;
        }
        (self.global(dict).ok()? == dictionary)
            .then(|| self.global(name).ok())
            .flatten()
    }

    fn root(&mut self, mut x: Id) -> Result<Id> {
        while let Part::Hole(Some(y)) = self.parts[x] {
            self.tick()?;
            x = y;
        }
        Ok(x)
    }
    fn assign(&mut self, hole: Id, value: Id) -> Result<()> {
        if !matches!(self.parts[hole], Part::Hole(None)) {
            return self.unify(hole, value);
        }
        let mut work = vec![value];
        while let Some(v) = work.pop() {
            self.tick()?;
            let v = self.root(v)?;
            if v == hole {
                bail!(Mismatch("cyclic proof assignment".into()))
            }
            match self.parts[v] {
                Part::App(f, x) => work.extend([f, x]),
                Part::Arrow(domain, body)
                | Part::Quantified(_, _, domain, body)
                | Part::Lambda(domain, body)
                | Part::Intro { domain, body, .. } => work.extend([domain, body]),
                Part::Let {
                    domain,
                    value,
                    body,
                    ..
                } => work.extend([domain, value, body]),
                _ => (),
            }
        }
        self.parts[hole] = Part::Hole(Some(value));
        Ok(())
    }
    fn same_leaf(&self, x: ExprId, y: ExprId) -> bool {
        // Two fragments can each contain a distinct index for succ(0).
        // Compare their nodes when matching e.g. Eq.{1} across fragments.
        let same_level = |(a, b): (&LevelId, &LevelId)| {
            a == b || self.b.levels[a.0] == self.b.levels[b.0]
        };
        match (&self.b.exprs[x.0], &self.b.exprs[y.0]) {
            (Expr::Const(a, u), Expr::Const(b, v)) => {
                a == b && u.len() == v.len() && u.iter().zip(v.iter()).all(same_level)
            }
            (Expr::Nat(a), Expr::Nat(b)) => a == b,
            (Expr::Sort(a), Expr::Sort(b)) => same_level((a, b)),
            _ => false,
        }
    }
    fn unify(&mut self, want: Id, actual: Id) -> Result<()> {
        let mut work = vec![(want, actual)];
        while let Some((x, y)) = work.pop() {
            self.tick()?;
            let (x, y) = (self.root(x)?, self.root(y)?);
            if x == y {
                continue;
            }
            match (self.parts[x], self.parts[y]) {
                (Part::Hole(None), _) => self.assign(x, y)?,
                (_, Part::Hole(None)) => self.assign(y, x)?,
                (Part::App(f, a), Part::App(g, b))
                | (Part::Arrow(f, a), Part::Arrow(g, b))
                | (Part::Lambda(f, a), Part::Lambda(g, b)) => work.extend([(a, b), (f, g)]),
                (Part::Leaf(a), Part::Leaf(b)) if self.same_leaf(a, b) => (),
                (Part::Bound(i), Part::Bound(j)) if i == j => (),
                (Part::Quantified(k, _, t, a), Part::Quantified(l, _, u, b)) if k == l => {
                    work.extend([(a, b), (t, u)])
                }
                (Part::Local(i), Part::Local(j)) if i == j => (),
                _ => bail!(Mismatch(format!(
                    "proof type mismatch, expected {}, got {}",
                    self.describe(want),
                    self.describe(actual)
                ))),
            }
        }
        Ok(())
    }
    fn describe(&self, x: Id) -> String {
        state::show(x, |id, _| self.view(id))
    }

    fn view(&self, mut id: Id) -> state::View<Id> {
        use state::View::*;
        for _ in 0..64 {
            match self.parts[id] {
                Part::Hole(Some(y)) => {
                    id = y;
                    continue;
                }
                Part::Hole(None) => return Atom(format!("?{id}")),
                Part::Local(i) => return Atom(self.locals.get_index(i).unwrap().0.to_string()),
                Part::Bound(i) => return Bound(i),
                Part::Quantified(kind, name, domain, body) => {
                    return Quantified(kind, state::label(&self.b.names, name), domain, body);
                }
                Part::App(f, x) => return App(f, x),
                Part::Arrow(domain, body) => return Implies(domain, body),
                Part::Lambda(domain, body) => return Lambda(domain, body),
                Part::Intro { .. } | Part::Let { .. } => return Unknown,
                Part::Leaf(e) => {
                    return match state::raw(&self.b.names, &self.b.levels, &self.b.exprs, e, |_| {
                        None
                    }) {
                        Atom(s) => Atom(s),
                        Const(s) => Const(s),
                        _ => Unknown,
                    };
                }
            }
        }
        Unknown
    }

    fn search_goal(&self) -> Option<SearchGoal> {
        use crate::search::Pattern;
        if self.locals.len() > 64 {
            return None;
        }
        let pattern = |ty, count: usize| {
            Pattern::read(ty, |id, under| {
                state::raw(&self.b.names, &self.b.levels, &self.b.exprs, id, |i| {
                    let i = usize::try_from(i).ok()?.checked_sub(under)?;
                    self.locals
                        .get_index(count.checked_sub(i + 1)?)
                        .map(|p| p.0.clone())
                })
            })
        };
        let target = if let Some(ty) = self.opening {
            pattern(ty, self.locals.len())?
        } else {
            Pattern::read(self.goals.last()?.1, |id, _| self.view(id))?
        };
        let locals = self
            .telescope
            .iter()
            .enumerate()
            .map(|(i, &(_, ty))| Some((self.locals.get_index(i)?.0.clone(), pattern(ty, i)?)))
            .collect::<Option<_>>()?;
        Some(SearchGoal { target, locals })
    }

    fn inspect(&self, path: &str, observe: &mut Observe<'_>) -> Result<()> {
        ensure!(
            self.opening.is_some() || !self.goals.is_empty(),
            "no remaining proof goal"
        );
        // Local evidence is useful even when the goal cannot be indexed.
        observe(path, StepEvent::Target(self.search_goal()), &|| {
            self.state()
        });
        // A stopped script cannot yield a proof term or trigger an alternative.
        bail!("proof search stopped at cursor")
    }

    fn implication(&self, ty: ExprId) -> String {
        state::show(ty, |e, under| {
            state::raw(&self.b.names, &self.b.levels, &self.b.exprs, e, |i| {
                let slot = (i as usize).checked_sub(under)?;
                self.locals.keys().rev().nth(slot).cloned()
            })
        })
    }

    fn state(&self) -> ProofState {
        if let Some(ty) = self.opening {
            return ProofState::statement(
                &self.b.names,
                &self.b.levels,
                &self.b.exprs,
                &self.telescope,
                std::iter::once(self.implication(ty)),
            );
        }
        let goals = self
            .active
            .into_iter()
            .chain(self.goals.iter().rev().map(|&(_, ty)| ty))
            .map(|ty| self.describe(ty));
        let mut state = ProofState::statement(
            &self.b.names,
            &self.b.levels,
            &self.b.exprs,
            &self.telescope,
            goals,
        );
        if !state.truncated
            && let Some(goal) = self.active.or_else(|| self.goals.last().map(|&(_, ty)| ty))
            && let Ok(Some(step)) = self.suggest(goal)
        {
            state.suggestions.push(step);
        }
        state
    }

    fn global(&self, text: &str) -> Result<NameId> {
        let mut id = NameId(0);
        for part in text.split('.') {
            id = NameId(
                self.b
                    .names
                    .get_index_of(&Name::Str(id, part.into()))
                    .with_context(|| format!("unknown proof declaration {text}"))?,
            );
        }
        Ok(id)
    }
    // A premise or the result of a projection may itself be universal.
    fn finish_application(
        &mut self,
        text: &str,
        mut result: Id,
        mut actual: Id,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        arity: usize,
        apply: bool,
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        let mut pending = vec![];
        let mut used = 0;
        loop {
            actual = self.root(actual)?;
            let (domain, body, universal) = match self.parts[actual] {
                Part::Arrow(domain, body) => (domain, body, false),
                Part::Quantified(Quantifier::Forall, _, domain, body) => (domain, body, true),
                _ => break,
            };
            // A partially applied premise is itself evidence of an implication.
            if used == arity && (!apply || self.identical(want, actual)?) {
                break;
            }
            let arg = self.push(Part::Hole(None))?;
            if used < arity {
                self.fill(arg, domain, terms, 0, false, depth + 1, locals)?;
                used += 1;
            } else {
                pending.push((arg, domain));
            }
            result = self.push(Part::App(result, arg))?;
            actual = if universal {
                self.instantiate(body, arg, 0, 0)?
            } else {
                body
            };
        }
        ensure!(used == arity, "cannot apply {text} to {arity} arguments");
        self.unify(want, actual)?;
        self.assign(slot, result)?;
        self.goals.extend(pending.into_iter().rev());
        Ok(())
    }

    // Elaborate one prefix term. Only the outer apply may leave premises
    // for later calls. The arguments of exact must be complete.
    fn fill(
        &mut self,
        slot: Id,
        want: Id,
        terms: &mut &[ProofPath],
        extra: usize,
        apply: bool,
        depth: usize,
        locals: &[Id],
    ) -> Result<()> {
        ensure!(depth < 32, "proof application depth limit exceeded");
        self.tick()?;
        let input = *terms;
        let (head, rest) = terms.split_first().context("missing proof argument")?;
        *terms = rest;
        let arity = head
            .arity
            .checked_add(extra)
            .context("proof arity overflow")?;
        let text = head.text.as_str();
        if let Some(name) = head.closure_parameter() {
            ensure!(arity == 1, "expected a closure body");
            return self.fill_closure(name, slot, want, terms, depth, locals);
        }
        if let Some(&i) = self.locals.get(text) {
            let actual = self.read(self.telescope[i].1, &locals[..i], 0)?;
            return self.finish_application(
                text, locals[i], actual, slot, want, terms, arity, apply, depth, locals,
            );
        }
        if matches!(text, ".val" | ".property" | "Subtype::mk" | "Subtype::ext") {
            return self.fill_subtype(text, slot, want, terms, arity, apply, depth, locals);
        }
        if head.is_pair_term()
            || head.is_set_operation()
                && arity > 0
                && !self
                    .global(text)
                    .is_ok_and(|id| self.b.declarations.contains_key(&id))
        {
            let (arg, rest) = input.split_at(ProofPath::term_len(input)?);
            *terms = rest;
            let (domain, value) = sets::data(self.b, arg, &self.locals, &self.telescope, self.nat)?;
            let ty = self.read(domain, locals, 0)?;
            self.unify(want, ty)?;
            let value = self.read(value, locals, 0)?;
            return self.assign(slot, value);
        }
        if text == "Set::empty" {
            ensure!(arity == 0, "Set::empty takes no arguments");
            return self.fill_empty(slot, want);
        }
        if head.uses_classical_library() {
            return self.fill_classical(text, slot, want, terms, arity, apply, depth, locals);
        }
        if matches!(text, "Exists::intro" | "Exists::elim") {
            return self.fill_exists(text, slot, want, terms, arity, apply, depth, locals);
        }
        if text == "numElts" {
            ensure!(arity == 0, "expected the counting predicate");
            let ty = self.root(want)?;
            let Part::Arrow(domain, range) = self.parts[ty] else {
                bail!("numElts expects a predicate type")
            };
            let nat = self.push(Part::Leaf(self.nat))?;
            let prop = self.leaf(Expr::Sort(LevelId(0)))?;
            let result = self.push(Part::Arrow(nat, prop))?;
            self.unify(range, result)?;
            let ty = self.emit(domain, 0)?;
            let value = sets::count_predicate(self.b, &self.locals, &self.telescope, self.nat, ty)?;
            let value = self.read(value, locals, 0)?;
            return self.assign(slot, value);
        }
        if text == "congrArg" {
            ensure!(arity == 2, "congrArg expects a function and an equality");
            return self.fill_congr_arg(slot, want, terms, depth, locals);
        }
        if text == "congrFun" {
            ensure!(arity == 2, "congrFun expects an equality and an input");
            return self.fill_congr_fun(slot, want, terms, depth, locals);
        }
        if matches!(text, "Eq::symm" | "Eq::trans") {
            let trans = text == "Eq::trans";
            ensure!(
                arity == if trans { 2 } else { 1 },
                "wrong argument count for {text}"
            );
            return self.fill_equality_rule(slot, want, trans, terms, depth, locals);
        }
        if text == "Eq::refl" {
            ensure!(arity == 1, "expected one argument to Eq::refl");
            return self.fill_refl(slot, want, terms, depth, locals);
        }
        let expected = self.root(want)?;
        let real = matches!(self.parts[expected], Part::Leaf(id) if self.b.is_real(id));
        let signed = matches!(self.parts[expected], Part::Leaf(id) if self.b.is_int(id));
        if text.as_bytes().first().is_some_and(u8::is_ascii_digit) {
            ensure!(arity == 0, "cannot apply a literal");
            if real || signed {
                let constructor = if real { "AirRReal.ofNat" } else { "Int.ofNat" };
                let of_nat = self.leaf(Expr::Const(self.global(constructor)?, Box::new([])))?;
                let n = self.b.nat_literal(text)?;
                let n = self.push(Part::Leaf(n))?;
                let value = self.push(Part::App(of_nat, n))?;
                return self.assign(slot, value);
            }
            let ty = self.push(Part::Leaf(self.nat))?;
            self.unify(want, ty)?;
            let literal = self.b.nat_literal(text)?;
            let x = self.push(Part::Leaf(literal))?;
            return self.assign(slot, x);
        }
        let operation = match text {
            // Explicit carrier arguments of generic lemmas.
            "Nat" | "Int" | "Real" => Some((text, 0)),
            "+" if real => Some(("AirRReal.add", 2)),
            "*" if real => Some(("AirRReal.mul", 2)),
            "-" if real => Some(("AirRReal.sub", 2)),
            "/" if real => Some(("AirRReal.div", 2)),
            "#neg" if real => Some(("AirRReal.neg", 1)),
            "#neg" if signed => {
                ensure!(
                    terms.first().is_some_and(|p| p
                        .text
                        .as_bytes()
                        .first()
                        .is_some_and(u8::is_ascii_digit)),
                    "expected an integer literal after '-'"
                );
                Some(("Int.negOfNat", 1))
            }
            "Int::ofNat" => Some(("Int.ofNat", 1)),
            "Int::pow" => Some(("Int.pow", 2)),
            "Int::negSucc" => Some(("Int.negSucc", 1)),
            "-" | "/" | "#neg" => bail!("expected a Real operand"),
            "+" if signed => Some(("Int.add", 2)),
            "*" if signed => Some(("Int.mul", 2)),
            "+" => Some(("Nat.add", 2)),
            "*" => Some(("Nat.mul", 2)),
            "Nat::succ" | "Nat::Succ" => Some(("Nat.succ", 1)),
            "Nat::pow" if arity == 1 => Some(("Nat.pow", 1)),
            "Nat::pow" => Some(("Nat.pow", 2)),
            "Nat::skipAt" => Some(("Nat.skipAt", 2)),
            "Nat::sum_from_zero" => Some(("Nat.sum_from_zero", 2)),
            "Nat::zero" | "Nat::Zero" => Some(("Nat.zero", 0)),
            _ => head.nat_fold().map(|name| (name, 1)),
        };
        let name = if let Some((op, expected)) = operation {
            ensure!(arity == expected, "expected {expected} operands for {text}");
            self.global(op)?
        } else if let Some(rule) = text.strip_prefix("Real::") {
            self.global(&format!("AirRReal.{rule}"))?
        } else {
            self.global(&text.replace("::", "."))?
        };
        let d = self
            .b
            .declarations
            .get(&name)
            .with_context(|| format!("unknown proof declaration {text}"))?;
        ensure!(
            operation.is_some()
                || head.is_logic_rule()
                || matches!(d.kind, Kind::Theorem { .. } | Kind::Axiom { .. }),
            "expected a theorem, got {text}"
        );
        // Eliminate False into a proof or into a value, e.g. a function
        // out of an empty subtype. Its expected result fixes the universe.
        let ex_falso = text == "False::elim";
        ensure!(
            d.level_params.len() == usize::from(ex_falso),
            "cannot infer universes for {text}"
        );
        let mut ty = d.ty;
        // A nested Exists::intro needs its predicate before checking the
        // witness. Propagate a known constructor target to its arguments.
        let constructor = head.is_logic_rule() && matches!(d.kind, Kind::Constructor { .. });
        let mut inferred = Vec::new();
        if constructor {
            let expected = self.root(want)?;
            if matches!(self.parts[expected], Part::App(..)) {
                let mut end = ty;
                while let Expr::Forall(ref binder) = self.b.exprs[end.0] {
                    end = binder.body;
                    inferred.push(self.push(Part::Hole(None))?);
                }
                let conclusion = self.read(end, &inferred, 0)?;
                self.unify(expected, conclusion)?;
            }
        }
        let mut result = if ex_falso {
            let id = if self.data_domain(want)? {
                self.b.exists_const("False.elim")?
            } else {
                self.b.node(Expr::Const(name, Box::new([LevelId(0)])))
            };
            self.push(Part::Leaf(id))?
        } else {
            // Reopening a closure reads its constants as leaves, including
            // the proofs carried by subtype constructors.
            self.leaf(Expr::Const(name, Box::new([])))?
        };
        let mut args = vec![];
        let mut used = 0;
        let mut pending = vec![];
        while let Expr::Forall(binder) = self.b.exprs[ty.0].clone() {
            // Init may give names to the remaining premises of a rule.
            // As for a local implication, apply keeps a partial application
            // only when it already proves the entire goal.
            if used == arity && binder.info == BinderInfo::Implicit && !apply {
                // An entire order law (e.g. le_trans) may be passed as a
                // universally quantified argument, including its indices.
                let expected = self.root(want)?;
                if matches!(self.parts[expected], Part::Quantified(Quantifier::Forall, ..)) {
                    let remaining = self.read(ty, &args, 0)?;
                    if self.identical(want, remaining)? {
                        break;
                    }
                }
            }
            if used == arity && binder.info == BinderInfo::Default {
                let expected = self.root(want)?;
                // A lemma such as Nat.mul_one can itself discharge a
                // universally quantified law, with no supplied operands.
                let partial = used > 0 || binder.name == NameId(0);
                let may_stop = match self.parts[expected] {
                    Part::Quantified(Quantifier::Forall, ..) => !apply || partial,
                    Part::Arrow(..) | Part::Hole(None) => partial,
                    _ => false,
                };
                if may_stop {
                    let remaining = self.read(ty, &args, 0)?;
                    if (!apply && (binder.name == NameId(0) || head.is_logic_rule()))
                        || self.identical(want, remaining)?
                    {
                        break;
                    }
                }
            }
            let arg = match inferred.get(args.len()) {
                Some(&arg) => arg,
                None => self.push(Part::Hole(None))?,
            };
            if binder.info == BinderInfo::Default {
                let domain = self.read(binder.domain, &args, 0)?;
                if used < arity {
                    self.fill(arg, domain, terms, 0, false, depth + 1, locals)?;
                    used += 1;
                } else if apply {
                    pending.push((arg, domain));
                } else {
                    bail!(Mismatch(format!("missing premise of {text}")));
                }
            } else {
                ensure!(
                    binder.info != BinderInfo::InstImplicit
                        && (self.same_leaf(binder.domain, self.nat)
                            || self.b.is_int(binder.domain)
                            || self.b.is_real(binder.domain)
                            || (head.is_logic_rule()
                                && matches!(self.b.exprs[binder.domain.0], Expr::Sort(_)))),
                    "unsupported implicit parameter of {text}"
                );
            }
            args.push(arg);
            result = self.push(Part::App(result, arg))?;
            ty = binder.body;
        }
        let conclusion = self.read(ty, &args, 0)?;
        if used < arity
            && pending.is_empty()
            && matches!(
                text,
                "And::left"
                    | "And::right"
                    | "Nat::succ_ne_zero"
                    | "Nat::not_lt_zero"
                    | "Nat::not_succ_le_zero"
            )
        {
            return self.finish_application(
                text,
                result,
                conclusion,
                slot,
                want,
                terms,
                arity - used,
                apply,
                depth,
                locals,
            );
        }
        ensure!(used == arity, "too many arguments to {text}");
        self.unify(want, conclusion)?;
        self.assign(slot, result)?;
        self.goals.extend(pending.into_iter().rev());
        Ok(())
    }
    fn emit(&mut self, x: Id, depth: usize) -> Result<ExprId> {
        self.emit_under(x, depth, 0, &mut vec![])
    }
    fn emit_under(
        &mut self,
        x: Id,
        depth: usize,
        under: usize,
        scopes: &mut Vec<(usize, usize)>,
    ) -> Result<ExprId> {
        ensure!(depth < 96, "proof term depth limit exceeded");
        self.tick()?;
        let x = self.root(x)?;
        ensure!(
            self.b.source_terms() < kernel::TERM_LIMIT,
            "proof term limit exceeded"
        );
        Ok(match self.parts[x] {
            Part::Hole(_) => bail!(Mismatch("unresolved implicit proof argument".into())),
            Part::Bound(i) => {
                ensure!(i < under, "out-of-scope quantified variable");
                self.b.node(Expr::BVar(i as u64))
            }
            Part::Quantified(kind, name, domain, body) => {
                let domain = self.emit_under(domain, depth + 1, under, scopes)?;
                let body = self.emit_under(body, depth + 1, under + 1, scopes)?;
                self.b.quantifier(kind, name, domain, body)?
            }
            Part::Local(i) => {
                let shift = scopes
                    .iter()
                    .rev()
                    .find(|(start, _)| *start <= i)
                    .map_or(0, |(_, shift)| *shift);
                let index = (self.locals.len() + under)
                    .checked_sub(i + shift + 1)
                    .context("out-of-scope proof variable")?;
                self.b.node(Expr::BVar(index as u64))
            }
            Part::Leaf(id) => id,
            Part::App(f, y) => {
                let f = self.emit_under(f, depth + 1, under, scopes)?;
                let y = self.emit_under(y, depth + 1, under, scopes)?;
                self.b.node(Expr::App(f, y))
            }
            Part::Let {
                name,
                domain,
                value,
                body,
            } => {
                let ty = self.emit_under(domain, depth + 1, under, scopes)?;
                let value = self.emit_under(value, depth + 1, under, scopes)?;
                let body = self.emit_under(body, depth + 1, under + 1, scopes)?;
                self.b.node(Expr::Let {
                    name,
                    ty,
                    value,
                    body,
                })
            }
            Part::Intro {
                outer,
                domain,
                body,
            } => {
                let ty = self.emit_under(domain, depth + 1, under, scopes)?;
                let shift = (self.locals.len() + under)
                    .checked_sub(outer)
                    .context("out-of-scope implication")?;
                scopes.push((outer, shift));
                let body = self.emit_under(body, depth + 1, under + 1, scopes)?;
                scopes.pop();
                self.b
                    .binder(NameId(0), ty, body, BinderInfo::Default, true)
            }
            Part::Arrow(domain, body) | Part::Lambda(domain, body) => {
                let lambda = matches!(self.parts[x], Part::Lambda(..));
                let domain = self.emit_under(domain, depth + 1, under, scopes)?;
                let body = self.emit_under(body, depth + 1, under + 1, scopes)?;
                self.b
                    .binder(NameId(0), domain, body, BinderInfo::Default, lambda)
            }
        })
    }
    fn formula(&mut self, tokens: &[ProofPath]) -> Result<ExprId> {
        for pair in tokens.windows(2) {
            if pair[0].is_quantifier() {
                let name = &pair[1].text;
                ensure!(
                    !self.locals.contains_key(name),
                    "duplicate quantifier binding {name}"
                );
            }
        }
        let translate = self.annotation.context("expected a source formula")?;
        translate(self.b, tokens, &self.locals, &self.telescope)
    }

    fn bind(&mut self, name: &str, ty: ExprId, slots: &mut Vec<Id>) -> Result<()> {
        ensure!(
            !self.locals.contains_key(name),
            "duplicate proof binding {name}"
        );
        let i = self.locals.len();
        self.locals.insert(name.into(), i);
        self.telescope.push((self.b.name(NameId(0), name), ty));
        slots.push(self.push(Part::Local(i))?);
        Ok(())
    }

    fn run(
        &mut self,
        path: &str,
        ty: ExprId,
        calls: &[ProofCall],
        end: Option<usize>,
        last: bool,
        select: &mut Select<'_>,
        observe: &mut Observe<'_>,
    ) -> Result<ExprId> {
        let assist = select.assist.filter(|a| last && a.declaration == path);
        let original = self.locals.len();
        let mut slots = (0..original)
            .map(|i| self.push(Part::Local(i)))
            .collect::<Result<Vec<_>>>()?;
        let mut calls = calls.iter();
        let mut ty = ty;
        while let Expr::Forall(binder) = self.b.exprs[ty.0].clone() {
            if assist.is_some() && calls.as_slice().is_empty() {
                break;
            }
            if calls.as_slice().first().is_some_and(|c| {
                matches!(c.action.text.as_str(), "exact" | "apply")
                    || matches!(c.kind, StepKind::Split(_))
            }) {
                break;
            }
            self.opening = Some(ty);
            let Some(call) = calls.next() else {
                self.insertion = end;
                observe(path, StepEvent::Unsolved(end.or(self.step)), &|| {
                    self.state()
                });
                bail!(Mismatch(format!(
                    "unsolved proof goal {}",
                    self.implication(ty)
                )));
            };
            self.step = Some(call.action.token);
            if matches!(call.kind, StepKind::Inspect) {
                self.inspect(path, observe)?;
            }
            observe(path, StepEvent::Before(&call.action), &|| self.state());
            let StepKind::Intro(name) = &call.kind else {
                bail!(Mismatch("expected intro for implication".into()));
            };
            self.bind(name, binder.domain, &mut slots)?;
            ty = binder.body;
            self.opening = Some(ty);
            observe(path, StepEvent::After(&call.action), &|| self.state());
        }
        self.opening = None;
        let target = self.read(ty, &slots, 0)?;
        let mut script = Script {
            path,
            statement: (ty, self.telescope.len()),
            remaining: vec![],
            select: Select {
                assist,
                local: select.local,
                context: select.context,
                options: select.options,
            },
            observe,
        };
        let root = self.block(target, calls.as_slice(), None, end, &mut slots, &mut script)?;
        if !script.remaining.is_empty() {
            self.complete_goals(&script)?;
        }
        let mut body = self.emit(root, 0)?;
        for &(name, domain) in self.telescope[original..].iter().rev() {
            body = self.b.binder(name, domain, body, BinderInfo::Default, true);
        }
        Ok(body)
    }

    fn truncate_scope(&mut self, len: usize, slots: &mut Vec<Id>) {
        self.locals.truncate(len);
        self.telescope.truncate(len);
        slots.truncate(len);
    }

    fn block(
        &mut self,
        target: Id,
        calls: &[ProofCall],
        label: Option<&ProofPath>,
        end: Option<usize>,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
    ) -> Result<Id> {
        let outer = self.locals.len();
        let pending = std::mem::take(&mut self.goals);
        self.active = None;
        // A tactic inside an implication sees only its own subgoals.
        // Restore siblings and their telescope when this branch is complete.
        struct Scope {
            outer: usize,
            slot: Id,
            domain: Id,
            body: Id,
            goals: Vec<(Id, Id)>,
            values: Vec<(Id, Id)>,
        }
        let mut scopes = vec![];
        let mut values = vec![];
        let root = self.push(Part::Hole(None))?;
        self.goals.push((root, target));
        if let Some(label) = label {
            self.step = Some(label.token);
            (script.observe)(script.path, StepEvent::Before(label), &|| self.state());
        }
        let mut calls = calls.iter();
        loop {
            let call = calls.next();
            if let Some(call) = call {
                let action = &call.action;
                self.step = Some(action.token);
                if matches!(call.kind, StepKind::Inspect) {
                    self.inspect(script.path, script.observe)?;
                }
                (script.observe)(script.path, StepEvent::Before(action), &|| self.state());
                if let StepKind::Intro(name) = &call.kind {
                    let (slot, want) = self.goals.pop().context("no remaining proof goal")?;
                    let want = self.root(want)?;
                    let (domain, result, universal) = match self.parts[want] {
                        Part::Arrow(domain, body) => (domain, body, false),
                        Part::Quantified(Quantifier::Forall, _, domain, body) => {
                            (domain, body, true)
                        }
                        _ => {
                            self.active = Some(want);
                            bail!(Mismatch(
                                "intro requires an implication or universal goal".into()
                            ));
                        }
                    };
                    // Holes shared with the next goal must be resolved before
                    // introducing a variable that the next goal cannot see.
                    let checkpoint = self.b.exprs.len();
                    self.emit(want, 0)?;
                    self.b.exprs.truncate(checkpoint);
                    let ty = self.emit(domain, 0)?;
                    let body = self.push(Part::Hole(None))?;
                    scopes.push(Scope {
                        outer: slots.len(),
                        slot,
                        domain,
                        body,
                        goals: std::mem::take(&mut self.goals),
                        values: std::mem::take(&mut values),
                    });
                    self.bind(name, ty, slots)?;
                    let result = if universal {
                        self.instantiate(result, *slots.last().unwrap(), 0, 0)?
                    } else {
                        result
                    };
                    self.goals.push((body, result));
                } else {
                    self.step_call(call, slots, script, &mut values)?;
                }
            } else if script.select.assist.is_some() && !self.goals.is_empty() {
                // Keep the original hole pending while enclosing scopes unwind.
                // A failed step never reaches this point.
                self.defer_goal(slots, script)?;
            } else {
                break;
            }
            while self.goals.is_empty()
                && let Some(scope) = scopes.pop()
            {
                let body = self.wrap_lets(scope.body, scope.outer + 1, values)?;
                let lambda = self.push(Part::Intro {
                    outer: scope.outer,
                    domain: scope.domain,
                    body,
                })?;
                self.assign(scope.slot, lambda)?;
                self.truncate_scope(scope.outer, slots);
                self.goals = scope.goals;
                values = scope.values;
            }
            if let Some(call) = call {
                (script.observe)(script.path, StepEvent::After(&call.action), &|| {
                    self.state()
                });
            }
        }
        if let Some(&(_, ty)) = self.goals.last() {
            self.insertion = end;
            (script.observe)(script.path, StepEvent::Unsolved(end.or(self.step)), &|| {
                self.state()
            });
            bail!(Mismatch(format!(
                "unsolved proof goal {}",
                self.describe(ty)
            )));
        }
        if let Some(label) = label {
            (script.observe)(script.path, StepEvent::After(label), &|| self.state());
        }
        let body = self.wrap_lets(root, outer, values)?;
        self.truncate_scope(outer, slots);
        self.goals = pending;
        Ok(body)
    }

    fn wrap_lets(&mut self, mut body: Id, outer: usize, values: Vec<(Id, Id)>) -> Result<Id> {
        // Keep even unused bindings so replay checks their evidence.
        for (i, (domain, value)) in values.into_iter().enumerate().rev() {
            let name = self.telescope[outer + i].0;
            body = self.push(Part::Let {
                name,
                domain,
                value,
                body,
            })?;
        }
        Ok(body)
    }

    fn step_call(
        &mut self,
        call: &ProofCall,
        slots: &mut Vec<Id>,
        script: &mut Script<'_, '_>,
        values: &mut Vec<(Id, Id)>,
    ) -> Result<()> {
        let action = &call.action;
        ensure!(!self.goals.is_empty(), "no remaining proof goal");
        if let StepKind::Let(name, tokens) = &call.kind {
            let domain = self.formula(tokens)?;
            let expected = self.read(domain, slots, 0)?;
            if !tokens[0].is_formula() && tokens[0].arity == 0 {
                ensure!(
                    matches!(self.parts[expected], Part::Local(i)
                        if matches!(self.b.exprs[self.telescope[i].1.0], Expr::Sort(LevelId(0)))),
                    "expected a proposition for local proof {name}"
                );
            }
            let slot = self.push(Part::Hole(None))?;
            let mut args = call.arguments.as_slice();
            self.fill(slot, expected, &mut args, 0, false, 0, slots)?;
            ensure!(args.is_empty(), "unexpected local proof argument");
            values.push((expected, slot));
            self.bind(name, domain, slots)?;
            return Ok(());
        }
        if let StepKind::Context { optional, .. } = call.kind {
            return self.run_context(call, slots, script, optional);
        }
        let (slot, want) = self.goals.pop().unwrap();
        self.active = Some(want);
        if let StepKind::Split(split) = &call.kind {
            let result = self.nat_split(split, want, slots, script)?;
            self.assign(slot, result)?;
            self.active = None;
            return Ok(());
        }
        if matches!(action.text.as_str(), "rw" | "simp" | "simp_only")
            || matches!(call.kind, StepKind::Refl)
        {
            self.rewrite(slot, want, call, slots)?;
            self.active = None;
            return Ok(());
        }
        if action.arity == 0 && action.text != "exact" && action.text != "apply" {
            // The strategy sees a fresh goal with just this telescope.
            // No handle or speculative assignment can cross attempts.
            let checkpoint = self.b.exprs.len();
            let mut ty = self.emit(want, 0)?;
            *self.fuel = self
                .fuel
                .checked_sub(self.b.exprs.len())
                .context("proof refinement work limit exceeded")?;
            let mut snapshot = self.b.clone();
            self.b.exprs.truncate(checkpoint);
            for &(name, domain) in self.telescope.iter().rev() {
                ty = snapshot.pi(name, domain, ty);
            }
            let root = snapshot.path(script.path)?;
            snapshot.declare(
                root,
                vec![],
                ty,
                Kind::Theorem {
                    value: ty,
                    all: vec![root],
                },
            )?;
            let Some(i) = (script.select.local)(script.path, action, snapshot.pending())? else {
                if matches!(call.kind, StepKind::Try) {
                    self.goals.push((slot, want));
                    self.active = None;
                    return Ok(());
                }
                bail!(Mismatch(format!(
                    "{} returned None, unsolved proof goal {}",
                    action.text,
                    self.describe(want)
                )));
            };
            let domain = self.telescope.get(i).context("invalid hypothesis slot")?.1;
            let actual = self.read(domain, &slots[..i], 0)?;
            self.unify(want, actual)?;
            self.assign(slot, slots[i])?;
            self.active = None;
            return Ok(());
        }
        let apply = match action.text.as_str() {
            "exact" if action.arity == 1 => false,
            "apply" if action.arity >= 1 => true,
            _ => bail!("unsupported proof step or wrong arity: {}", action.text),
        };
        let mut expr = call.arguments.as_slice();
        self.fill(slot, want, &mut expr, action.arity - 1, apply, 0, slots)?;
        ensure!(expr.is_empty(), "unexpected proof argument");
        self.active = None;
        Ok(())
    }
}
