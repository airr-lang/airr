//! First-order refinement of applications in an existing telescope.
//! Metavariables live only in a single attempt. The emitted candidate
//! contains ordinary Proof IR nodes and still needs a full kernel check.
use super::*;
use anyhow::bail;
use state::Quantifier;
mod classical;
mod comparison;
pub use comparison::ComparisonRequest;
mod context;
pub use context::Refinement;
mod functions;
mod implicit;
mod induction;
mod lattice;
mod lean;
mod naturals;
mod permutation;
mod polynomial;
pub use lean::{LeanAssist, LeanGoal};
mod polymorphic;
mod products;
mod quantifiers;
mod reals;
mod rewrite;
mod slices;
mod subtypes;
mod suggest;

const APPLICATION_DEPTH: usize = 32;
type Id = usize;
enum FunctionHead {
    Local(usize),
    Projected(Vec<ProofPath>),
    Global,
}

struct ApplicationSite<'a> {
    text: &'a str,
    slot: Id,
    want: Id,
    arity: usize,
    apply: bool,
    rewrite: Option<&'a rewrite::Target>,
    depth: usize,
    locals: &'a [Id],
}

pub(super) type Annotation<'a> = dyn Fn(&mut Builder, &[ProofPath], &IndexMap<String, usize>, &[(NameId, ExprId)]) -> Result<ExprId>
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

// While checking a proposition no proof step is active. Carry the innermost
// failing import back to the declaration that owns the source tokens.
#[derive(Debug)]
struct ImportSite(usize);

impl std::fmt::Display for ImportSite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "imported application at token {}", self.0)
    }
}

pub(super) fn locate_import(error: anyhow::Error, path: &str) -> anyhow::Error {
    let Some(&ImportSite(token)) = error.downcast_ref() else {
        return error;
    };
    error.context(ProofStepLocation {
        declaration: path.into(),
        token,
        insertion: false,
        state: None,
    })
}

struct Script<'a, 'b> {
    path: &'a str,
    // The conclusion and its telescope before any branch-local bindings.
    statement: (ExprId, usize),
    select: Select<'a>,
    remaining: Vec<lean::Open>,
    observe: &'a mut Observe<'b>,
}

// An implication isolates its body from sibling goals. A hypothesis
// rewrite additionally shadows one proof for the duration of this body.
struct Scope {
    outer: usize,
    slot: Id,
    domain: Id,
    body: Id,
    goals: Vec<(Id, Id)>,
    values: Vec<(Id, Id)>,
    shadow: Option<(usize, String)>,
}

// A source identifier cannot contain '#'. Keep the original name readable
// in dependent types even when it can no longer be used in a proof step.
fn shadowed_name(name: &str) -> bool {
    name.contains("#old")
}

struct Attempt<'a> {
    infer_from_premises: bool,
    b: &'a mut Builder,
    annotation: Option<&'a Annotation<'a>>,
    locals: IndexMap<String, usize>,
    telescope: Vec<(NameId, ExprId)>,
    opening: Option<ExprId>,
    nat: ExprId,
    parts: Vec<Part>,
    // Polymorphic constant names are known while their levels are still
    // being inferred, including in the premises of a nested application.
    active_constants: Vec<(Id, ExprId)>,
    goals: Vec<(Id, Id)>,
    active: Option<Id>,
    fuel: &'a mut usize,
    step: Option<usize>,
    insertion: Option<usize>,
}

impl<'a> Attempt<'a> {
    fn new(
        b: &'a mut Builder,
        locals: &IndexMap<String, usize>,
        telescope: &[(NameId, ExprId)],
        nat: ExprId,
        fuel: &'a mut usize,
    ) -> Self {
        Self {
            b,
            annotation: None,
            infer_from_premises: false,
            locals: locals.clone(),
            telescope: telescope.to_vec(),
            opening: None,
            nat,
            parts: Vec::new(),
            active_constants: Vec::new(),
            goals: Vec::new(),
            active: None,
            fuel,
            step: None,
            insertion: None,
        }
    }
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
        let levels = self.levels.len();
        let mut run = |calls: &[ProofCall], alternative: usize, last: bool| {
            fuel = fuel
                .checked_sub(locals.len())
                .context("proof refinement work limit exceeded")?;
            let mut a = Attempt::new(self, locals, telescope, nat, &mut fuel);
            a.annotation = Some(annotation);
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
                self.levels.truncate(levels);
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
        self.read_template(x, slots, depth, under, &mut implicit::Implicits::default())
    }

    fn read_template(
        &mut self,
        x: ExprId,
        slots: &[Id],
        depth: usize,
        under: u64,
        template: &mut implicit::Implicits,
    ) -> Result<Id> {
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
                if let Some(id) = self.natural_notation(f, y)? {
                    return Ok(id);
                }
                if let Some((kind, b)) = state::existential(&self.b.names, &self.b.exprs, f, y) {
                    let (name, domain, body) = (b.name, b.domain, b.body);
                    let domain = self.read_template(domain, slots, depth + 1, under, template)?;
                    let body = self.read_template(body, slots, depth + 1, under + 1, template)?;
                    return self.push(Part::Quantified(kind, name, domain, body));
                }
                let f = self.read_template(f, slots, depth + 1, under, template)?;
                let y = self.read_template(y, slots, depth + 1, under, template)?;
                self.template_app(f, y, depth, &mut template.constants)
            }
            Expr::Forall(ref binder) | Expr::Lam(ref binder) => {
                let (name, domain, body) = (binder.name, binder.domain, binder.body);
                // An implicit binder after an explicit argument (e.g. the
                // two tails of List.Perm.cons) is inferred at application.
                let kind = if !template.types.is_empty() && binder.info == BinderInfo::Implicit {
                    Quantifier::StrictForall
                } else {
                    Quantifier::forall(binder.info)
                };
                // A container's universe may become a hole while reading
                // a template. Remember the data domain before that happens.
                let container = !template.types.is_empty() && self.b.is_container_domain(domain);
                let real_sequence = self.b.is_real(body) && self.same_leaf(domain, self.nat);
                let domain = self.read_template(domain, slots, depth + 1, under, template)?;
                let body = self.read_template(body, slots, depth + 1, under + 1, template)?;
                if matches!(self.b.exprs[x.0], Expr::Lam(_)) {
                    // A set expression can itself occur as a family member.
                    self.push(Part::Lambda(domain, body))
                } else if real_sequence {
                    let marker = self.b.name(NameId(0), ProofPath::FUNCTION);
                    self.push(Part::Quantified(Quantifier::Forall, marker, domain, body))
                } else if name == NameId(0)
                    || (!container
                        && !self.data_domain(domain)?
                        && !template.types.iter().any(|&(_, arg, _)| arg == domain)
                        && !self.uses_binder(body)?)
                {
                    self.push(Part::Arrow(domain, body))
                } else {
                    self.push(Part::Quantified(kind, name, domain, body))
                }
            }
            Expr::Const(name, ref levels)
                if !template.level_params.is_empty() && !levels.is_empty() =>
            {
                let mut actual = levels.clone();
                for u in &mut actual {
                    *u = self.substitute_level(*u, &template.level_params, &template.levels, 0)?;
                }
                self.leaf(Expr::Const(name, actual))
            }
            Expr::Const(_, ref levels)
                if !template.types.is_empty()
                    && levels.iter().any(|&u| {
                        !matches!(self.b.levels[u.0], Level::Zero | Level::Succ(LevelId(0)))
                    }) =>
            {
                let hole = self.push(Part::Hole(None))?;
                template.constants.push((hole, x));
                Ok(hole)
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
        let matches_op = |method, class| {
            self.global(method).ok() == Some(op) && self.global(class).ok() == Some(inst)
        };
        let (dict, name) = if self.same_leaf(ty, self.nat) {
            if matches_op("HMul.hMul", "instHMul") {
                ("instMulNat", "Nat.mul")
            } else if matches_op("HAdd.hAdd", "instHAdd") {
                ("instAddNat", "Nat.add")
            } else if matches_op("HSub.hSub", "instHSub") {
                ("instSubNat", "Nat.sub")
            } else if matches_op("HDiv.hDiv", "instHDiv") {
                ("Nat.instDiv", "Nat.div")
            } else if matches_op("HMod.hMod", "instHMod") {
                ("Nat.instMod", "Nat.mod")
            } else {
                return None;
            }
        } else if self.b.is_int(ty) {
            if matches_op("HMul.hMul", "instHMul") {
                ("Int.instMul", "Int.mul")
            } else if matches_op("HAdd.hAdd", "instHAdd") {
                ("Int.instAdd", "Int.add")
            } else {
                return None;
            }
        } else {
            return None;
        };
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
        self.visit_proof(value, |v, _| {
            if v == hole {
                bail!(Mismatch("cyclic proof assignment".into()))
            }
            Ok(())
        })?;
        self.parts[hole] = Part::Hole(Some(value));
        Ok(())
    }

    // Both the occurs check and custom splits need the same traversal,
    // including references through other assignments and under binders.
    fn visit_proof(
        &mut self,
        value: Id,
        mut visit: impl FnMut(Id, Part) -> Result<()>,
    ) -> Result<()> {
        let mut work = vec![value];
        let mut visited = std::collections::HashSet::new();
        while let Some(v) = work.pop() {
            self.tick()?;
            visit(v, self.parts[v])?;
            if matches!(
                self.parts[v],
                Part::Leaf(_) | Part::Local(_) | Part::Bound(_) | Part::Hole(None)
            ) || !visited.insert(v)
            {
                continue;
            }
            match self.parts[v] {
                Part::Hole(Some(term)) => work.push(term),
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
        Ok(())
    }
    fn same_level(&self, a: LevelId, b: LevelId) -> bool {
        if a == b || self.b.levels[a.0] == self.b.levels[b.0] {
            return true;
        }
        // A type family or a subtype may combine levels from separate
        // declarations. Parameter identity is by name, not arena index.
        let mut work = vec![(a, b)];
        for _ in 0..64 {
            let Some((u, v)) = work.pop() else {
                return true;
            };
            if u == v || self.b.levels[u.0] == self.b.levels[v.0] {
                continue;
            }
            match (&self.b.levels[u.0], &self.b.levels[v.0]) {
                (Level::Succ(x), Level::Succ(y)) => work.push((*x, *y)),
                // Prod's declared sort is max (u + 1) (v + 1). Inferred
                // arguments to Eq.trans use the equivalent (max u v) + 1.
                (Level::Succ(base), Level::Max(a, b)) | (Level::Max(a, b), Level::Succ(base)) => {
                    let (Level::Max(x, y), Level::Succ(s), Level::Succ(t)) = (
                        &self.b.levels[base.0],
                        &self.b.levels[a.0],
                        &self.b.levels[b.0],
                    ) else {
                        return false;
                    };
                    work.extend([(*x, *s), (*y, *t)]);
                }
                (Level::Max(x, y), Level::Max(s, t)) | (Level::IMax(x, y), Level::IMax(s, t)) => {
                    work.extend([(*x, *s), (*y, *t)])
                }
                _ => return false,
            }
        }
        false
    }

    fn same_leaf(&self, x: ExprId, y: ExprId) -> bool {
        match (&self.b.exprs[x.0], &self.b.exprs[y.0]) {
            (Expr::Const(a, u), Expr::Const(b, v)) => {
                a == b
                    && u.len() == v.len()
                    && u.iter().zip(v.iter()).all(|(&x, &y)| self.same_level(x, y))
            }
            (Expr::Nat(a), Expr::Nat(b)) => a == b,
            // A recursive step can pass the zero constructor where the
            // caller wrote a literal. The kernel checks the conversion.
            (Expr::Const(name, levels), Expr::Nat(n))
            | (Expr::Nat(n), Expr::Const(name, levels)) => {
                levels.is_empty()
                    && n.as_ref() == "0"
                    && self.global("Nat.zero").ok() == Some(*name)
            }
            (Expr::Sort(a), Expr::Sort(b)) => self.same_level(*a, *b),
            _ => false,
        }
    }
    fn unify(&mut self, want: Id, actual: Id) -> Result<()> {
        self.unify_tracking(want, actual, |_| {})
    }

    fn unify_tracking(&mut self, want: Id, actual: Id, mut record: impl FnMut(Id)) -> Result<()> {
        let mut work = vec![(want, actual)];
        while let Some((x, y)) = work.pop() {
            self.tick()?;
            let (x, y) = (self.root(x)?, self.root(y)?);
            if x == y {
                continue;
            }
            match (self.parts[x], self.parts[y]) {
                (Part::Hole(None), _) => {
                    record(x);
                    self.assign(x, y)?;
                }
                (_, Part::Hole(None)) => {
                    record(y);
                    self.assign(y, x)?;
                }
                (Part::App(f, a), _) if self.match_family(f, a, y, &mut work)? => (),
                (_, Part::App(g, b)) if self.match_family(g, b, x, &mut work)? => (),
                (Part::App(f, a), _) if self.match_membership(f, a, y, &mut work)? => (),
                (_, Part::App(g, b)) if self.match_membership(g, b, x, &mut work)? => (),
                (Part::App(f, a), Part::App(g, b)) => {
                    if let Some(pair) = self.successor_pair(f, a, g, b)? {
                        work.push(pair);
                    } else {
                        work.extend([(a, b), (f, g)]);
                    }
                }
                (Part::Arrow(f, a), Part::Arrow(g, b))
                | (Part::Lambda(f, a), Part::Lambda(g, b)) => work.extend([(a, b), (f, g)]),
                // A built-in field such as Set.ofPred's predicate has a
                // named input, while fn(A) -> Prop has an anonymous one.
                (Part::Quantified(Quantifier::Forall, _, f, a), Part::Arrow(g, b))
                | (Part::Arrow(g, b), Part::Quantified(Quantifier::Forall, _, f, a))
                    if self.predicate_type(b)? && !self.uses_binder(a)? =>
                {
                    work.extend([(a, b), (f, g)])
                }
                // A family inferred from a field has the form fun a => ?B(a).
                // A dependent pair can instead supply B itself.
                (Part::Lambda(_, body), Part::Local(i))
                | (Part::Local(i), Part::Lambda(_, body))
                    if self.b.family_type(self.telescope[i].1).is_some() =>
                {
                    let local = if matches!(self.parts[x], Part::Local(_)) {
                        x
                    } else {
                        y
                    };
                    let var = self.push(Part::Bound(0))?;
                    work.push((body, self.push(Part::App(local, var))?));
                }
                // The family in Sigma<Vector<A>> is the partial application
                // Vector A. Check its eta expansion against the inferred family.
                (Part::Lambda(domain, body), Part::App(..)) if self.vector_family(y)? => {
                    let var = self.push(Part::Bound(0))?;
                    let family = self.under_binder(y, 0)?;
                    work.push((domain, self.push(Part::Leaf(self.nat))?));
                    work.push((body, self.push(Part::App(family, var))?));
                }
                (Part::App(..), Part::Lambda(..)) if self.vector_family(x)? => work.push((y, x)),
                (Part::Leaf(a), Part::Leaf(b)) if self.same_leaf(a, b) => (),
                // A bare successor rule can infer its predecessor from a
                // literal. Put the assignment on the usual rollback log.
                (Part::Leaf(lit), Part::App(f, x)) | (Part::App(f, x), Part::Leaf(lit))
                    if let Some(pair) = self.predecessor_pair(lit, f, x)? =>
                {
                    work.push(pair);
                }
                (Part::Bound(i), Part::Bound(j)) if i == j => (),
                (Part::Quantified(k, _, t, a), Part::Quantified(l, _, u, b)) if k.same_kind(l) => {
                    work.extend([(a, b), (t, u)])
                }
                (Part::Local(i), Part::Local(j)) if i == j => (),
                _ => {
                    let (mut expected, mut got) = (self.describe(want), self.describe(actual));
                    if let Some((a, lhs, rhs)) = self.equality_parts(want)?
                        && let Some((b, left, right)) = self.equality_parts(actual)?
                    {
                        if expected == got {
                            // Infix equality hides the carrier, including its index bounds.
                            expected = self.describe(a);
                            got = self.describe(b);
                        } else if x == self.root(lhs)? && self.is_hole(rhs)? {
                            // In a chain, the final endpoint can still be unknown.
                            // Report the endpoints that were supposed to agree.
                            expected = self.describe(lhs);
                            got = self.describe(left);
                        } else if x == self.root(rhs)? && self.is_hole(lhs)? {
                            expected = self.describe(rhs);
                            got = self.describe(right);
                        }
                    }
                    bail!(Mismatch(format!(
                        "proof type mismatch, expected {expected}, got {got}"
                    )));
                }
            }
        }
        Ok(())
    }
    fn pending_constant(&self, id: Id) -> Option<NameId> {
        let i = self
            .active_constants
            .binary_search_by_key(&id, |c| c.0)
            .ok()?;
        match self.b.exprs[self.active_constants[i].1.0] {
            Expr::Const(name, _) => Some(name),
            _ => None,
        }
    }

    fn describe(&self, x: Id) -> String {
        state::show(x, |id, _| {
            // A polymorphic constant has a known name even while its
            // universe arguments are waiting for the rest of the call.
            if matches!(self.parts[id], Part::Hole(None))
                && let Some(name) = self.pending_constant(id)
            {
                return state::View::Const(state::label(&self.b.names, name));
            }
            self.view(id)
        })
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
            .filter(|&(i, _)| !self.shadowed(i))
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
        // Show an older binder only if a displayed goal or declaration
        // still refers to it. Its name must be distinct from the new one.
        for i in (0..state.locals.len()).rev() {
            let name = &state.locals[i].name;
            if shadowed_name(name)
                && !state.locals[i + 1..].iter().any(|b| b.ty.contains(name))
                && !state.goals.iter().any(|g| g.contains(name))
            {
                state.locals.remove(i);
            }
        }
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
    // Applying a rule may already produce the requested universal proof.
    // A failed probe must not constrain the next premise or a sibling goal.
    fn matches_result(&mut self, want: Id, actual: Id) -> Result<bool> {
        let expected = self.root(want)?;
        if !matches!(
            (self.parts[expected], self.parts[actual]),
            (Part::Quantified(..), Part::Quantified(..)) | (Part::Arrow(..), Part::Arrow(..))
        ) {
            return Ok(false);
        }
        match self.try_unify(want, actual) {
            Ok(()) => Ok(true),
            Err(error) if error.is::<Mismatch>() => Ok(false),
            Err(error) => Err(error),
        }
    }

    fn try_unify(&mut self, want: Id, actual: Id) -> Result<()> {
        let mut assigned = Vec::new();
        let result = self.unify_tracking(want, actual, |hole| assigned.push(hole));
        if result.is_err() {
            for hole in assigned {
                self.parts[hole] = Part::Hole(None);
            }
        }
        result
    }

    // Later arguments and the surrounding goal may determine an earlier
    // proof's type, as in Iff::mp(lemma, h) or Eq::trans(lemma, h).
    fn defer_proof(&self, terms: &[ProofPath]) -> bool {
        match terms {
            [head, ..] if head.arity == 0 => {
                self.b.implicit_claims.contains_key(&head.text) || head.text.starts_with("#order:")
            }
            [_, arg, ..] => arg.is_instance_request(),
            _ => false,
        }
    }

    // A premise or the result of a projection may itself be universal.
    fn finish_application(
        &mut self,
        site: ApplicationSite<'_>,
        mut result: Id,
        mut actual: Id,
        terms: &mut &[ProofPath],
    ) -> Result<()> {
        let ApplicationSite {
            text,
            slot,
            want,
            arity,
            apply,
            depth,
            locals,
            ..
        } = site;
        let mut pending = vec![];
        let mut deferred = Vec::new();
        let mut used = 0;
        loop {
            actual = self.root(actual)?;
            let (domain, body, universal, implicit) = match self.parts[actual] {
                Part::Arrow(domain, body) => (domain, body, false, false),
                Part::Quantified(kind, _, domain, body) if !kind.is_exists() => {
                    (domain, body, true, kind == Quantifier::StrictForall)
                }
                _ => break,
            };
            // A partially applied premise is itself evidence of an implication.
            if used == arity && (!apply || self.matches_result(want, actual)?) {
                break;
            }
            let arg = self.push(Part::Hole(None))?;
            // Strict implicit binders stay abstract until the caller
            // supplies the next premise or asks apply to generate it.
            if !implicit {
                if used < arity {
                    // An empty list needs its element type. A closure such as
                    // |x| x in List::map may also need the next list argument
                    // before its parameter can be introduced into the context.
                    let head = terms.first().context("missing proof argument")?;
                    // Antisymmetry receives both endpoints from the equality.
                    // Its premises can themselves be implicit lattice rules.
                    let delayed = ProofPath::needs_element_type(terms)
                        // In e.g. div_one(1), the result fixes which One
                        // projection the literal denotes.
                        || (matches!(head.text.as_str(), "0" | "1")
                            && self.b.native_operators.contains_key(head.text.as_str())
                            && self.is_hole(domain)?)
                        || self.defer_proof(terms)
                        || (text == "le_antisymm"
                            && head.arity > 0
                            && (head.text.starts_with("#order:")
                                || self.b.implicit_claims.contains_key(&head.text)));
                    let delayed_closure = if head.closure_parameter().is_some() {
                        let ty = self.root(domain)?;
                        let part = self.parts[ty];
                        matches!(part, Part::Quantified(_, _, input, _) | Part::Arrow(input, _) if self.is_hole(input)?)
                    } else {
                        false
                    };
                    if delayed || delayed_closure {
                        let (arg_terms, rest) = terms.split_at(ProofPath::term_len(terms)?);
                        deferred.push((arg, domain, arg_terms));
                        *terms = rest;
                    } else {
                        self.fill(arg, domain, terms, 0, false, depth + 1, locals)?;
                    }
                    used += 1;
                } else {
                    pending.push((arg, domain));
                }
            } else if site.rewrite.is_some() {
                // A rewrite can infer this argument from the occurrence.
                // Check its domain just like an omitted explicit input.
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
        for (arg, domain, mut expr) in deferred {
            self.fill(arg, domain, &mut expr, 0, false, depth + 1, locals)?;
            ensure!(expr.is_empty(), "unexpected proof argument");
        }
        self.assign(slot, result)?;
        self.goals.extend(pending.into_iter().rev());
        Ok(())
    }

    fn function_head(
        &mut self,
        site: &ApplicationSite<'_>,
        terms: &[ProofPath],
    ) -> Result<FunctionHead> {
        let key = ProofPath::operator_key(site.text);
        if !self.b.operators.contains_key(key) && !self.b.native_operators.contains_key(key) {
            return Ok(self
                .locals
                .get(site.text)
                .copied()
                .map_or(FunctionHead::Global, FunctionHead::Local));
        }
        // A function parameter or an equality can fix the type of a numeral.
        // For an unknown sum/product type, inspect only its own operands.
        let expected = self.root(site.want)?;
        let carrier = match self.parts[expected] {
            _ if key == "#smul" => self.b.unique_carrier(key).or_else(|| {
                self.b
                    .operand_parameter(terms, &self.locals, &self.telescope, &[])
            }),
            Part::Local(i) => Some(i),
            Part::Hole(None)
                if matches!(
                    site.text,
                    "+" | "*" | "-" | "/" | "#neg" | "inv" | "⊓" | "⊔"
                ) =>
            {
                self.b
                    .operand_parameter(terms, &self.locals, &self.telescope, &[])
            }
            _ => None,
        };
        if let Some(prefix) = self.b.projected_operator(key, carrier)? {
            return Ok(FunctionHead::Projected(prefix.to_vec()));
        }
        let Some(name) = self.b.operator_for(key, carrier)? else {
            return Ok(FunctionHead::Global);
        };
        Ok(FunctionHead::Local(
            *self.locals.get(name).context("missing local operation")?,
        ))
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
        let head = terms.first().context("missing proof argument")?;
        let site = ApplicationSite {
            text: &head.text,
            slot,
            want,
            arity: head
                .arity
                .checked_add(extra)
                .context("proof arity overflow")?,
            apply,
            rewrite: None,
            depth,
            locals,
        };
        self.fill_term(site, terms)
    }

    fn fill_term(&mut self, site: ApplicationSite<'_>, terms: &mut &[ProofPath]) -> Result<()> {
        let ApplicationSite {
            text,
            slot,
            want,
            arity,
            apply,
            depth,
            locals,
            ..
        } = site;
        ensure!(
            depth < APPLICATION_DEPTH,
            "proof application depth limit exceeded"
        );
        self.tick()?;
        let input = *terms;
        let (head, rest) = terms.split_first().context("missing proof argument")?;
        *terms = rest;
        // In a type argument (A, B) denotes Prod, while in a value
        // position the same syntax below constructs a pair.
        if matches!(
            (text, head.arity),
            (
                ProofPath::LIST
                    | ProofPath::SET
                    | ProofPath::ARRAY
                    | ProofPath::QUEUE
                    | ProofPath::OPTION
                    | ProofPath::HASH_SET,
                1
            ) | (
                ProofPath::PRODUCT
                    | ProofPath::SUM
                    | ProofPath::EXCEPT
                    | ProofPath::HASH_MAP
                    | ProofPath::VECTOR
                    | ProofPath::CURSOR,
                2
            )
        ) || head.slice_family().is_some()
            || (text == ProofPath::PAIR && head.arity == 2)
                && {
                    let i = self.root(want)?;
                    matches!(self.parts[i], Part::Leaf(id) if matches!(self.b.exprs[id.0], Expr::Sort(_)))
                }
        {
            ensure!(arity == head.arity, "cannot apply a type");
            *terms = input;
            let (value, level) = self.type_argument(terms, depth, locals)?;
            let level = self.b.level(Level::Succ(level));
            let ty = self.leaf(Expr::Sort(level))?;
            self.unify(want, ty)?;
            return self.assign(slot, value);
        }
        if let Some(name) = head.closure_parameter() {
            ensure!(arity == 1, "expected a closure body");
            return self.fill_closure(name, slot, want, terms, depth, locals);
        }
        if matches!(text, "Slice::slice" | "Slice::size") {
            return self.fill_slice(site, terms);
        }
        if head.overloaded_index() {
            return self.fill_index(site, terms);
        }
        if text == "#pow" {
            ensure!(arity == 2, "pow expects a base and a natural exponent");
            let (base, rest) = terms.split_at(ProofPath::term_len(terms)?);
            let (exp, rest) = rest.split_at(ProofPath::term_len(rest)?);
            *terms = rest;
            let expected = self.root(want)?;
            let carrier = match self.parts[expected] {
                Part::Local(i) => Some(i),
                _ => self.b.unique_carrier(text).or_else(|| {
                    self.b
                        .operand_parameter(base, &self.locals, &self.telescope, &[])
                }),
            };
            let prefix = self
                .b
                .projected_operator(text, carrier)?
                .context("missing NPow instance for pow")?;
            let args = [&prefix[1..], exp, base].concat();
            return self.fill_implicit(
                ApplicationSite { arity: 3, ..site },
                self.global("NPow.npow")?,
                &mut &args[..],
            );
        }
        match self.function_head(&site, terms)? {
            FunctionHead::Global => {}
            FunctionHead::Projected(mut prefix) => {
                // Feed the explicit instance to the ordinary implicit
                // argument checker, consuming only this operator's operands.
                ensure!(arity + 1 == prefix[0].arity, "invalid arity for {text}");
                for _ in 0..arity {
                    let (arg, rest) = terms.split_at(ProofPath::term_len(terms)?);
                    prefix.extend_from_slice(arg);
                    *terms = rest;
                }
                let head = &prefix[0];
                let path = head
                    .native_projection()
                    .context("missing native projection")?;
                let site = ApplicationSite {
                    text: &head.text,
                    arity: head.arity,
                    ..site
                };
                return self.fill_implicit(site, self.global(path)?, &mut &prefix[1..]);
            }
            FunctionHead::Local(i) => {
                let actual = self.read(self.telescope[i].1, &locals[..i], 0)?;
                if ProofPath::operator_key(text) == ProofPath::CAST_LITERAL {
                    ensure!(arity == 0, "cannot apply a literal");
                    // Elaborate the same application as an explicit R::natCast(n).
                    // Its argument now has type Nat, so it remains a literal.
                    let site = ApplicationSite { arity: 1, ..site };
                    return self.finish_application(site, locals[i], actual, &mut &input[..1]);
                }
                return self.finish_application(site, locals[i], actual, terms);
            }
        }
        if let Some(law) = text.strip_prefix("#order:") {
            let site = ApplicationSite { text: law, ..site };
            let Some((path, inferred)) = ProofPath::order_projection(law) else {
                return self.strict_trans(site, terms);
            };
            let name = self.global(path)?;
            let decl = self
                .b
                .declarations
                .get(&name)
                .with_context(|| format!("missing order instance for {law}"))?;
            return self.fill_template(
                site,
                terms,
                decl.ty,
                decl.level_params.clone(),
                implicit::Head::OrderLaw(name, inferred),
            );
        }
        if let Some(path) = head.builtin_application() {
            return self.fill_implicit(site, self.global(path)?, terms);
        }
        if head.is_prop_operand() {
            let (formula, rest) = input.split_at(ProofPath::term_len(input)?);
            *terms = rest;
            let prop = self.leaf(Expr::Sort(LevelId(0)))?;
            self.unify(want, prop)?;
            let value = self.formula(formula)?;
            let value = self.read(value, locals, 0)?;
            return self.assign(slot, value);
        }
        if let Some(path) = head.source_function() {
            let f = self
                .b
                .source_functions
                .get(path)
                .context("missing source function")?
                .clone();
            let (ty, value) = if let Some(pointwise) = f.pointwise
                && self.has_dependent_callback(terms, arity, locals)?
            {
                pointwise
            } else {
                (f.ty, f.value)
            };
            return self.fill_template(
                ApplicationSite { text: path, ..site },
                terms,
                ty,
                f.params,
                implicit::Head::Inline(value),
            );
        }
        if let Some(path) = head.imported_definition() {
            let name = self.global(path)?;
            ensure!(
                matches!(
                    self.b.declarations.get(&name).map(|d| &d.kind),
                    Some(Kind::Definition { .. })
                ),
                "{path} is not a definition"
            );
            let site = ApplicationSite { text: path, ..site };
            return self.fill_implicit(site, name, terms).map_err(|error| {
                if error.is::<ImportSite>() {
                    error
                } else {
                    error.context(ImportSite(head.token))
                }
            });
        }
        if matches!(text, ".val" | ".property" | "Subtype::ext") {
            return self.fill_subtype(text, slot, want, terms, arity, apply, depth, locals);
        }
        if text == ProofPath::PAIR {
            // Infer each universe from the component, as in zip's (A, B).
            return self.fill_implicit(site, self.global("Prod.mk")?, terms);
        }
        if text == "Sigma::mk" {
            return self.fill_implicit(site, self.global("Sigma.mk")?, terms);
        }
        if let Some(path) = text
            .strip_prefix("#relation:")
            .or_else(|| text.strip_prefix("#constructor:"))
        {
            let name = self.global(path)?;
            let decl = self
                .b
                .declarations
                .get(&name)
                .context("unknown list relation")?;
            ensure!(
                matches!(
                    (text.starts_with("#relation:"), &decl.kind),
                    (true, Kind::Inductive { .. }) | (false, Kind::Constructor { .. })
                ),
                "invalid list relation or constructor {path}"
            );
            return self.fill_implicit(site, name, terms);
        }
        if head.is_sigma_term() || matches!(text, ".0" | ".1") {
            return self.fill_projection(site, terms);
        }
        if text == "Function::id"
            && arity == 1
            && let Some(p) = terms.first()
            && (matches!(p.text.as_str(), ProofPath::PAIR | ProofPath::PRODUCT)
                || (p.arity == 1 && self.local_type_family(&p.text)))
        {
            let ty = if p.arity == 1 {
                // A family can return an arbitrary Sort, not just Type.
                let ty = self.push(Part::Hole(None))?;
                let sort = self.push(Part::Hole(None))?;
                self.fill(ty, sort, terms, 0, false, depth + 1, locals)?;
                self.sort_of(sort)?;
                ty
            } else {
                self.type_argument(terms, depth + 1, locals)?.0
            };
            let marker = self.b.name(NameId(0), ProofPath::FUNCTION);
            let actual = self.push(Part::Quantified(Quantifier::Forall, marker, ty, ty))?;
            self.unify(want, actual)?;
            let x = self.push(Part::Bound(0))?;
            let value = self.push(Part::Lambda(ty, x))?;
            return self.assign(slot, value);
        }
        if head.is_set_operation()
            && !matches!(text, "Fin::mk" | ".is_lt" | "Subtype::mk")
            && arity > 0
            && !self
                .global(text)
                .is_ok_and(|id| self.b.declarations.contains_key(&id))
        {
            let (arg, rest) = input.split_at(ProofPath::term_len(input)?);
            if text == "comp"
                && arity == 2
                && arg.iter().any(|p| {
                    p.is_variant_term()
                        || p.closure_parameter().is_some()
                        || p.source_function().is_some()
                        || (p.arity > 0 && self.locals.contains_key(&p.text))
                })
            {
                return self.fill_composition(site, terms);
            }
            *terms = rest;
            let (domain, value) = sets::data(self.b, arg, &self.locals, &self.telescope, self.nat)?;
            let ty = self.read(domain, locals, 0)?;
            self.unify(want, ty)?;
            let value = self.read(value, locals, 0)?;
            return self.assign(slot, value);
        }
        if matches!(text, "HashMap::empty" | "HashSet::empty") && arity != 0 {
            let map = text == "HashMap::empty";
            ensure!(
                arity == if map { 2 } else { 1 },
                "wrong number of type arguments to {text}"
            );
            let mut types = Vec::new();
            let mut levels = Vec::new();
            for _ in 0..arity {
                let (ty, level) = self.type_argument(terms, depth + 1, locals)?;
                types.push(ty);
                levels.push(level);
            }
            let family = self.global(if map { "AirR.HashMap" } else { "AirR.HashSet" })?;
            let head = self.leaf(Expr::Const(family, levels.into_boxed_slice()))?;
            let domain = self.applications(head, &types)?;
            self.unify(want, domain)?;
            return self.fill_implicit(
                ApplicationSite { arity: 0, ..site },
                self.global(if map {
                    "AirR.HashMap.empty"
                } else {
                    "AirR.HashSet.empty"
                })?,
                terms,
            );
        }
        if matches!(text, "List::nil" | "Option::none" | "Queue::empty")
            && arity == 1
            && terms
                .first()
                .is_some_and(|p| p.arity == 0 || p.is_container_type() || p.text == ProofPath::PAIR)
        {
            let (element, rest) = terms.split_at(ProofPath::term_len(terms)?);
            *terms = rest;
            let int = if element.iter().any(|p| p.text == "Int") {
                let name = self.global("Int")?;
                Some(self.b.node(Expr::Const(name, Box::new([]))))
            } else {
                None
            };
            let types = domains::Domains {
                generics: &[],
                locals: &self.locals,
                telescope: &self.telescope,
                nat: self.nat,
                int,
            };
            let (u, a) = types.element(self.b, element, &[], 0)?;
            let (family, ctor) = match text {
                "List::nil" => ("List", "List.nil"),
                "Queue::empty" => ("Std.Queue", "AirR.Queue.empty"),
                _ => ("Option", "Option.none"),
            };
            let domain = self.b.container(family, u, a)?;
            let domain = self.read(domain, locals, 0)?;
            self.unify(want, domain)?;
            return self.fill_implicit(
                ApplicationSite { arity: 0, ..site },
                self.global(ctor)?,
                terms,
            );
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
        if text == "Iff::rfl" {
            ensure!(arity == 0, "Iff::rfl takes no explicit arguments");
            return self.fill_iff_rfl(slot, want, None);
        }
        if text == "Eq::refl" {
            ensure!(arity == 1, "expected one argument to Eq::refl");
            if self.is_equality(want)? {
                return self.fill_refl(slot, want, terms, depth, locals, None);
            }
            // A nested equality may still have an unknown carrier.
            return self.fill_implicit(site, self.global("Eq.refl")?, terms);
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
            "Nat" | "Int" | "Real" | "Bool" | "UInt64" => Some((text, 0)),
            "+" if real => Some(("AirRReal.add", 2)),
            "*" if real => Some(("AirRReal.mul", 2)),
            "-" if real => Some(("AirRReal.sub", 2)),
            "/" if real => Some(("AirRReal.div", 2)),
            "#neg" if real => Some(("AirRReal.neg", 1)),
            "#neg"
                if signed
                    && terms.first().is_some_and(|p| {
                        p.text.as_bytes().first().is_some_and(u8::is_ascii_digit)
                    }) =>
            {
                Some(("Int.negOfNat", 1))
            }
            "#neg" if signed => Some(("Int.neg", 1)),
            "-" if signed => Some(("Int.sub", 2)),
            "/" if signed => Some(("AirR.Int.ediv", 2)),
            "%" if signed => Some(("AirR.Int.emod", 2)),
            "Int::sub" => Some(("Int.sub", 2)),
            "Int::natAbs" => Some(("Int.natAbs", 1)),
            "Int::toNat" => Some(("AirR.Int.toNat", 1)),
            "Int::abs" => Some(("AirR.Int.abs", 1)),
            "Int::neg" => Some(("Int.neg", 1)),
            "Int::negOfNat" => Some(("Int.negOfNat", 1)),
            "Int::subNatNat" => Some(("Int.subNatNat", 2)),
            "Int::add" => Some(("Int.add", 2)),
            "Int::mul" => Some(("Int.mul", 2)),
            "Int::ofNat" => Some(("Int.ofNat", 1)),
            "Int::pow" => Some(("Int.pow", 2)),
            "Int::negSucc" => Some(("Int.negSucc", 1)),
            "#neg" => bail!("expected a Real operand"),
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
            _ => head
                .nat_binary_operation()
                .map(|name| (name, 2))
                .or_else(|| head.nat_definition()),
        };
        let name = if let Some((op, expected)) = operation {
            ensure!(arity == expected, "expected {expected} operands for {text}");
            self.global(op)?
        } else if let Some(op) = head
            .list_operation()
            .or_else(|| head.index_operation())
            .or_else(|| head.vector_operation())
            .or_else(|| head.queue_operation())
            .or_else(|| head.cursor_operation())
            .or_else(|| head.option_operation())
            .or_else(|| head.branch_operation())
            .or_else(|| head.word_operation())
            .or_else(|| head.table_operation())
        {
            self.global(op)?
        } else if head.is_range_operation() {
            let path = match text {
                "Slice::data" => "Std.Slice.internalRepresentation".to_owned(),
                "Slice::mk" => "Std.Slice.mk".to_owned(),
                "Range::mem" => "AirR.Range.mem".to_owned(),
                _ => {
                    let (family, op) = text.split_once("::").context("missing range operation")?;
                    let path = if family == "Range" {
                        "Std.Legacy.Range"
                    } else {
                        head.interval().context("missing range type")?.path
                    };
                    format!("{path}.{op}")
                }
            };
            self.global(&path)?
        } else if text == "Prod::beq" {
            self.global("AirR.Prod.beq")?
        } else if text == "Bool::dichotomy" {
            self.global("AirR.Bool.dichotomy")?
        } else if text == "Bool::false_ne_true" {
            self.global("AirR.Bool.false_ne_true")?
        } else if text == ".is_lt" {
            self.global("Fin.is_lt")?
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
                || text == ProofPath::PERM
                || matches!(d.kind, Kind::Theorem { .. } | Kind::Axiom { .. }),
            "expected a theorem, got {text}"
        );
        // Eliminate False into a proof or into a value, e.g. a function
        // out of an empty subtype. Its expected result fixes the universe.
        let ex_falso = text == "False::elim";
        if arity > 0
            && let Some(first) = terms.first()
        {
            if first.is_instance_request() {
                return self.request_comparison(want, locals, first, text);
            }
            if let Some(message) = first.text.strip_prefix(ProofPath::MISSING_COMPARISON) {
                bail!(Mismatch(message.into()));
            }
        }
        if self.b.implicit_claims.contains_key(text)
            || head.is_list_term()
            || head.is_variant_term()
            || (head.word_operation().is_some() && !matches!(d.kind, Kind::Theorem { .. }))
            || head.table_operation().is_some()
            || matches!(text, "Nat::beq" | "Bool::beq" | "Prod::beq")
            || text == ProofPath::PERM
            || matches!(text, "Eq::trans" | "Eq::symm" | "Subtype::mk")
        {
            return self.fill_implicit(site, name, terms);
        }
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
        let mut deferred = vec![];
        while let Expr::Forall(binder) = self.b.exprs[ty.0].clone() {
            // Init may give names to the remaining premises of a rule.
            // As for a local implication, apply keeps a partial application
            // only when it already proves the entire goal.
            if used == arity && binder.info == BinderInfo::Implicit && !apply {
                // An entire order law (e.g. le_trans) may be passed as a
                // universally quantified argument, including its indices.
                let expected = self.root(want)?;
                if matches!(
                    self.parts[expected],
                    Part::Quantified(Quantifier::Forall | Quantifier::StrictForall, ..)
                ) {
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
                    Part::Quantified(Quantifier::Forall | Quantifier::StrictForall, ..) => {
                        !apply || partial
                    }
                    Part::Arrow(..) | Part::Hole(None) => partial,
                    _ => false,
                };
                if may_stop {
                    let remaining = self.read(ty, &args, 0)?;
                    // A nested lemma can determine universe-dependent
                    // constants in the caller's premise, e.g. Subset.rfl
                    // supplies Set.Mem to image_mono before instantiation.
                    if (!apply
                        && (binder.name == NameId(0)
                            || head.is_logic_rule()
                            || (used > 0 && self.matches_result(want, remaining)?)))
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
                    if terms
                        .first()
                        .is_some_and(|p| p.text == ProofPath::COMPARISON_OPERAND)
                    {
                        // Leave this argument as a metavariable. Unifying the
                        // result and checking supplied premises must solve it.
                        *terms = &terms[1..];
                    } else if (matches!(self.b.exprs[binder.body.0], Expr::Forall(_))
                        || matches!(text, "Iff::trans" | "Iff::symm"))
                        && self.defer_proof(terms)
                    {
                        let (proof, rest) = terms.split_at(ProofPath::term_len(terms)?);
                        deferred.push((arg, domain, proof));
                        *terms = rest;
                    } else {
                        self.fill(arg, domain, terms, 0, false, depth + 1, locals)?;
                    }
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
        // A projection can return another implication. Once the supplied
        // arguments fix its type, apply may leave its inputs as goals even
        // when there are no further explicit arguments.
        if (used < arity || apply)
            && pending.is_empty()
            && deferred.is_empty()
            && matches!(
                text,
                "And::left"
                    | "And::right"
                    | "Iff::mp"
                    | "Iff::mpr"
                    | "Nat::succ_ne_zero"
                    | "Nat::not_lt_zero"
                    | "Nat::not_succ_le_zero"
            )
        {
            return self.finish_application(
                ApplicationSite {
                    arity: arity - used,
                    ..site
                },
                result,
                conclusion,
                terms,
            );
        }
        ensure!(used == arity, "too many arguments to {text}");
        self.unify(want, conclusion)?;
        for (arg, domain, mut proof) in deferred {
            self.fill(arg, domain, &mut proof, 0, false, depth + 1, locals)?;
        }
        self.assign(slot, result)?;
        self.goals.extend(pending.into_iter().rev());
        Ok(())
    }
    fn emit(&mut self, x: Id, depth: usize) -> Result<ExprId> {
        self.emit_under(x, depth, 0, &mut vec![], &mut Default::default())
    }
    fn emit_under(
        &mut self,
        x: Id,
        depth: usize,
        under: usize,
        scopes: &mut Vec<(usize, usize)>,
        shared: &mut std::collections::HashMap<Id, (usize, ExprId)>,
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
                let domain = self.emit_under(domain, depth + 1, under, scopes, shared)?;
                let body =
                    self.emit_under(body, depth + 1, under + 1, scopes, &mut Default::default())?;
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
                // Polynomial proofs reuse the same Horner terms many times.
                // Keep that sharing within one binder scope. A deeper use
                // must still walk the term to enforce the depth limit.
                if let Some(&(checked_depth, id)) = shared.get(&x)
                    && depth <= checked_depth
                {
                    return Ok(id);
                }
                let f = self.emit_under(f, depth + 1, under, scopes, shared)?;
                let y = self.emit_under(y, depth + 1, under, scopes, shared)?;
                let id = self.b.node(Expr::App(f, y));
                shared.insert(x, (depth, id));
                id
            }
            Part::Let {
                name,
                domain,
                value,
                body,
            } => {
                let ty = self.emit_under(domain, depth + 1, under, scopes, shared)?;
                let value = self.emit_under(value, depth + 1, under, scopes, shared)?;
                let body =
                    self.emit_under(body, depth + 1, under + 1, scopes, &mut Default::default())?;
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
                let ty = self.emit_under(domain, depth + 1, under, scopes, shared)?;
                let shift = (self.locals.len() + under)
                    .checked_sub(outer)
                    .context("out-of-scope implication")?;
                scopes.push((outer, shift));
                let body =
                    self.emit_under(body, depth + 1, under + 1, scopes, &mut Default::default())?;
                scopes.pop();
                self.b
                    .binder(NameId(0), ty, body, BinderInfo::Default, true)
            }
            Part::Arrow(domain, body) | Part::Lambda(domain, body) => {
                let lambda = matches!(self.parts[x], Part::Lambda(..));
                let domain = self.emit_under(domain, depth + 1, under, scopes, shared)?;
                let body =
                    self.emit_under(body, depth + 1, under + 1, scopes, &mut Default::default())?;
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

    // Both source intro and a focused callback must close the entire
    // implication before exposing a binder to the body. An unresolved hole
    // shared with a sibling cannot be assigned a branch-local variable.
    fn introduction(&mut self, want: Id) -> Result<(Id, Id, bool, ExprId)> {
        let want = self.root(want)?;
        let (domain, result, universal) = match self.parts[want] {
            Part::Arrow(domain, body) => (domain, body, false),
            Part::Quantified(kind, _, domain, body) if !kind.is_exists() => (domain, body, true),
            _ => {
                self.active = Some(want);
                bail!(Mismatch(
                    "intro requires an implication or universal goal".into()
                ));
            }
        };
        let checkpoint = self.b.exprs.len();
        self.emit(want, 0)?;
        self.b.exprs.truncate(checkpoint);
        Ok((domain, result, universal, self.emit(domain, 0)?))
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
        while matches!(self.b.exprs[ty.0], Expr::Forall(_)) {
            if assist.is_some() && calls.as_slice().is_empty() {
                break;
            }
            if calls.as_slice().first().is_some_and(|c| {
                matches!(
                    c.action.text.as_str(),
                    "exact" | "apply" | "rw" | "simp" | "simp_only"
                ) || matches!(c.kind, StepKind::Split(_) | StepKind::Context { .. })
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
            let StepKind::Intro(names) = &call.kind else {
                bail!(Mismatch("expected intro for implication".into()));
            };
            for (name, token) in names {
                self.step = Some(*token);
                let Expr::Forall(binder) = self.b.exprs[ty.0].clone() else {
                    bail!(Mismatch(
                        "intro requires an implication or universal goal".into()
                    ));
                };
                self.bind(name, binder.domain, &mut slots)?;
                ty = binder.body;
                self.opening = Some(ty);
            }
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

    fn shadowed(&self, i: usize) -> bool {
        self.locals
            .get_index(i)
            .is_some_and(|(key, _)| shadowed_name(key))
    }

    fn rename_local(&mut self, i: usize, key: String) -> Result<String> {
        let (old, _) = self
            .locals
            .shift_remove_index(i)
            .context("missing local binder")?;
        self.telescope[i].0 = self.b.name(NameId(0), &key);
        self.locals.shift_insert(i, key, i);
        Ok(old)
    }

    fn enter_scope(
        &mut self,
        name: &str,
        shadow: Option<usize>,
        slots: &mut Vec<Id>,
        values: &mut Vec<(Id, Id)>,
    ) -> Result<Scope> {
        let (slot, want) = self.goals.pop().context("no remaining proof goal")?;
        let (domain, result, universal, ty) = self.introduction(want)?;
        let body = self.push(Part::Hole(None))?;
        let shadow = if let Some(i) = shadow {
            // Earlier proofs and dependent declarations still refer to the
            // original slot. Only further lookups should see the new one.
            Some((i, self.rename_local(i, format!("{name}#old{i}"))?))
        } else {
            None
        };
        let scope = Scope {
            outer: slots.len(),
            slot,
            domain,
            body,
            goals: std::mem::take(&mut self.goals),
            values: std::mem::take(values),
            shadow,
        };
        self.bind(name, ty, slots)?;
        let result = if universal {
            self.instantiate(result, *slots.last().unwrap(), 0, 0)?
        } else {
            result
        };
        self.goals.push((body, result));
        Ok(scope)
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
        let mut scopes = vec![];
        let mut rewrites = vec![];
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
                if let StepKind::Intro(names) = &call.kind {
                    for (name, token) in names {
                        self.step = Some(*token);
                        scopes.push(self.enter_scope(name, None, slots, &mut values)?);
                    }
                } else if let StepKind::Rewrite { at: Some(name), .. } = &call.kind {
                    let continuation = self.rewrite_hypothesis(name, call, slots)?;
                    rewrites.push((continuation, name));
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
                if let Some((i, name)) = scope.shadow {
                    self.rename_local(i, name)?;
                }
                self.goals = scope.goals;
                values = scope.values;
            }
            if let Some(&(slot, name)) = rewrites.last()
                && self.goals.last().is_some_and(|g| g.0 == slot)
            {
                rewrites.pop();
                let &i = self
                    .locals
                    .get(name)
                    .context("missing rewritten hypothesis")?;
                scopes.push(self.enter_scope(name, Some(i), slots, &mut values)?);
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
        ensure!(
            !matches!(call.kind, StepKind::Suggest),
            "unresolved search strategy"
        );
        if let StepKind::Let(name, tokens)
        | StepKind::LetBy {
            name, ty: tokens, ..
        } = &call.kind
        {
            let domain = self.formula(tokens)?;
            let expected = self.read(domain, slots, 0)?;
            if !tokens[0].is_formula() && tokens[0].arity == 0 {
                ensure!(
                    matches!(self.parts[expected], Part::Local(i)
                        if matches!(self.b.exprs[self.telescope[i].1.0], Expr::Sort(LevelId(0)))),
                    "expected a proposition for local proof {name}"
                );
            }
            let slot = if let StepKind::LetBy { steps, end, .. } = &call.kind {
                // Isolate sibling goals and bind the fact only after its proof closes.
                let value = self.block(expected, steps, None, Some(*end), slots, script)?;
                self.step = Some(action.token);
                value
            } else {
                let slot = self.push(Part::Hole(None))?;
                let mut args = call.arguments.as_slice();
                self.fill(slot, expected, &mut args, 0, false, 0, slots)?;
                ensure!(args.is_empty(), "unexpected local proof argument");
                slot
            };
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
            let result = self.split(split, want, slots, script)?;
            self.assign(slot, result)?;
            self.active = None;
            return Ok(());
        }
        if matches!(call.kind, StepKind::Refl) {
            ensure!(
                action.arity == 0 && call.arguments.is_empty(),
                "rfl takes no arguments"
            );
            self.reflexive_goal(slot, want, script)?;
            self.active = None;
            return Ok(());
        }
        if matches!(call.kind, StepKind::Call) && action.text == "lattice" {
            ensure!(call.arguments.is_empty(), "lattice takes no arguments");
            let proof = self.lattice(want, slots)?;
            self.assign(slot, proof)?;
            self.active = None;
            return Ok(());
        }
        if matches!(action.text.as_str(), "rw" | "simp" | "simp_only") {
            let siblings = self.goals.len();
            self.rewrite(slot, want, call, slots)?;
            if let StepKind::Simp(rules) = &call.kind
                && self.goals.len() > siblings
            {
                self.simp_registered(slots, script, rules, siblings, want)?;
            }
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
        if !apply
            && let [head, args @ ..] = expr
            && head.text == "Eq::refl"
            && head.arity == 1
            && self.is_equality(want)?
        {
            self.tick()?;
            expr = args;
            self.fill_refl(slot, want, &mut expr, 0, slots, Some(script))?;
        } else if !apply && matches!(expr, [head] if head.text == "Iff::rfl" && head.arity == 0) {
            expr = &[];
            self.fill_iff_rfl(slot, want, Some(script))?;
        } else {
            self.fill(slot, want, &mut expr, action.arity - 1, apply, 0, slots)?;
        }
        ensure!(expr.is_empty(), "unexpected proof argument");
        self.active = None;
        Ok(())
    }
}
