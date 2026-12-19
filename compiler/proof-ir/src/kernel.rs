//! Adapter from one export to the AirR type checker. Only the selected root
//! and the constants it uses are checked. Default APIs enforce the empty
//! axiom policy. Formal opt-in checks keep the policy with their results.
use super::{
    Authority, Declaration, Expr, ExprId, Kind, Level, LevelId, Name, NameId, Pending, Safety,
};
use anyhow::{Context, Result, bail, ensure};
use std::collections::{HashMap, HashSet};

// Bootstrapped from compiler/proof-ir/kernel.airr. The generated module uses
// the same checked vector operations as other AirR host programs.
#[rustfmt::skip]
#[allow(clippy::all, while_true)]
#[path = "../../seed/proof-ir/kernel.rs"]
mod cpu;
mod budget;
mod cache;
mod options;
pub use options::ProofOptions;
mod policy;
pub use policy::{AxiomPolicy, AxiomReport};
mod compatibility;
pub use compatibility::{DiagnosticSurvey, Trial};
mod library;
pub use budget::{LibraryBudget, LibraryUsage};
pub use cache::Checker;
use cache::{Accepted, Instance};
pub use library::Library;
mod cost;
mod generic;
mod helpers;
mod lowering;
pub use generic::GenericComparison;
pub use cost::{Cost, DeclarationCost, Limit, Profile};
mod equality;
mod list;
mod natural;
pub(crate) use natural::standard as standard_nat_operation;
mod predicate;
mod proposition;
mod quotient;
mod shape;
mod structure;
mod unary;

pub(super) const TERM_LIMIT: usize = 200_000;
const DEPTH_LIMIT: usize = 32;
const MAX_ACTIVE: usize = 48;

#[derive(Clone, Copy)]
enum Schema {
    Equality,
    Mutual,
    Structure(structure::Structure),
    Unary,
    Exact,
}

pub(super) struct Statement {
    pub hypotheses: Vec<i64>,
    pub dependencies: HashSet<NameId>,
    pub equality_members: HashSet<NameId>,
}

/// A checked result is scoped to the environment that gave the statement
/// its meaning. No other declaration in the input is promoted by this check.
#[derive(Debug)]
pub struct Checked<'a> {
    env: &'a Pending,
    name: NameId,
    dependencies: HashSet<NameId>,
    policy: Authority,
    paths: std::collections::BTreeMap<String, Vec<String>>,
}

impl Checked<'_> {
    pub fn statement(&self) -> &Expr {
        self.env.expr(self.env.declarations[&self.name].ty)
    }

    pub fn dependencies(&self) -> impl Iterator<Item = &Declaration> {
        self.dependencies.iter().map(|n| &self.env.declarations[n])
    }
}

impl Pending {
    /// Check a definition without treating its type as a proposition.
    pub fn check_definition(&self, name: &str) -> Result<Checked<'_>> {
        self.checker().check_definition(name)
    }

    /// Validate one complete declaration group without importing any proof.
    pub fn check_inductive(&self, name: &str) -> Result<&crate::Group> {
        self.checker().check_inductive(name)
    }

    fn checked_group(&self, member: NameId) -> Result<(&crate::Group, Schema)> {
        let group = self.group(member).context("missing inductive group")?;
        let [family] = group.types.as_slice() else {
            structure::mutual::check(self, group)?;
            return Ok((group, Schema::Mutual));
        };
        let ty = &self.declarations[family];
        let Kind::Inductive {
            num_params,
            num_indices,
            num_nested,
            is_rec,
            ..
        } = ty.kind
        else {
            bail!("invalid inductive family")
        };
        // Closed schemas have no arbitrary domains to type-check. Use their
        // fast path only for an exact match. Arity alone cannot distinguish
        // a binary tree from a unary counter, or a family from equality.
        let exact = match (num_indices, num_nested, is_rec, num_params) {
            (0, 0, false, _) if group.ctors.is_empty() => {
                proposition::check_empty(self, group).map(|_| Schema::Exact)
            }
            (0, 0, true, 0) if group.ctors.len() == 2 => {
                unary::check(self, group).map(|_| Schema::Unary)
            }
            (0, 0, true, 1) if group.ctors.len() == 2 => {
                list::check(self, group, false).map(|_| Schema::Exact)
            }
            (1 | 2, 0, false, 2) => equality::check(self, group).map(|heterogeneous| {
                if heterogeneous {
                    Schema::Exact
                } else {
                    Schema::Equality
                }
            }),
            (1, 0, true, 0) => predicate::check(self, group).map(|_| Schema::Exact),
            (1, 0, true, 1) if ty.level_params.is_empty() => {
                predicate::check_from(self, group).map(|_| Schema::Exact)
            }
            (1, 0, true, 1) => list::check(self, group, true).map(|_| Schema::Exact),
            _ => return Ok((group, Schema::Structure(structure::check(self, group)?))),
        };
        let schema = match exact {
            Ok(schema) => schema,
            Err(first) => Schema::Structure(structure::check(self, group).context(first)?),
        };
        Ok((group, schema))
    }

    pub(super) fn convertible(
        &self,
        name: &str,
        lhs: ExprId,
        rhs: ExprId,
        options: &ProofOptions,
    ) -> Result<bool> {
        let target = self.theorem(name)?;
        let mut session = options.goal_session(self, target.name, &[(self, lhs), (self, rhs)])?;
        session.check_identity(target)?;
        session.active.push(target.name);
        let params = session.parameters(target)?;
        let left = session.lower(self, target, &params, lhs)?;
        let right = session.lower(self, target, &params, rhs)?;
        session.run_cpu(cpu::Request::Compare(left, right))
    }

    // Validate only the statement and its dependencies. Reserve the theorem
    // name so that no helper can import the proof that is being replaced.
    pub(super) fn inspect(&self, name: &str, options: &ProofOptions) -> Result<Statement> {
        let target = self.theorem(name)?;
        let mut session = options.goal_session(self, target.name, &[(self, target.ty)])?;
        session.check_identity(target)?;
        session.active.push(target.name);
        let params = session.parameters(target)?;
        let ty = session
            .lower(self, target, &params, target.ty)
            .map_err(|e| self.refusal(&session.active, 0, session.diagnostic(&e), e))?;
        let mut hypotheses = vec![];
        let valid = session.run_with_hypotheses(cpu::Request::Inspect(ty), &mut hypotheses)?;
        ensure!(valid, "kernel rejected statement");
        Ok(Statement {
            hypotheses,
            dependencies: session
                .instances
                .into_keys()
                .map(|(n, _)| n)
                .chain(session.group_members)
                .collect(),
            equality_members: session.equality_members,
        })
    }

    /// Check the theorem's own statement and proof, allowing no axioms.
    pub fn check(&self, name: &str) -> Result<Checked<'_>> {
        self.checker().check(name)
    }

    /// Check a candidate against this environment's independently supplied
    /// statement. After checking the candidate's own dependencies, replay the
    /// root in self, excluding the target and its dependents.
    pub fn verify(&self, name: &str, candidate: &Pending) -> Result<Checked<'_>> {
        self.verify_as(name, candidate, name)
    }

    /// Replay a separately named candidate, keeping the original target
    /// excluded even when both declarations occur in the same export.
    pub fn verify_as(&self, target: &str, candidate: &Pending, proof: &str) -> Result<Checked<'_>> {
        self.verify_as_with_policy(target, candidate, proof, AxiomPolicy::AirrStrict)
    }

    pub fn verify_as_with_policy(
        &self,
        target: &str,
        candidate: &Pending,
        proof: &str,
        options: impl Into<ProofOptions>,
    ) -> Result<Checked<'_>> {
        let options = options.into();
        candidate.check_proposal(target, proof, &options)?;
        let original = self.theorem(target)?;
        let proposed = candidate.theorem(proof)?;
        let mut session = options.goal_session(
            self,
            original.name,
            &[
                (self, original.ty),
                (candidate, proposed.ty),
                (candidate, proposed.value().context("missing proof")?),
            ],
        )?;
        session
            .replay(target, candidate, proof)
            .map_err(|e| self.refusal(&session.active, 0, session.diagnostic(&e), e))
    }

    fn check_proposal(&self, target: &str, proof: &str, options: &ProofOptions) -> Result<()> {
        options
            .checker(self)
            .check_named(proof, true)
            .map_err(|e| {
                if proof == target {
                    e
                } else {
                    AxiomReport::via(target, e)
                }
            })?;
        Ok(())
    }

    pub(super) fn theorem(&self, name: &str) -> Result<&Declaration> {
        let d = self
            .find(name)
            .with_context(|| format!("unknown theorem {name}"))?;
        ensure!(
            matches!(d.kind, Kind::Theorem { .. }),
            "{name} is not a theorem"
        );
        Ok(d)
    }

    // Do not identify a numeric name component with a string or parse a
    // pretty-printed qualified name back into components.
    pub(crate) fn resolve(&self, src: &Pending, mut name: NameId) -> Result<NameId> {
        if std::ptr::eq(self, src) {
            return Ok(name);
        }
        let mut path = vec![];
        while name != NameId(0) {
            let part = src.name(name);
            path.push(part);
            name = match *part {
                Name::Str(pre, _) | Name::Num(pre, _) => pre,
                Name::Anonymous => unreachable!(),
            };
        }
        path.into_iter().rev().try_fold(NameId(0), |pre, part| {
            let key = match part {
                Name::Str(_, s) => Name::Str(pre, s.clone()),
                Name::Num(_, i) => Name::Num(pre, *i),
                Name::Anonymous => unreachable!(),
            };
            self.names
                .get_index_of(&key)
                .map(NameId)
                .context("constant outside the target environment")
        })
    }
}

// One immutable next hop per longest path, owned by the exact universe
// instance. A rolled-back unit cannot leave a dangling arena reference.
#[derive(Clone, Default)]
struct Height {
    len: usize,
    path: Option<std::sync::Arc<Hop>>,
}
struct Hop(NameId, Option<std::sync::Arc<Hop>>);

// References are arena offsets. The checker never accepts raw offsets from a file.
struct Session<'a, 'c> {
    accepted: Option<&'c Accepted>,
    staged: Accepted,
    charged: Cost,
    env: &'a Pending,
    terms: Vec<cpu::Term>,
    // Candidate arena IDs only. No verification result lives in this table.
    input_slots: Vec<u32>,
    plans: lowering::Plans,
    binder_labels: lowering::BinderLabels,
    labels: Vec<String>,
    work: cpu::Work,
    levels: cpu::Levels,
    instances: HashMap<Instance, (i64, Height)>,
    children: Height,
    numerals: HashMap<Box<str>, i64>,
    strings: HashMap<Box<str>, i64>,
    group_members: HashSet<NameId>,
    // While checking mutually recursive signatures, only explicitly
    // reconstructed positive fields may see a provisional family head.
    checking_mutual: Vec<NameId>,
    records: HashMap<NameId, structure::Structure>,
    equality_members: HashSet<NameId>,
    active: Vec<NameId>,
    // While scheduling dependencies for an open goal, its old proof must
    // never become an available dependency, even through another theorem.
    reserved: Option<NameId>,
    // A group can lower several declarations at the same stack depth.
    // Their dependencies belong to the member currently being lowered.
    edge_owner: Option<(usize, NameId)>,
    depth: usize,
    trace: Option<Box<cost::Trace>>,
    generic_sample: Option<Box<generic::Sample>>,
    shared: Option<Box<budget::Ledger>>,
    // Resolved in the current input. A partial set is diagnostic-only.
    standard: HashSet<NameId>,
    custom_hashes: Option<HashMap<NameId, crate::Digest>>,
    policy: Authority,
    audit: Option<policy::Edges>,
}

impl<'a> Session<'a, '_> {
    fn new(env: &'a Pending) -> Self {
        Self {
            standard: HashSet::new(),
            policy: Authority::default(),
            custom_hashes: None,
            audit: None,
            env,
            terms: vec![],
            input_slots: vec![],
            plans: Default::default(),
            binder_labels: Default::default(),
            labels: vec![],
            work: cpu::Work {
                frames: vec![],
                opened: vec![],
                checked: vec![],
                shared: false,
                recent: vec![],
                applications: HashMap::new(),
                rebuilt: HashMap::new(),
                substitutions: HashMap::new(),
                beta: HashMap::new(),
                heads: HashMap::new(),
                steps: HashMap::new(),
                constructors: HashMap::new(),
                known_types: HashMap::new(),
                application_hits: 0,
                reduction_hits: 0,
                signature_frames: 0,
                substitution: 0,
                reduction: 0,
                comparison: 0,
                syntax_pairs: 0,
                syntax_hits: 0,
                syntax: HashMap::new(),
                converted: HashMap::new(),
                universes: 0,
                substitution_hits: 0,
                inference_hits: 0,
                expansion: 0,
                expansion_limit: TERM_LIMIT as i64,
                epoch: 0,
                scope: 0,
                operation: -1,
                subject: -1,
                peer: -1,
                retry: -1,
                limit: TERM_LIMIT as i64,
                term_limit: TERM_LIMIT as i64,
                denied_terms: 0,
            },
            levels: cache::empty_levels(),
            accepted: None,
            staged: Accepted::default(),
            charged: Cost::default(),
            instances: HashMap::new(),
            children: Height::default(),
            numerals: HashMap::new(),
            strings: HashMap::new(),
            group_members: HashSet::new(),
            checking_mutual: Vec::new(),
            records: HashMap::new(),
            equality_members: HashSet::new(),
            active: Vec::new(),
            reserved: None,
            edge_owner: None,
            depth: 1,
            trace: None,
            generic_sample: None,
            shared: None,
        }
    }

    fn replay(&mut self, goal: &str, src: &Pending, name: &str) -> Result<Checked<'a>> {
        let target = self.env.theorem(goal)?;
        let root = src.theorem(name)?;
        self.active.push(target.name);
        self.check_identity(target)?;
        let params = self.parameters(target)?;
        ensure!(
            params.len() == root.level_params.len(),
            "target universe arity mismatch"
        );
        let expected = self
            .lower(self.env, target, &params, target.ty)
            .context("target statement")?;
        self.check_decl(src, root, &params, expected, false)
            .with_context(|| format!("{name} at line {}", root.line))?;
        Checked::finish(
            self.env,
            target.name,
            self.instances.keys().map(|(n, _)| *n).collect(),
            self.policy.clone(),
            self.shared
                .as_ref()
                .map(|meter| &meter.edges)
                .or(self.audit.as_ref()),
        )
    }

    fn add(&mut self, term: cpu::Term) -> Result<i64> {
        if self.shared.is_some() {
            if self.terms.len() == self.terms.capacity() {
                self.reserve_terms(1)?;
            }
            self.library_limits(1)?;
            return Ok(cpu::add(&mut self.terms, term));
        }
        ensure!(
            self.terms.len() + self.charged.terms < TERM_LIMIT,
            "proof term limit exceeded"
        );
        Ok(cpu::add(&mut self.terms, term))
    }

    // Intern only ordinary syntax whose children have already been lowered.
    // A rollback may recycle the slot's ID, so compare every field against the
    // current arena. Metadata is derived from these exact children by cpu::add.
    // Constants still visit their dependencies and check their authority.
    fn input_term(&mut self, node: cpu::Term) -> Result<i64> {
        if self.input_slots.is_empty() {
            return self.add(node);
        }
        let hash = (node.a as usize)
            .wrapping_mul(1031)
            .wrapping_add((node.b as usize).wrapping_mul(317))
            .wrapping_add(node.kind as usize * 983);
        let slot = (hash ^ (hash >> 15)) % self.input_slots.len();
        let id = self.input_slots[slot];
        if id != u32::MAX
            && self.terms.get(id as usize).is_some_and(|t| {
                (t.kind, t.a, t.b, t.label) == (node.kind, node.a, node.b, node.label)
            })
        {
            return Ok(i64::from(id));
        }
        let id = self.add(node)?;
        // A wide ID is a cache miss, never a truncated reference.
        self.input_slots[slot] = u32::try_from(id).unwrap_or(u32::MAX);
        Ok(id)
    }

    fn input_binder(
        &mut self,
        src: &Pending,
        lambda: bool,
        domain: i64,
        body: i64,
        name: NameId,
    ) -> Result<i64> {
        let label = if !self.input_slots.is_empty() && std::ptr::eq(self.env, src) {
            self.binder_labels.get(src, name, &mut self.labels)
        } else {
            let label = self.labels.len() as i64;
            self.labels.push(src.display_name(name));
            label
        };
        self.input_term(cpu::binder(lambda, domain, body, label))
    }

    fn truncate_labels(&mut self, len: usize) {
        self.binder_labels.truncate(len);
        self.labels.truncate(len);
    }

    fn parameters(&mut self, d: &Declaration) -> Result<Vec<i64>> {
        (0..d.level_params.len())
            .map(|i| cpu::param(&mut self.levels, i as i64).map_err(anyhow::Error::msg))
            .collect()
    }

    fn level(
        &mut self,
        src: &Pending,
        locals: &HashMap<NameId, i64>,
        seen: &mut HashMap<LevelId, i64>,
        root: LevelId,
    ) -> Result<i64> {
        if let Some(&known) = seen.get(&root) {
            return Ok(known);
        }
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if seen.contains_key(&id) {
                continue;
            }
            let level = match *src.level(id) {
                Level::Zero => 0,
                Level::Param(n) => {
                    let &value = locals
                        .get(&n)
                        .with_context(|| format!("undeclared universe {}", src.display_name(n)))?;
                    seen.insert(id, value);
                    continue;
                }
                Level::Succ(u) => {
                    if !seen.contains_key(&u) {
                        stack.extend([id, u]);
                        continue;
                    }
                    cpu::succ(&mut self.levels, &mut self.work, seen[&u])
                        .map_err(anyhow::Error::msg)?
                }
                Level::Max(u, v) | Level::IMax(u, v) => {
                    if !seen.contains_key(&u) || !seen.contains_key(&v) {
                        stack.extend([id, u, v]);
                        continue;
                    }
                    cpu::maximum(
                        &mut self.levels,
                        &mut self.work,
                        matches!(src.level(id), Level::IMax(..)),
                        seen[&u],
                        seen[&v],
                    )
                    .map_err(anyhow::Error::msg)?
                }
            };
            seen.insert(id, level);
        }
        Ok(seen[&root])
    }

    fn lower(
        &mut self,
        src: &Pending,
        d: &Declaration,
        params: &[i64],
        root: ExprId,
    ) -> Result<i64> {
        self.lower_term(src, d, params, root, None)
    }

    fn lower_term(
        &mut self,
        src: &Pending,
        d: &Declaration,
        params: &[i64],
        root: ExprId,
        recursive: Option<&[(NameId, i64)]>,
    ) -> Result<i64> {
        let locals: HashMap<_, _> = d
            .level_params
            .iter()
            .copied()
            .zip(params.iter().copied())
            .collect();
        ensure!(
            locals.len() == d.level_params.len(),
            "duplicate universe parameter"
        );
        let mut levels = HashMap::new();
        let cache =
            !self.input_slots.is_empty() && !params.is_empty() && std::ptr::eq(self.env, src);
        let plan = self.plans.get(src, root, cache);
        let mut ids = Vec::with_capacity(plan.len());
        for step in plan.iter() {
            let [first, second, third] = step.children;
            if let Some(trace) = &mut self.trace {
                trace
                    .report
                    .declarations
                    .entry(*self.active.last().unwrap())
                    .or_default()
                    .lowered += 1;
            }
            let expr = src.expr(step.id);
            let term = match expr {
                Expr::Str(text) => {
                    ids.push(self.string_literal(text)?);
                    continue;
                }
                Expr::Nat(digits) => {
                    ids.push(self.numeral(digits)?);
                    continue;
                }
                Expr::Sort(u) => cpu::sort(self.level(src, &locals, &mut levels, *u)?),
                Expr::BVar(i) => {
                    cpu::bound((*i).try_into().context("variable index out of range")?)
                }
                Expr::Lam(b) | Expr::Forall(b) => {
                    ids.push(self.input_binder(
                        src,
                        matches!(expr, Expr::Lam(_)),
                        ids[first],
                        ids[second],
                        b.name,
                    )?);
                    continue;
                }
                Expr::App(..) => cpu::app(ids[first], ids[second]),
                Expr::Let { name, .. } => {
                    let binding = self.input_binder(src, true, ids[first], ids[third], *name)?;
                    ids.push(self.add(cpu::let_expr(binding, ids[second]))?);
                    continue;
                }
                Expr::Proj {
                    type_name, index, ..
                } => {
                    let family = self.env.resolve(src, *type_name)?;
                    let g = self
                        .env
                        .group(family)
                        .context("missing projection family")?;
                    if self.shared.is_some() || !self.group_members.contains(&family) {
                        let params = self.parameters(&self.env.declarations[&family])?;
                        self.constant(family, params)?;
                    }
                    ensure!(
                        g.types == [family]
                            && self.projection(family).is_some()
                            && !self.active.contains(&family),
                        "invalid projection family or forbidden elimination from Prop"
                    );
                    ensure!(
                        matches!(self.env.declarations[&g.ctors[0]].kind,
                        Kind::Constructor{num_fields,..} if *index < num_fields),
                        "invalid projection index"
                    );
                    cpu::projection(ids[first], family.0 as i64 + 1, *index as i64)
                }
                Expr::Const(n, us) => {
                    let name = self
                        .env
                        .resolve(src, *n)
                        .with_context(|| src.display_name(*n))?;
                    let args = us
                        .iter()
                        .map(|&u| self.level(src, &locals, &mut levels, u))
                        .collect::<Result<Vec<_>>>()?;
                    // This exception is local to an already validated rule.
                    // Normal declarations still go through the cycle guard.
                    if let Some((_, rec)) = recursive
                        .and_then(|members| members.iter().find(|(member, _)| *member == name))
                    {
                        ensure!(args == params, "recursive call changed universe arguments");
                        if name != d.name && matches!(d.kind, Kind::Recursor { .. }) {
                            self.dependency(name)?;
                        }
                        ids.push(*rec);
                        continue;
                    }
                    let global = self
                        .constant(name, args)
                        .with_context(|| src.display_name(*n))?;
                    ids.push(global);
                    continue;
                }
            };
            ids.push(self.input_term(term)?);
        }
        Ok(*ids.last().unwrap())
    }

    fn retain_prefix(&mut self) {
        if let Some(shared) = &mut self.shared {
            shared.published = (self.terms.len(), self.labels.len());
        }
    }

    // Conservative literal interpretation. No equations for UTF-8 bytes,
    // projections or unequal texts are postulated. Before introducing a
    // rigid value, exhibit a checked inhabitant of the actual carrier.
    // Revisit its dependencies even on a hit (depth and cycle checks).
    fn string_literal(&mut self, text: &str) -> Result<i64> {
        let [string, of_list, nil, character] =
            crate::graph::STRING_SUPPORT.map(|name| self.env.find(name));
        let d = string.context("missing String family")?;
        ensure!(
            matches!(
                d.kind,
                Kind::Inductive {
                    num_params: 0,
                    num_indices: 0,
                    ..
                }
            ) && shape::Shape::Type.matches(self.env, d.ty),
            "invalid String family"
        );
        let ty = self.constant(d.name, vec![])?;
        let of_list = self.constant(of_list.context("missing String.ofList")?.name, vec![])?;
        let nil = self.constant(nil.context("missing List.nil")?.name, vec![0])?;
        let character = self.constant(character.context("missing Char")?.name, vec![])?;
        if self.strings.is_empty() {
            let empty = self.add(cpu::app(nil, character))?;
            let witness = self.add(cpu::app(of_list, empty))?;
            ensure!(
                self.run_cpu(cpu::Request::Check(ty, witness, false, -1))?,
                "invalid string literal carrier"
            );
        }
        if let Some(&id) = self.strings.get(text) {
            return Ok(id);
        }
        let id = self.add(cpu::global(ty, -1))?;
        self.strings.insert(text.into(), id);
        self.retain_prefix();
        Ok(id)
    }

    fn numeral(&mut self, digits: &str) -> Result<i64> {
        ensure!(
            digits.len() <= TERM_LIMIT,
            "natural literal digit limit exceeded"
        );
        // Both the importer and the in-memory builder check decimal syntax.
        let key = digits.trim_start_matches('0');
        let key = if key.is_empty() { "0" } else { key };
        let nat = self.env.find("Nat").context("missing Nat family")?.name;
        let zero = self.env.find("Nat.zero").context("missing Nat.zero")?.name;
        let succ = self.env.find("Nat.succ").context("missing Nat.succ")?.name;
        if self.numerals.is_empty() {
            let (group, schema) = self.env.checked_group(nat)?;
            ensure!(
                matches!(schema, Schema::Unary)
                    && group.types == [nat]
                    && group.ctors == [zero, succ]
                    && matches!(
                        self.env.declarations[&zero].kind,
                        Kind::Constructor { num_fields: 0, .. }
                    )
                    && self
                        .env
                        .find("Nat.rec")
                        .is_some_and(|d| group.recs == [d.name]),
                "invalid Nat family for literal"
            );
        }
        // Expose constructors for small literals so a recursor can reduce.
        // Bound expansion independently of the size of the input numeral.
        let term = if let Ok(n) = key.parse::<u8>() {
            let mut value = self.constant(zero, vec![])?;
            let step = self.constant(succ, vec![])?;
            if let Some(&term) = self.numerals.get(key) {
                return Ok(term);
            }
            for _ in 0..n {
                value = self.add(cpu::app(step, value))?;
            }
            value
        } else if self.shared.is_none() {
            // Preserve the per-root reference semantics and its transitive
            // charges. Only shared admission enables large literal reduction.
            let ty = self.constant(nat, vec![])?;
            if let Some(&term) = self.numerals.get(key) {
                return Ok(term);
            }
            self.add(cpu::global(ty, -1))?
        } else {
            let zero = self.constant(zero, vec![])?;
            let step = self.constant(succ, vec![])?;
            if let Some(&term) = self.numerals.get(key) {
                return Ok(term);
            }
            // Each decimal chunk fits in a binary limb. Convert in a
            // private buffer before publishing the canonical digit chain.
            let mut limbs = Vec::<i64>::new();
            let radix = cpu::limb_radix();
            for chunk in key.as_bytes().rchunks(9).rev() {
                let mut carry = chunk
                    .iter()
                    .fold(0_i64, |n, &c| n * 10 + i64::from(c - b'0'));
                self.charge_decimal(limbs.len())?;
                for limb in &mut limbs {
                    // Both the chunk and the carry stay below 10^9.
                    let value = *limb * 1_000_000_000 + carry;
                    *limb = value % radix;
                    carry = value / radix;
                }
                if carry != 0 {
                    limbs.push(carry);
                }
            }
            let mut tail = -1;
            for digit in limbs.into_iter().rev() {
                tail = self.add(cpu::limb(digit, tail))?;
            }
            self.add(cpu::literal(zero, step, tail))?
        };
        self.numerals.insert(key.into(), term);
        self.retain_prefix();
        Ok(term)
    }

    fn depth_limit(&self) -> usize {
        self.shared.as_ref().map_or(DEPTH_LIMIT, |l| l.budget.depth)
    }

    fn include_child(&mut self, name: NameId, height: Height) {
        if height.len + 1 > self.children.len {
            self.children = Height {
                len: height.len + 1,
                path: self
                    .shared
                    .as_ref()
                    .map(|_| std::sync::Arc::new(Hop(name, height.path))),
            };
        }
    }

    fn with_owner<T>(&mut self, name: NameId, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let prior = self.edge_owner.replace((self.active.len(), name));
        let result = f(self);
        self.edge_owner = prior;
        result
    }

    fn dependency(&mut self, name: NameId) -> Result<()> {
        let caller = self
            .edge_owner
            .filter(|(depth, _)| *depth == self.active.len())
            .map(|(_, owner)| owner)
            .or_else(|| self.active.last().copied());
        if let Some(caller) = caller {
            if let Some(shared) = &mut self.shared {
                shared.visit(1)?;
                shared.edges.entry(caller).or_default().insert(name);
            } else if let Some(edges) = &mut self.audit {
                edges.entry(caller).or_default().insert(name);
            }
        }
        Ok(())
    }

    fn constant(&mut self, name: NameId, args: Vec<i64>) -> Result<i64> {
        ensure!(self.reserved != Some(name), "cyclic proof dependency");
        if !self.checking_mutual.is_empty()
            && let Some(group) = self.env.group(name)
        {
            ensure!(
                !self.checking_mutual.contains(&group.types[0]),
                "nonpositive or hidden mutual occurrence"
            );
        }
        self.dependency(name)?;
        let d = self
            .env
            .declaration(name)
            .context("missing target dependency")?;
        ensure!(d.level_params.len() == args.len(), "wrong universe arity");
        self.depth = self.depth.max(self.active.len() + 1);
        if self.active.len() == 1
            && let Some(trace) = &mut self.trace
        {
            trace.report.direct.insert(name);
        }
        if self.active.len() >= self.depth_limit() {
            if self.shared.is_some() {
                self.active.push(name);
            }
            bail!("proof dependency depth limit exceeded");
        }
        ensure!(!self.active.contains(&name), "cyclic proof dependency");
        self.switch(name);
        self.active.push(name);
        self.check_identity(d)?;
        // Check the universally quantified declaration before its instance.
        // An invalid polymorphic body may happen to type check at one level.
        let generic = if let Some(shared) = &mut self.shared
            && let Some(slot) = shared.parameters.get_mut(args.len())
            && !slot.is_empty()
        {
            shared.parameter_capacity -= slot.capacity();
            std::mem::take(slot)
        } else {
            self.parameters(d)?
        };
        let same = args == generic;
        let general = self.instance(d, generic, false)?;
        let id = if same {
            general
        } else if self.shared.is_some() && self.active.len() == MAX_ACTIVE / 2 + 1 {
            // If a fresh child crosses the native stack bound, schedule
            // the middle of this path instead of just its last leaf. This
            // gives siblings room to finish in the same checked instance.
            let checkpoint = (name, args.clone());
            self.instance(d, args, true).inspect_err(|_| {
                if let Some(meter) = &mut self.shared
                    && meter.deferred.is_some()
                {
                    meter.deferred = Some(checkpoint);
                }
            })?
        } else {
            self.instance(d, args, true)?
        };
        self.active.pop();
        if let Some(&parent) = self.active.last() {
            self.switch(parent);
        }
        Ok(id)
    }

    fn instance(&mut self, d: &Declaration, args: Vec<i64>, specialized: bool) -> Result<i64> {
        let key = (d.name, args);
        if let Some((id, height)) = self.instances.get(&key).cloned() {
            if let Some(shared) = &mut self.shared {
                shared.usage.instance_hits += 1;
                // A miss consumes its key. A hit can return the generic
                // argument vector to the next lookup of the same arity.
                if !specialized
                    && !self.input_slots.is_empty()
                    && let Some(slot) = shared.parameters.get_mut(key.1.len())
                {
                    debug_assert!(slot.is_empty());
                    shared.parameter_capacity += key.1.capacity();
                    *slot = key.1;
                }
            }
            if let Some(trace) = &mut self.trace {
                trace
                    .report
                    .declarations
                    .entry(d.name)
                    .or_default()
                    .instance_hits += 1;
            }
            self.depth = self.depth.max(self.active.len() + height.len);
            if self.active.len() + height.len > self.depth_limit() {
                if let Some(meter) = &mut self.shared {
                    let mut link = height.path.as_deref();
                    while let Some(Hop(n, rest)) = link {
                        meter.cached_tail.push(*n);
                        link = rest.as_deref();
                    }
                    debug_assert_eq!(meter.cached_tail.len(), height.len);
                }
                bail!("proof dependency depth limit exceeded");
            }
            self.include_child(d.name, height);
            return Ok(id);
        }
        let unit = if let Some(shared) = &mut self.shared {
            // The scheduler and cached tails use explicit stacks. A fresh
            // specialization can still recurse through lower_term. Keep its
            // native stack bound independent of the logical path budget.
            if self.active.len() > MAX_ACTIVE {
                if specialized {
                    shared.deferred = Some(key);
                }
                return shared.refuse("active declarations", self.active.len(), MAX_ACTIVE, false);
            }
            shared.reserve()?;
            // Members of the generic group share their enclosing budget.
            let same_group = self.env.group(d.name).is_some_and(|group| {
                self.active
                    .first()
                    .is_some_and(|n| group.members().any(|m| m == n))
            });
            (self.active.len() > 1 && !same_group).then(|| self.begin_unit())
        } else {
            None
        };
        let siblings = std::mem::take(&mut self.children);
        let parent = self
            .trace
            .as_mut()
            .map(|t| std::mem::replace(&mut t.instance, key.1.clone()));
        let id = match &d.kind {
            Kind::Axiom { is_unsafe: false } if self.standard.contains(&d.name) => {
                self.standard_axiom(d, &key.1)?
            }
            Kind::Axiom { is_unsafe: false } if self.policy.grants.is_some() => {
                self.custom_axiom(d, &key.1)?
            }
            Kind::Quotient(kind) => self.quotient(d, &key.1, kind)?,
            Kind::Inductive { .. } | Kind::Constructor { .. } | Kind::Recursor { .. } => {
                self.inductive(d, &key.1)?
            }
            _ => {
                let (ty, body) = self.check_decl(self.env, d, &key.1, -1, specialized)?;
                let global = self.natural_operation(d, ty, body)?;
                self.add(global)?
            }
        };
        if self.shared.is_some() {
            self.library_limits(0)?;
            self.shared.as_mut().unwrap().inserted.push(key.clone());
            if let Some(unit) = unit {
                self.end_unit(unit);
            }
        }
        if let Some(parent) = parent {
            self.trace.as_mut().unwrap().instance = parent;
        }
        let height = std::mem::replace(&mut self.children, siblings);
        self.instances.insert(key, (id, height.clone()));
        self.retain_prefix();
        self.include_child(d.name, height);
        Ok(id)
    }

    // Called only after all heads and rules of the group have passed.
    // Siblings share the group's height and are rolled back together.
    fn publish_peer(&mut self, name: NameId, args: &[i64], slot: i64) -> Result<()> {
        let key = (name, args.to_vec());
        ensure!(
            !self.instances.contains_key(&key),
            "duplicate group instance"
        );
        if let Some(shared) = &mut self.shared {
            shared.reserve()?;
            shared.inserted.push(key.clone());
        }
        self.instances.insert(key, (slot, self.children.clone()));
        self.retain_prefix();
        Ok(())
    }

    fn inductive(&mut self, d: &Declaration, args: &[i64]) -> Result<i64> {
        if !self.group_members.contains(&d.name) {
            let (group, schema) =
                if let Some(&schema) = self.accepted.and_then(|a| a.groups.get(&d.name)) {
                    let group = self.env.group(d.name).context("missing group")?;
                    (group, schema)
                } else {
                    let (group, schema) = self.env.checked_group(d.name)?;
                    self.staged
                        .groups
                        .extend(group.members().map(|&n| (n, schema)));
                    (group, schema)
                };
            let members = group.types.iter().chain(&group.ctors).chain(&group.recs);
            if matches!(schema, Schema::Equality) {
                self.equality_members.extend(&group.types);
            }
            if let Schema::Structure(kind) = schema {
                self.records.insert(group.types[0], kind);
            }
            self.group_members.extend(members);
        }
        if matches!(d.kind, Kind::Inductive { .. })
            && let Some(group) = self.env.group(d.name)
            && group.types.len() > 1
        {
            self.checking_mutual.push(group.types[0]);
            let result = self.mutual_type(group, d.name, args);
            self.checking_mutual.pop();
            return result;
        }
        let ty = self.lower(self.env, d, args, d.ty)?;
        match &d.kind {
            Kind::Inductive { .. } => {
                if let Some(&schema) = self.records.get(&d.name)
                    && let Some(record) = self.check_constructors(d, args, schema, ty)?
                {
                    return Ok(record);
                }
            }
            Kind::Constructor {
                induct, num_params, ..
            } if let Some(projection) = self.projection(*induct) => {
                if projection == structure::Projection::ProofFields {
                    // Projection eligibility is local to these levels. The
                    // family in the result type has already been checked.
                    let family = self.instances.get(&(*induct, args.to_vec()));
                    if !family.is_some_and(|(id, _)| {
                        self.terms[*id as usize].label == induct.0 as i64 + 1
                    }) {
                        return self.add(cpu::global(ty, -1));
                    }
                }
                return self.add(cpu::record_ctor(
                    ty,
                    induct.0 as i64 + 1,
                    *num_params as i64,
                    projection == structure::Projection::Recursive,
                ));
            }
            _ => {}
        }
        let id = self.add(cpu::global(ty, -1))?;
        if matches!(d.kind, Kind::Recursor { .. }) {
            let group = self.env.group(d.name).context("missing recursor family")?;
            // Allocate mutually recursive heads together. Only the exact
            // calls in validated computation rules can see these slots.
            let mut members = vec![(d.name, id)];
            for &name in &group.recs {
                if name == d.name {
                    continue;
                }
                let other = &self.env.declarations[&name];
                self.check_identity(other)?;
                let ty = self.with_owner(name, |s| s.lower(s.env, other, args, other.ty))?;
                members.push((name, self.add(cpu::global(ty, -1))?));
            }
            for &(name, slot) in &members {
                let rec = &self.env.declarations[&name];
                let Kind::Recursor {
                    num_params,
                    num_motives,
                    num_minors,
                    num_indices,
                    rules,
                    ..
                } = &rec.kind
                else {
                    unreachable!()
                };
                let prefix = num_params + num_motives + num_minors;
                let auxiliary = if group.recs.len() > 1
                    && let Some(rule) = rules.first()
                    && !group.ctors.contains(&rule.ctor)
                {
                    Some(self.nested_arguments(group.types[0], rule.ctor, &args[1..])?)
                } else {
                    None
                };
                let skip = auxiliary.as_ref().map_or(*num_params, |(n, _)| *n);
                let info = self.add(if self.equality_members.contains(&group.types[0]) {
                    cpu::equality_info()
                } else if self.projection(group.types[0]) == Some(structure::Projection::Record) {
                    ensure!(
                        rules.len() == 1 && *num_indices == 0,
                        "invalid record recursor"
                    );
                    cpu::record_info(
                        prefix as i64,
                        *num_params as i64,
                        rules[0].num_fields as i64,
                    )
                } else {
                    cpu::rec_info(prefix as i64, *num_indices as i64, skip as i64)
                })?;
                let mut head = -1;
                for rule in rules.iter().rev() {
                    let arity = self.env.declarations[&rule.ctor].level_params.len();
                    let levels = if let Some((_, us)) = &auxiliary {
                        us.clone()
                    } else {
                        args[args.len() - arity..].to_vec()
                    };
                    let (ctor, rhs) = self.with_owner(name, |s| {
                        let ctor = s.constant(rule.ctor, levels)?;
                        let rhs = s.lower_term(s.env, rec, args, rule.rhs, Some(&members))?;
                        Ok((ctor, rhs))
                    })?;
                    head = self.add(cpu::rec_rule(ctor, rhs, head))?;
                }
                let ty = self.terms[slot as usize].a;
                self.terms[slot as usize] = cpu::recursor(ty, info, head);
            }
            for &(name, slot) in &members[1..] {
                self.publish_peer(name, args, slot)?;
            }
        }
        Ok(id)
    }

    fn check_decl(
        &mut self,
        src: &Pending,
        d: &Declaration,
        args: &[i64],
        expected: i64,
        specialized: bool,
    ) -> Result<(i64, i64)> {
        let (value, transparent, theorem) = match d.kind {
            Kind::Theorem { value, .. } => (value, false, true),
            Kind::Definition {
                value,
                safety: Safety::Safe,
                ..
            } => (value, true, false),
            Kind::Opaque {
                value,
                is_unsafe: false,
                ..
            } => (value, false, false),
            Kind::Axiom { .. } if !self.standard.is_empty() => {
                bail!("axiom forbidden by compatibility policy")
            }
            Kind::Axiom { .. } => bail!("axiom forbidden by empty policy"),
            _ => bail!("unsupported or unsafe declaration in CPU kernel"),
        };
        let sample = specialized && theorem && self.generic_sample.is_some();
        let start_time = sample.then(|| self.trace.as_ref().unwrap().stamp(self.counts().terms));
        let ty = self.lower(src, d, args, d.ty)?;
        let type_time = sample.then(|| self.trace.as_ref().unwrap().stamp(self.counts().terms));
        let start = (self.terms.len(), self.labels.len());
        let body = self.lower(src, d, args, value)?;
        let key = (d.name, args.to_owned());
        // Replay, inspection and conversion never receive a success cache.
        if let Some(cost) = self.accepted.and_then(|a| a.calls.get(&key)) {
            self.charged = self.charged + *cost;
            if let Some(trace) = &mut self.trace {
                trace
                    .report
                    .declarations
                    .entry(d.name)
                    .or_default()
                    .cache_hits += 1;
            }
        } else {
            if let Some(trace) = &mut self.trace {
                trace.report.declarations.entry(d.name).or_default().calls += 1;
            }
            let before = self.cost();
            let body_time = sample.then(|| self.trace.as_ref().unwrap().stamp(before.terms));
            let valid = self.run_cpu(cpu::Request::Check(ty, body, theorem, expected));
            if specialized && self.trace.is_some() {
                let after = self.counts();
                let frames = after.frames - before.frames;
                let trace = self.trace.as_mut().unwrap();
                let row = trace.report.declarations.entry(d.name).or_default();
                row.specialized_calls += 1;
                row.specialized_frames += frames;
                if transparent
                    && matches!(valid, Ok(true))
                    && let Some(sample) = &mut self.generic_sample
                {
                    sample.record_definition(frames, self.work.signature_frames as usize);
                }
                if let (Some(start), Some(ty), Some(body), Ok(true)) =
                    (start_time, type_time, body_time, &valid)
                {
                    self.generic_sample.as_mut().unwrap().record(
                        &key,
                        frames,
                        self.work.signature_frames as usize,
                        [start, ty, body, trace.stamp(after.terms)],
                    );
                }
            }
            ensure!(valid?, "kernel rejected declaration");
            if self.accepted.is_some() {
                self.staged.calls.insert(key, self.cost() - before);
            }
        }
        self.check_limits()?;
        // An opaque proof cannot be unfolded. Keep the signature and the
        // prefix needed by any child instance or literal installed during
        // lowering. Later applications and binders are private to the body.
        // Retiring their storage leaves every executed term charged.
        if !transparent && let Some(meter) = &mut self.shared {
            let terms = start.0.max(meter.published.0);
            let labels = start.1.max(meter.published.1);
            meter.retired.terms += self.terms.len() - terms;
            self.terms.truncate(terms);
            self.truncate_labels(labels);
        }
        Ok((ty, if transparent { body } else { -1 }))
    }

    fn check_limits(&mut self) -> Result<()> {
        if self.shared.is_some() {
            return self.library_limits(0);
        }
        ensure!(
            self.terms.len() + self.charged.terms <= TERM_LIMIT,
            "proof term limit exceeded"
        );
        ensure!(
            self.work.frames.len() + self.charged.frames <= TERM_LIMIT,
            "proof work limit exceeded"
        );
        Ok(())
    }
}
