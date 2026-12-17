//! Dependency-first admission to one private arena. The graph supplies an
//! order, never evidence. Session::constant still checks every actual use,
//! including generic and specialized declarations and the full tail depth.
use super::*;
use std::sync::Arc;

struct Failure {
    cause: String,
    path: Vec<NameId>,
    tail: Vec<NameId>,
    limit: Option<Limit>,
}

// A scheduler node represents a whole group. Preserve the actual member
// on each side of the edge as well as the group used for deduplication.
#[derive(Clone, Copy)]
struct Edge {
    caller: NameId,
    callee: NameId,
}

struct Task {
    name: NameId,
    entered: Option<Edge>,
    pending: Vec<Edge>,
}

/// An incremental request is bound to the borrowed input and a fixed
/// policy. Only closed globals are addressable across tasks. There is no
/// constructor from a report, digest, candidate proof or external arena.
pub struct Library<'a> {
    pub(super) session: Session<'a, 'a>,
    ready: HashMap<NameId, usize>,
    // Store one link per blocked node, not a copy of every suffix.
    blocked: HashMap<NameId, (Option<Edge>, Arc<Failure>)>,
    edges: HashMap<NameId, HashSet<NameId>>,
    nat: Option<NameId>,
    last_path: Vec<NameId>,
    cached: usize,
    last_limit: Option<Limit>,
}

impl Pending {
    pub fn library(&self, budget: LibraryBudget) -> Library<'_> {
        self.library_with_policy(budget, AxiomPolicy::AirrStrict)
    }

    pub fn library_with_policy(
        &self,
        budget: LibraryBudget,
        policy: impl Into<Authority>,
    ) -> Library<'_> {
        let mut session = Session::new(self);
        session.work.shared = true;
        session.work.expansion_limit = budget.expansion as i64;
        // Optional direct slots. Each holds a request stamp and an arena ID.
        // On tight memory budgets use the same exact maps as for collisions.
        if budget.arena_bytes >= LibraryBudget::default().arena_bytes {
            session.work.recent = vec![0; 2 * 32768];
            // Share lowered syntax across universe instances. Compact
            // hints give twice as many slots in the same 2 MiB.
            session.input_slots = vec![u32::MAX; 1 << 19];
        }
        session.shared = Some(Box::new(budget::Ledger::new(budget)));
        session.authorize(policy.into());
        Library {
            session,
            ready: HashMap::new(),
            blocked: HashMap::new(),
            edges: HashMap::new(),
            nat: self.find("Nat").map(|d| d.name),
            last_path: vec![],
            cached: 0,
            last_limit: None,
        }
    }

    fn unit(&self, name: NameId) -> NameId {
        self.group(name).map_or(name, |g| g.types[0])
    }
}

impl<'a> Library<'a> {
    pub(super) fn into_goal_session(self) -> Session<'a, 'a> {
        let mut s = self.session;
        s.shared.as_mut().unwrap().edges = self.edges;
        s.active.clear();
        s.children = Height::default();
        s.work.expansion = 0;
        s.begin_unit();
        s
    }

    pub fn budget(&self) -> LibraryBudget {
        self.session.shared.as_ref().unwrap().budget
    }

    pub fn usage(&self) -> LibraryUsage {
        let s = &self.session;
        let mut usage = s.shared.as_ref().unwrap().usage;
        usage.executed = s.cost();
        usage.retained_terms = s.terms.len();
        usage.term_capacity = s.terms.capacity();
        usage.universe_nodes = s.levels.nodes.len();
        usage.committed = s.instances.len();
        usage
    }

    pub fn last_limit(&self) -> Option<Limit> {
        self.last_limit
    }

    /// Observed depth of the latest request, including cached tails.
    /// A failed request may have visited only part of its dependency graph.
    pub fn last_depth(&self) -> usize {
        self.last_limit
            .filter(|l| l.resource == "depth")
            .map_or(self.session.depth, |l| l.used)
    }

    /// Only exhaustion of the library ledger prevents checking another
    /// declaration. A rejected local instance does not poison other roots.
    pub fn exhausted(&self) -> Option<Limit> {
        self.session.shared.as_ref().unwrap().exhausted
    }
    pub fn last_path(&self) -> &[NameId] {
        &self.last_path
    }

    /// The scheduling prefix precedes the failed admission. The last
    /// active declaration remains the blocker even if its tail is cached.
    pub fn last_active_path(&self) -> &[NameId] {
        &self.last_path[..self.last_path.len() - self.cached]
    }
    pub fn last_cached_tail(&self) -> &[NameId] {
        &self.last_path[self.last_path.len() - self.cached..]
    }

    pub fn checked_instances(&self, name: &str) -> usize {
        self.session.env.find(name).map_or(0, |d| {
            self.session
                .instances
                .keys()
                .filter(|(n, _)| *n == d.name)
                .count()
        })
    }

    pub fn check_named(&mut self, name: &str, theorem_only: bool) -> Result<Checked<'a>> {
        let env = self.session.env;
        let d = env.named_root(name, theorem_only)?;
        self.check(d.name)
            .map_err(|e| env.refusal(self.last_path(), self.cached, self.last_limit, e))
    }

    pub fn check(&mut self, root: NameId) -> Result<Checked<'a>> {
        self.last_path.clear();
        self.cached = 0;
        self.last_limit = None;
        // The constructor is infallible. Reject invalid programmatic limits
        // before any work or cache lookup, never silently clamp them.
        self.budget().validate()?;
        self.session.depth = 1;
        let env = self.session.env;
        let d = env.declaration(root).context("unknown declaration")?;
        let result = self.request(root);
        if result.is_err() {
            if self.last_path.first() != Some(&root) {
                self.last_path.insert(0, root);
            }
            // Replaying the failure path itself can exhaust the visit
            // budget after part of the path has already been recorded.
            self.last_limit = self
                .last_limit
                .or(self.session.shared.as_ref().unwrap().limit);
        }
        result.with_context(|| format!("{} at line {}", env.display_name(root), d.line))
    }

    /// The profile counts new work for this request, not the historical cost
    /// of an already admitted dependency.
    pub fn profile(&mut self, root: NameId, report: &mut Profile) -> Result<Checked<'a>> {
        let before = self.session.levels.nodes.len();
        self.session.start_trace(root);
        let result = self.check(root);
        self.session.switch(root);
        *report = self.session.trace.take().unwrap().report;
        report.direct = self.edges.get(&root).cloned().unwrap_or_default();
        report.limit = self.last_limit;
        report.path.clone_from(&self.last_path);
        report.level_nodes = self.session.levels.nodes.len() - before;
        report.arena_bytes = self.session.arena_bytes();
        report.depth = self.last_depth();
        result
    }

    fn request(&mut self, root: NameId) -> Result<Checked<'a>> {
        let env = self.session.env;
        let meter = self.session.shared.as_mut().unwrap();
        if let Some(limit) = meter.exhausted {
            self.last_limit = Some(limit);
            bail!("{} limit exceeded", limit.resource);
        }
        meter.limit = None;
        meter.visit(1)?;
        let unit = env.unit(root);
        let mut dependencies = HashSet::new();
        if let Some(depth) = self.ready.get(&unit) {
            self.session.depth = *depth;
            Self::collect(&self.edges, meter, root, &mut dependencies)?;
        } else {
            self.schedule(unit, root, &mut dependencies)?;
        }
        Checked::finish(
            env,
            root,
            dependencies,
            self.session.policy.clone(),
            Some(&self.edges),
        )
    }

    fn collect(
        edges: &HashMap<NameId, HashSet<NameId>>,
        meter: &mut budget::Ledger,
        root: NameId,
        dependencies: &mut HashSet<NameId>,
    ) -> Result<()> {
        // Only actual references count towards Checked::dependencies. In
        // particular a group signature does not make all its users depend
        // on its recursor. No unrelated prior root enters this traversal.
        let mut stack = vec![root];
        while let Some(n) = stack.pop() {
            if !dependencies.insert(n) {
                continue;
            }
            if let Some(deps) = edges.get(&n) {
                meter.visit(deps.len())?;
                stack.extend(deps);
            }
            if let Some(deps) = meter.edges.get(&n) {
                let count = deps.len();
                stack.extend(deps);
                meter.visit(count)?;
            }
        }
        dependencies.remove(&root);
        Ok(())
    }

    fn task(&mut self, name: NameId, entered: Option<Edge>) -> Result<Task> {
        let env = self.session.env;
        let members = env
            .group(name)
            .map_or_else(|| vec![name], |g| g.members().copied().collect());
        let mut pending = vec![];
        let mut seen = HashSet::new();
        for n in members {
            let d = env.declaration(n).context("missing target dependency")?;
            let mut deps = env.direct_edges(d, self.nat);
            if matches!(d.kind, Kind::Quotient(crate::QuotKind::Lift)) {
                deps.extend(env.find("Quot.mk").map(|d| d.name));
            }
            self.session
                .shared
                .as_mut()
                .unwrap()
                .visit(1 + deps.len())?;
            for dep in deps {
                let key = env.unit(dep);
                if key == name && env.group(name).is_some() {
                    continue;
                }
                if seen.insert(key) {
                    pending.push(Edge {
                        caller: n,
                        callee: dep,
                    });
                }
            }
        }
        pending.reverse();
        Ok(Task {
            name,
            entered,
            pending,
        })
    }

    fn schedule(
        &mut self,
        root: NameId,
        requested: NameId,
        dependencies: &mut HashSet<NameId>,
    ) -> Result<()> {
        if self.blocked.contains_key(&root) {
            return self.rejection(root);
        }
        let mut stack = vec![self.task(root, None)?];
        let mut active = HashSet::from([root]);
        while let Some(task) = stack.last_mut() {
            let name = task.name;
            if let Some(edge) = task.pending.pop() {
                let next = self.session.env.unit(edge.callee);
                if self.ready.contains_key(&next) {
                    continue;
                }
                if let Some((_, failure)) = self.blocked.get(&next) {
                    self.block(&stack, Some(edge), failure.clone());
                    return self.rejection(root);
                }
                if !active.insert(next) {
                    self.block(
                        &stack,
                        None,
                        Arc::new(Failure {
                            cause: "cyclic proof dependency".into(),
                            path: vec![edge.caller, edge.callee],
                            tail: vec![],
                            limit: None,
                        }),
                    );
                    return self.rejection(root);
                }
                stack.push(self.task(next, Some(edge))?);
            } else {
                if let Err(failure) =
                    self.admit(name, (name == root).then_some(requested), dependencies)
                {
                    self.block(&stack, None, Arc::new(failure));
                    return self.rejection(root);
                }
                self.ready.insert(name, self.session.depth);
                active.remove(&name);
                stack.pop();
            }
        }
        Ok(())
    }

    fn block(&mut self, stack: &[Task], mut next: Option<Edge>, failure: Arc<Failure>) {
        for task in stack.iter().rev() {
            self.blocked.insert(task.name, (next, failure.clone()));
            next = task.entered;
        }
    }

    fn rejection(&mut self, mut id: NameId) -> Result<()> {
        loop {
            let (next, failure) = &self.blocked[&id];
            self.last_path.push(id);
            if let Some(edge) = *next {
                self.session.shared.as_mut().unwrap().visit(1)?;
                if edge.caller != id {
                    self.last_path.push(edge.caller);
                }
                id = self.session.env.unit(edge.callee);
                if edge.callee != id {
                    self.last_path.push(edge.callee);
                }
            } else {
                self.last_path
                    .extend(failure.path.iter().copied().skip_while(|n| *n == id));
                self.cached = failure.tail.len();
                self.last_path.extend_from_slice(&failure.tail);
                self.last_limit = failure.limit;
                bail!("{}", failure.cause);
            }
        }
    }

    fn admit(
        &mut self,
        name: NameId,
        requested: Option<NameId>,
        dependencies: &mut HashSet<NameId>,
    ) -> Result<(), Failure> {
        // A specialization can cross the native stack bound even after
        // every generic dependency was scheduled bottom-up. Unwind first,
        // then check the missing instance independently and replay its
        // caller. The regular constant lookup charges the full cached tail.
        let mut pending = Vec::<(Instance, usize)>::new();
        let mut prefix = Vec::new();
        loop {
            let result = match pending.last() {
                Some(((n, args), _)) => self.attempt(*n, Some(args), None, dependencies),
                None => self.attempt(name, None, requested, dependencies),
            };
            match result {
                Ok(()) => match pending.pop() {
                    None => return Ok(()),
                    Some((_, start)) => prefix.truncate(start),
                },
                Err(mut failure) => {
                    let meter = self.session.shared.as_mut().unwrap();
                    if let Some(key) = meter.deferred.take()
                        && let Some(split) = failure.path.iter().position(|&n| n == key.0)
                        && split > 0
                        && self.ready.contains_key(&self.session.env.unit(key.0))
                        && !self.session.instances.contains_key(&key)
                        && !prefix.contains(&key.0)
                        && prefix.len() + failure.path.len() <= meter.budget.depth
                    {
                        pending.push((key, prefix.len()));
                        prefix.extend_from_slice(&failure.path[..split]);
                        meter.limit = None;
                        continue;
                    }
                    prefix.append(&mut failure.path);
                    failure.path = prefix;
                    return Err(failure);
                }
            }
        }
    }

    fn attempt(
        &mut self,
        name: NameId,
        args: Option<&[i64]>,
        requested: Option<NameId>,
        dependencies: &mut HashSet<NameId>,
    ) -> Result<(), Failure> {
        let s = &mut self.session;
        let env = s.env;
        let terms = s.terms.len();
        let labels = s.labels.len();
        let sample_mark = s.generic_sample.as_ref().map(|sample| sample.checkpoint());
        s.active.clear();
        s.depth = 1;
        s.children = Height::default();
        s.shared.as_mut().unwrap().cached_tail.clear();
        s.work.expansion = 0;
        s.begin_unit();
        s.switch(name);
        let group = env.group(name);
        let result = (|| -> Result<()> {
            let mut check = |n| {
                let d = &env.declarations[&n];
                let params = s.parameters(d)?;
                s.constant(n, params)?;
                s.check_limits()
            };
            if let Some(args) = args {
                s.constant(name, args.to_vec())?;
                s.check_limits()?;
            } else if let Some(g) = group {
                for &n in g.members() {
                    check(n)?;
                }
            } else {
                check(name)?;
            }
            // Even the final traversal is metered before publishing this unit.
            if let Some(root) = requested {
                Self::collect(&self.edges, s.shared.as_mut().unwrap(), root, dependencies)?;
            }
            Ok(())
        })();
        if let Err(e) = result {
            if s.work.expansion == 0 && e.root_cause().to_string() == "proof work limit exceeded" {
                // Unlike the main CPU loop, level normalization checks >=
                // before push. Never turn exact exhaustion into a local miss.
                let _ = s.library_attempt(0, 1);
            }
            let limit = s
                .shared
                .as_ref()
                .unwrap()
                .limit
                .or_else(|| s.diagnostic(&e));
            if let (Some(mark), Some(sample)) = (sample_mark, &mut s.generic_sample) {
                sample.rollback(mark);
            }
            s.truncate_labels(labels);
            let meter = s.shared.as_mut().unwrap();
            for key in meter.inserted.drain(..) {
                s.instances.remove(&key);
            }
            meter.edges.clear();
            meter.retired.terms += s.terms.len() - terms;
            s.terms.truncate(terms);
            meter.published = (terms, labels);
            s.numerals.retain(|_, slot| *slot < terms as i64);
            s.strings.retain(|_, slot| *slot < terms as i64);
            for (n, _) in s.staged.groups.drain() {
                s.group_members.remove(&n);
                s.equality_members.remove(&n);
                s.records.remove(&n);
            }
            return Err(Failure {
                cause: e.root_cause().to_string(),
                path: s.active.clone(),
                tail: std::mem::take(&mut meter.cached_tail),
                limit,
            });
        }
        let meter = s.shared.as_mut().unwrap();
        meter.inserted.clear();
        s.staged.groups.clear();
        for (n, deps) in meter.edges.drain() {
            self.edges.entry(n).or_default().extend(deps);
        }
        Ok(())
    }
}
