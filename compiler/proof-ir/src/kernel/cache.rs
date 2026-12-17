//! Reuse only a successful kernel call. Re-lower each root in a fresh arena:
//! this visits every edge (including opaque bodies), rechecks the depth and
//! cycle guards, and collects only this root's dependencies. No term indices,
//! locals or failed checks escape the arena.
use super::*;

pub(super) type Instance = (NameId, Vec<i64>);

#[derive(Default)]
pub(super) struct Accepted {
    pub calls: HashMap<Instance, Cost>,
    pub groups: HashMap<NameId, Schema>,
}

/// Tied to one immutable environment and one immutable axiom policy.
/// Universe arguments are interned in this checker alone. Never serialized.
pub struct Checker<'a> {
    policy: Authority,
    env: &'a Pending,
    levels: cpu::Levels,
    accepted: Accepted,
    // Keep allocation capacity between roots. No term, frame or memo
    // entry from a previous arena may be observable by the next one.
    spare: Option<(Vec<cpu::Term>, cpu::Work)>,
    last_limit: Option<Limit>,
}

impl Pending {
    pub fn checker(&self) -> Checker<'_> {
        self.checker_with_policy(AxiomPolicy::AirrStrict)
    }
    pub fn checker_with_policy(&self, policy: impl Into<Authority>) -> Checker<'_> {
        Checker {
            policy: policy.into(),
            env: self,
            levels: empty_levels(),
            accepted: Accepted::default(),
            spare: None,
            last_limit: None,
        }
    }
}

pub(super) fn empty_levels() -> cpu::Levels {
    cpu::Levels {
        nodes: vec![cpu::zero()],
        ids: HashMap::new(),
        guards: HashMap::new(),
        guard_args: HashMap::new(),
    }
}

impl<'a> Checker<'a> {
    pub fn last_limit(&self) -> Option<Limit> {
        self.last_limit
    }

    /// Run the ordinary checker, preserving diagnostics even on failure.
    pub fn profile(&mut self, id: NameId, report: &mut Profile) -> Result<Checked<'a>> {
        *report = Profile::default();
        let d = self.env.declaration(id).context("unknown declaration")?;
        ensure!(
            matches!(
                d.kind,
                Kind::Theorem { .. } | Kind::Definition { .. } | Kind::Inductive { .. }
            ),
            "expected theorem, definition or inductive"
        );
        self.run_inner(&self.env.display_name(id), d, &mut vec![], Some(report))
    }

    /// Count committed universal and specialized calls, including a root if checked.
    pub fn checked_instances(&self, name: &str) -> usize {
        self.env.find(name).map_or(0, |d| {
            self.accepted
                .calls
                .keys()
                .filter(|(n, _)| *n == d.name)
                .count()
        })
    }

    /// Also handles private, numbered and quoted names in full exports.
    pub fn check_theorem(&mut self, id: NameId) -> Result<Checked<'a>> {
        self.check_theorem_with_path(id, &mut vec![])
    }

    /// On failure report the active calls, starting at the theorem. Only
    /// declaration identities escape the session. No failed result is reused.
    pub fn check_theorem_with_path(
        &mut self,
        id: NameId,
        path: &mut Vec<NameId>,
    ) -> Result<Checked<'a>> {
        path.clear();
        let d = self.env.declaration(id).context("unknown declaration")?;
        ensure!(matches!(d.kind, Kind::Theorem { .. }), "expected theorem");
        self.run(&self.env.display_name(id), d, path)
    }

    /// A named CLI request carries the actual failing dependency chain.
    pub fn check_named(&mut self, name: &str, theorem_only: bool) -> Result<Checked<'a>> {
        let d = self.env.named_root(name, theorem_only)?;
        self.run_named(name, d)
    }

    fn run_named(&mut self, name: &str, d: &Declaration) -> Result<Checked<'a>> {
        let mut path = vec![];
        self.run(name, d, &mut path)
            .map_err(|e| self.env.refusal(&path, 0, self.last_limit, e))
    }

    pub fn check(&mut self, name: &str) -> Result<Checked<'a>> {
        let d = self.env.theorem(name)?;
        self.run(name, d, &mut vec![])
    }

    pub fn check_definition(&mut self, name: &str) -> Result<Checked<'a>> {
        let d = self
            .env
            .find(name)
            .with_context(|| format!("unknown definition {name}"))?;
        ensure!(
            matches!(d.kind, Kind::Definition { .. }),
            "{name} is not a definition"
        );
        self.run_named(name, d)
    }

    pub fn check_inductive(&mut self, name: &str) -> Result<&'a crate::Group> {
        let d = self
            .env
            .find(name)
            .with_context(|| format!("unknown inductive type {name}"))?;
        ensure!(
            matches!(d.kind, Kind::Inductive { .. }),
            "{name} is not an inductive type"
        );
        // A shape match alone does not establish that dependent fields
        // are types, or that their dependencies are admissible.
        self.run(name, d, &mut vec![])?;
        self.env.group(d.name).context("missing group")
    }

    fn run(&mut self, name: &str, d: &Declaration, path: &mut Vec<NameId>) -> Result<Checked<'a>> {
        self.run_inner(name, d, path, None)
    }

    fn run_inner(
        &mut self,
        name: &str,
        d: &Declaration,
        path: &mut Vec<NameId>,
        mut report: Option<&mut Profile>,
    ) -> Result<Checked<'a>> {
        self.last_limit = None;
        let old_len = self.levels.nodes.len();
        let mut s = Session::new(self.env);
        s.authorize(self.policy.clone());
        s.check_identity(d)?;
        if let Some((terms, work)) = self.spare.take() {
            s.terms = terms;
            s.work.frames = work.frames;
            s.work.opened = work.opened;
            s.work.checked = work.checked;
        }
        std::mem::swap(&mut s.levels, &mut self.levels);
        s.accepted = Some(&self.accepted);
        if report.is_some() {
            s.start_trace(d.name);
        }
        let result = s.parameters(d).and_then(|params| {
            if matches!(d.kind, Kind::Inductive { .. }) {
                s.constant(d.name, params)?;
                s.check_limits()
            } else {
                s.active.push(d.name);
                s.check_decl(self.env, d, &params, -1, false).map(|_| ())
            }
        });
        self.last_limit = result.as_ref().err().and_then(|e| s.diagnostic(e));
        if let Some(report) = report.as_deref_mut() {
            s.switch(d.name);
            *report = s.trace.take().unwrap().report;
            report.limit = self.last_limit;
            report.depth = s.depth;
            report.arena_bytes = s.arena_bytes();
            report.level_nodes = s.levels.nodes.len() - old_len;
            if result.is_err() {
                report.path.clone_from(&s.active);
            }
        }
        std::mem::swap(&mut s.levels, &mut self.levels);
        s.terms.clear();
        s.work.frames.clear();
        s.work.opened.fill(-1);
        s.work.checked.fill(-1);
        self.spare = Some((s.terms, s.work));
        if let Err(e) = result {
            // A full interner shared by unrelated prior roots must not
            // reduce the budget available to this root. Retry in isolation.
            if old_len > 1 && self.levels.nodes.len() >= TERM_LIMIT {
                *self = self.env.checker_with_policy(self.policy.clone());
                return self.run_inner(name, d, path, report);
            }
            *path = s.active;
            self.levels.nodes.truncate(old_len);
            self.levels.ids.retain(|_, i| *i < old_len as i64);
            self.levels.guards.retain(|_, i| *i < old_len as i64);
            self.levels
                .guard_args
                .retain(|base, _| *base < 2 * old_len as i64);
            return Err(e).with_context(|| format!("{name} at line {}", d.line));
        }
        let Session {
            staged, instances, ..
        } = s;
        let checked = Checked::finish(
            self.env,
            d.name,
            instances.into_keys().map(|(n, _)| n).collect(),
            self.policy.clone(),
            s.audit.as_ref(),
        )?;
        self.accepted.calls.extend(staged.calls);
        self.accepted.groups.extend(staged.groups);
        Ok(checked)
    }
}
