//! A policy belongs to one consumer and one immutable checking environment.
//! Neither export metadata nor a report can be used to authorize a constant.
use super::*;
use std::collections::{BTreeMap, VecDeque};

const STANDARD: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, serde::Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum AxiomPolicy {
    #[default]
    AirrStrict,
    LeanCompatible,
}

impl std::str::FromStr for AxiomPolicy {
    type Err = String;

    fn from_str(name: &str) -> std::result::Result<Self, String> {
        match name {
            "airr-strict" => Ok(Self::AirrStrict),
            "lean-compatible" => Ok(Self::LeanCompatible),
            _ => Err(format!("unknown proof axiom policy {name:?}")),
        }
    }
}

impl AxiomPolicy {
    pub fn allowed(self) -> &'static [&'static str] {
        match self {
            Self::AirrStrict => &[],
            Self::LeanCompatible => &STANDARD,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct AxiomReport {
    pub root: String,
    pub policy: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub custom: Option<std::sync::Arc<BTreeMap<String, crate::Grant>>>,
    pub allowed: Vec<String>,
    pub status: &'static str,
    pub direct: Option<Vec<String>>,
    pub used: Option<Vec<String>>,
    pub paths: BTreeMap<String, Vec<String>>,
    pub blocker: Option<String>,
    pub path: Vec<String>,
    pub cached_tail: Vec<String>,
    pub limit: Option<Limit>,
    pub depth_start: Option<usize>,
}

#[derive(Debug)]
struct Refusal {
    path: Vec<String>,
    cached: usize,
    limit: Option<Limit>,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.path.join(" → "))
    }
}

impl Pending {
    // Axiom declarations can be validated but cannot yield a theorem handle.
    pub fn check_custom_axiom(&self, name: &str, policy: Authority) -> Result<()> {
        let d = self.find(name).context("unknown custom axiom")?;
        ensure!(
            matches!(d.kind, Kind::Axiom { is_unsafe: false }),
            "expected safe custom axiom {name}"
        );
        let mut session = Session::new(self);
        session.authorize(policy);
        ensure!(
            session
                .policy
                .grants
                .as_ref()
                .is_some_and(|g| g.contains_key(name)),
            "unauthorized custom axiom {name}"
        );
        let params = session.parameters(d)?;
        session
            .constant(d.name, params)
            .map_err(|e| self.refusal(&session.active, 0, session.diagnostic(&e), e))?;
        session.check_limits()
    }

    pub(super) fn named_root(&self, name: &str, theorem_only: bool) -> Result<&Declaration> {
        if theorem_only {
            return self.theorem(name);
        }
        let d = self
            .find(name)
            .with_context(|| format!("unknown declaration {name}"))?;
        ensure!(
            matches!(
                d.kind,
                Kind::Theorem { .. } | Kind::Definition { .. } | Kind::Inductive { .. }
            ),
            "expected theorem, definition or inductive"
        );
        Ok(d)
    }

    pub(super) fn refusal(
        &self,
        path: &[NameId],
        cached: usize,
        limit: Option<Limit>,
        error: anyhow::Error,
    ) -> anyhow::Error {
        if path.is_empty() || error.downcast_ref::<Refusal>().is_some() {
            return error;
        }
        error.context(Refusal {
            path: path.iter().map(|n| self.display_name(*n)).collect(),
            cached,
            limit,
        })
    }
}

impl AxiomReport {
    /// Add a source-level caller to a rejected dependency's diagnostic.
    pub fn via(root: &str, mut error: anyhow::Error) -> anyhow::Error {
        if let Some(inner) = error.downcast_mut::<Refusal>() {
            inner.path.insert(0, root.to_owned());
            error
        } else {
            error.context(Refusal {
                path: vec![root.to_owned()],
                cached: 0,
                limit: None,
            })
        }
    }

    pub fn rejected(policy: impl Into<Authority>, root: &str, error: &anyhow::Error) -> Self {
        let policy = policy.into();
        let failure = error.downcast_ref::<Refusal>();
        let path = failure.map_or_else(|| vec![root.to_owned()], |p| p.path.clone());
        // A shared height check fails at the last active caller. The cached
        // suffix explains the depth but its leaf did not fail verification.
        let active = path.len() - failure.map_or(0, |p| p.cached);
        let limit = failure.and_then(|p| p.limit);
        let depth_start = limit
            .filter(|l| l.resource == "depth")
            .and_then(|l| path.len().checked_sub(l.used));
        Self {
            root: root.into(),
            custom: policy.grants.clone(),
            allowed: policy.allowed(),
            policy: policy.label(),
            status: "rejected",
            direct: None,
            used: None,
            paths: BTreeMap::new(),
            blocker: path[..active].last().cloned(),
            cached_tail: path[active..].to_vec(),
            depth_start,
            limit,
            path,
        }
    }
}

pub(super) type Edges = HashMap<NameId, HashSet<NameId>>;

impl Session<'_, '_> {
    pub(super) fn authorize(&mut self, policy: Authority) {
        self.policy = policy;
        // Resolve segmented names in THIS input. A candidate and a target
        // need not share the same numbering or even the same declarations.
        if self.policy.standard == AxiomPolicy::LeanCompatible {
            self.standard.extend(
                self.policy
                    .standard
                    .allowed()
                    .iter()
                    .filter_map(|s| self.env.find(s).map(|d| d.name)),
            );
        }
        if !self.policy.is_strict() && self.shared.is_none() {
            self.audit = Some(Edges::new());
        }
    }

    pub(super) fn custom_axiom(&mut self, d: &Declaration, args: &[i64]) -> Result<i64> {
        let name = self.env.display_name(d.name);
        let grant = self
            .policy
            .grants
            .as_ref()
            .and_then(|g| g.get(&name))
            .with_context(|| format!("unauthorized custom axiom {name}"))?;
        ensure!(
            self.env.find(&name).is_some_and(|decl| decl.name == d.name),
            "noncanonical axiom {name}"
        );
        let hashes = self.custom_hashes.get_or_insert_with(|| {
            let graph = self.env.graph();
            self.policy
                .grants
                .iter()
                .flat_map(|g| g.keys())
                .filter_map(|n| {
                    let key = self.env.find(n)?.name;
                    Some((key, graph.nodes[&key].transitive))
                })
                .collect()
        });
        ensure!(
            hashes
                .get(&d.name)
                .is_some_and(|hash| grant.matches(&name, *hash)),
            "axiom lock mismatch for {name} from {} (type or dependency changed)",
            grant.source
        );
        let ty = self.lower(self.env, d, args, d.ty)?;
        ensure!(
            self.run_cpu(cpu::Request::Inspect(ty))?,
            "axiom must be in Prop"
        );
        self.add(cpu::global(ty, -1))
    }

    pub(super) fn check_identity(&self, d: &Declaration) -> Result<()> {
        if let Some(grants) = &self.policy.grants
            && !matches!(d.kind, Kind::Axiom { is_unsafe: false })
            && grants.contains_key(&self.env.display_name(d.name))
        {
            bail!(
                "expected safe locked axiom {}",
                self.env.display_name(d.name)
            );
        }
        if self.standard.contains(&d.name) {
            ensure!(
                matches!(d.kind, Kind::Axiom { is_unsafe: false }),
                "expected safe standard axiom {}",
                self.env.display_name(d.name)
            );
        }
        Ok(())
    }
}

impl<'a> Checked<'a> {
    // Reconstruct one shortest path per actually checked axiom. We do not
    // walk the import graph: it can contain unused group members and, when
    // verifying a new proof, the body that was explicitly excluded.
    pub(super) fn finish(
        env: &'a Pending,
        name: NameId,
        dependencies: HashSet<NameId>,
        policy: Authority,
        edges: Option<&Edges>,
    ) -> Result<Self> {
        let mut paths = BTreeMap::new();
        if !policy.is_strict() {
            let edges = edges.context("missing kernel dependency records")?;
            let mut required = dependencies
                .iter()
                .copied()
                .chain([name])
                .filter(|n| matches!(env.declarations[n].kind, Kind::Axiom { .. }))
                .collect::<HashSet<_>>();
            if !required.is_empty() {
                let mut queue = VecDeque::from([name]);
                let mut parent = HashMap::from([(name, name)]);
                while let Some(n) = queue.pop_front() {
                    if required.remove(&n) {
                        let mut path = vec![env.display_name(n)];
                        let mut at = n;
                        while at != name {
                            at = parent[&at];
                            path.push(env.display_name(at));
                        }
                        path.reverse();
                        paths.insert(env.display_name(n), path);
                        if required.is_empty() {
                            break;
                        }
                    }
                    if let Some(children) = edges.get(&n) {
                        let mut next = children
                            .iter()
                            .copied()
                            .filter(|c| dependencies.contains(c) && !parent.contains_key(c))
                            .collect::<Vec<_>>();
                        // Use the full segmented identity, never hash iteration
                        // order, input numbering or scheduler admission order.
                        next.sort_by_cached_key(|&child| env.qualified_name(child));
                        for child in next {
                            parent.insert(child, n);
                            queue.push_back(child);
                        }
                    }
                }
                ensure!(required.is_empty(), "missing kernel axiom path");
            }
        }
        Ok(Self {
            env,
            name,
            dependencies,
            policy,
            paths,
        })
    }

    pub fn axiom_report(&self) -> AxiomReport {
        AxiomReport {
            root: self.env.display_name(self.name),
            policy: self.policy.label(),
            custom: self.policy.grants.clone(),
            allowed: self.policy.allowed(),
            status: "checked",
            direct: Some(
                self.paths
                    .iter()
                    .filter(|(_, path)| path.len() == 2)
                    .map(|(n, _)| n.clone())
                    .collect(),
            ),
            used: Some(self.paths.keys().cloned().collect()),
            paths: self.paths.clone(),
            blocker: None,
            path: vec![],
            cached_tail: vec![],
            limit: None,
            depth_start: None,
        }
    }
}
