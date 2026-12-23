//! Combine the architect's declared dependencies with local direct calls.
//! Neither source of edges is used to discharge verification obligations.
use super::{Preview, Task};
use crate::{
    diagnostic::Position,
    parser::{Expr, SourceFile, Statement},
};
use serde::{Deserialize, Serialize};
mod frozen;
#[cfg(feature = "galactic")]
pub(crate) use frozen::check_draft;
use std::collections::{BTreeMap, BTreeSet};
use std::{
    fs,
    path::Path,
    time::{SystemTime, UNIX_EPOCH},
};

#[derive(Default, Deserialize)]
pub(super) struct Graph {
    tasks: Vec<Node>,
    #[serde(default)]
    shared: String,
    #[serde(skip)]
    tags: BTreeMap<String, (usize, usize)>,
}

#[derive(Serialize, Deserialize)]
struct Node {
    name: String,
    kind: String,
    #[serde(default, skip_serializing)]
    head: Option<String>,
    #[serde(skip)]
    has_obligation: bool,
    #[serde(skip_deserializing, skip_serializing_if = "BTreeSet::is_empty")]
    shared_refs: BTreeSet<String>,
    #[serde(skip_deserializing, skip_serializing_if = "Option::is_none")]
    body_span: Option<std::ops::Range<usize>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    group: Option<String>,
    #[serde(skip_deserializing, skip_serializing_if = "Option::is_none")]
    work: Option<u32>,
    #[serde(default, skip_serializing)]
    architect_body: Option<String>,
    // Supplied only in the temporary plan for one Galactic seat. These are
    // complete definitions checked alongside the target, never trusted facts.
    #[serde(default, skip_serializing)]
    private_body: Option<String>,
    #[serde(default)]
    depends_on: BTreeSet<String>,
    #[serde(skip_deserializing)]
    calls: BTreeSet<String>,
    #[serde(skip_deserializing)]
    line: Option<usize>,
    #[serde(skip_deserializing)]
    samples: usize,
    #[serde(skip_deserializing, skip_serializing_if = "Vec::is_empty")]
    sample_rows: Vec<serde_json::Value>,
    #[serde(skip_deserializing)]
    status: &'static str,
    #[serde(skip_deserializing, skip_serializing_if = "Vec::is_empty")]
    progress_history: Vec<Progress>,
}

// Keep the current entry available to consumers of the original report.
#[derive(Serialize)]
struct ReportNode<'a> {
    #[serde(flatten)]
    node: &'a Node,
    #[serde(skip_serializing_if = "Option::is_none")]
    progress: Option<&'a Progress>,
}

#[derive(Default, Serialize)]
struct Group<'a> {
    members: Vec<&'a str>,
    depends_on: BTreeSet<&'a str>,
    written: usize,
    checked: usize,
    #[serde(skip_serializing_if = "is_zero")]
    locally_checked: usize,
    blocked: Vec<&'a str>,
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

#[derive(Serialize)]
struct Progress {
    #[serde(flatten)]
    entry: crate::parser::samples::Progress,
    #[serde(skip_serializing_if = "Option::is_none")]
    elapsed_secs: Option<u64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    unresolved_refs: Vec<String>,
}

impl Progress {
    fn history(notes: &[crate::parser::samples::Progress]) -> Vec<Self> {
        notes
            .iter()
            .cloned()
            .map(|entry| Self {
                entry,
                elapsed_secs: None,
                unresolved_refs: Vec::new(),
            })
            .collect()
    }

    fn label(&self) -> String {
        let p = &self.entry;
        let mut parts = vec![p.status.clone()];
        if let Some(secs) = self.elapsed_secs {
            parts.push(format!("observed {secs}s"));
        }
        if let Some(tag) = &p.tag {
            parts.push(format!("tag {tag}"));
        }
        if let Some(author) = &p.author {
            parts.push(format!("by {author}"));
        }
        if let Some(at) = &p.at {
            parts.push(at.clone());
        }
        parts.push(p.message.replace(char::is_control, " "));
        if !self.unresolved_refs.is_empty() {
            parts.push(format!("unresolved {}", self.unresolved_refs.join(", ")));
        }
        parts.join(" · ")
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Observations {
    format: String,
    // Notes stay in source. Track when the current status was first observed.
    current: BTreeMap<String, (String, u64)>,
    // A worker can leave and return to the same status between observations.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    transitions: BTreeMap<String, usize>,
}

// Visit parsed expressions, including nested branches. Attribute data,
// strings and comments cannot create spurious edges.
fn statements(body: &[Statement<'_>], calls: &mut BTreeSet<String>) {
    for s in body {
        expressions(&s.destination, calls);
        expressions(&s.expression, calls);
    }
}

fn expressions(nodes: &[(Expr<'_>, Position)], calls: &mut BTreeSet<String>) {
    for (node, _) in nodes {
        match node {
            Expr::Call {
                name,
                dotted: false,
                ..
            } => {
                calls.insert(name.strip_prefix("self::").unwrap_or(name).to_string());
            }
            Expr::If { yes, no } => {
                statements(yes, calls);
                if let Some(no) = no {
                    statements(no, calls);
                }
            }
            Expr::Match(arms) => {
                for arm in arms {
                    statements(&arm.body, calls);
                }
            }
            Expr::Try { body, arms, .. } => {
                statements(body, calls);
                for arm in arms {
                    statements(&arm.body, calls);
                }
            }
            Expr::For { body, .. } | Expr::Const { body, .. } => statements(body, calls),
            Expr::While { condition, body } => {
                expressions(condition, calls);
                statements(body, calls);
            }
            Expr::Closure(c) => statements(&c.body, calls),
            Expr::Logical { rhs, .. } => statements(std::slice::from_ref(rhs), calls),
            Expr::Array {
                repeat: Some(expr), ..
            } => statements(std::slice::from_ref(expr), calls),
            Expr::Expand { input, .. } => {
                for expr in &input.expressions {
                    expressions(expr, calls);
                }
            }
            _ => {}
        }
    }
}

impl Graph {
    pub(super) fn local_targets(&self) -> impl Iterator<Item = (&str, &str, usize, Vec<&str>)> {
        self.tasks.iter().map(|t| {
            let callers = self
                .tasks
                .iter()
                .filter(|other| other.calls.contains(&t.name))
                .map(|other| other.name.as_str())
                .collect();
            (t.name.as_str(), t.kind.as_str(), t.line.unwrap(), callers)
        })
    }

    pub(super) fn local_assumptions(&self, name: &str) -> Vec<serde_json::Value> {
        self.tasks
            .iter()
            .find(|t| t.name == name)
            .unwrap()
            .calls
            .iter()
            .map(|dep| serde_json::json!({"name":dep}))
            .collect()
    }

    pub(super) fn work(&self) -> serde_json::Value {
        super::work::report(self.tasks.iter().map(|t| super::work::Item {
            name: &t.name,
            group: t.group.as_deref(),
            work: t.work,
            pending: matches!(t.status, "pending" | "missing")
                || (t.status == "planned" && t.architect_body.is_none()),
            task_id: None,
        }))
    }

    pub(super) fn declared(source: &str) -> Result<Self, String> {
        let mut graph: Self =
            serde_json::from_str(source).map_err(|e| format!("invalid plan JSON: {e}"))?;
        let mut names = BTreeSet::new();
        for t in &mut graph.tasks {
            if t.name.trim().is_empty() || !names.insert(t.name.clone()) {
                return Err(format!("invalid or duplicate task name {:?}", t.name));
            }
            if !matches!(t.kind.as_str(), "fn" | "proof fn") {
                return Err(format!("invalid kind for task {}", t.name));
            }
            if t.head.is_some() && t.group.is_none() {
                return Err(format!("missing group for task {}", t.name));
            }
            let group = t.group.get_or_insert_with(|| t.name.clone());
            if group.trim().is_empty() || group.chars().any(char::is_control) {
                return Err(format!("invalid group for task {}", t.name));
            }
            t.status = "planned";
        }
        let mut outstanding = BTreeMap::new();
        for t in &graph.tasks {
            for dep in &t.depends_on {
                if !names.contains(dep) {
                    return Err(format!("{} depends on unknown task {dep}", t.name));
                }
            }
            outstanding.insert(
                t.name.as_str(),
                t.depends_on.iter().map(String::as_str).collect(),
            );
        }
        Self::check_cycles(outstanding)?;
        Ok(graph)
    }

    pub(super) fn check_cycles<'a>(
        mut outstanding: BTreeMap<&'a str, BTreeSet<&'a str>>,
    ) -> Result<(), String> {
        let mut ready = BTreeSet::new();
        while !outstanding.is_empty() {
            let Some(name) = outstanding
                .iter()
                .find_map(|(&name, deps)| deps.iter().all(|d| ready.contains(d)).then_some(name))
            else {
                return Err("cycle in plan dependencies".into());
            };
            outstanding.remove(name);
            ready.insert(name);
        }
        Ok(())
    }

    fn attach(
        &mut self,
        kind: &str,
        name: &str,
        line: usize,
        pending: bool,
    ) -> Result<&mut Node, String> {
        let index = if let Some(i) = self.tasks.iter().position(|t| t.name == name) {
            if self.tasks[i].kind != kind || self.tasks[i].line.is_some() {
                return Err(format!("conflicting declaration for task {name}"));
            }
            i
        } else {
            self.tasks.push(Node {
                name: name.into(),
                kind: kind.into(),
                head: None,
                body_span: None,
                has_obligation: false,
                shared_refs: BTreeSet::new(),
                group: None,
                work: None,
                architect_body: None,
                private_body: None,
                depends_on: Default::default(),
                calls: Default::default(),
                line: None,
                samples: 0,
                sample_rows: Vec::new(),
                status: "",
                progress_history: Vec::new(),
            });
            self.tasks.len() - 1
        };
        let node = &mut self.tasks[index];
        node.line = Some(line);
        node.status = if pending { "pending" } else { "implemented" };
        Ok(node)
    }

    pub(super) fn overlay(
        &mut self,
        file: &SourceFile<'_>,
        preview: &Preview,
        source: &str,
        frozen: bool,
    ) -> Result<(), String> {
        let declared = self.tasks.len();
        for t in &mut self.tasks {
            t.status = "missing";
        }
        for f in &file.functions {
            let node = self.attach("fn", f.name, f.pos.line, preview.planned(0, f))?;
            node.work = f.contract.work;
            node.samples = f.contract.samples.len();
            node.sample_rows = f
                .contract
                .samples
                .iter()
                .map(|r| {
                    let mut row = r.json();
                    row["line"] = r.pos.line.into();
                    row
                })
                .collect();
            node.progress_history = Progress::history(&f.contract.progress);
            node.body_span = f.contract.body_span.clone();
            node.has_obligation = f.contract.active();
            if node.status != "pending" {
                statements(&f.body, &mut node.calls);
            }
        }
        for proof in &file.proofs {
            let node = self.attach(
                "proof fn",
                proof.proof.name(),
                proof.pos.line,
                preview.proof(0, proof),
            )?;
            node.progress_history = Progress::history(&proof.progress);
            node.work = proof.work;
            node.has_obligation = true;
            node.body_span = proof.body_span.clone();
        }
        for lemma in &file.lemmas {
            let node = self.attach("proof fn", lemma.name, lemma.pos.line, false)?;
            node.work = lemma.contract.work;
            node.progress_history = Progress::history(&lemma.contract.progress);
            node.has_obligation = true;
            node.body_span = lemma.contract.body_span.clone();
        }
        // Keep stable IDs from plan.json, then list any extra source nodes
        // in declaration order, including interleaved proofs.
        self.tasks[declared..].sort_by_key(|t| t.line);
        // A tag names a progress entry in this snapshot. References are
        // informational and cannot add or satisfy a dependency.
        for (i, node) in self.tasks.iter().enumerate() {
            for (index, note) in node.progress_history.iter().enumerate() {
                if let Some(tag) = &note.entry.tag
                    && let Some((j, k)) = self.tags.insert(tag.clone(), (i, index))
                {
                    let prior = &self.tasks[j];
                    return Err(format!(
                        "duplicate progress tag {tag} on {} line {} and {} line {}",
                        prior.name,
                        prior.progress_history[k].entry.line,
                        node.name,
                        note.entry.line
                    ));
                }
            }
        }
        let names: BTreeSet<_> = file.functions.iter().map(|f| f.name).collect();
        for t in &mut self.tasks {
            t.calls.retain(|name| names.contains(name.as_str()));
            for p in &mut t.progress_history {
                p.unresolved_refs = p
                    .entry
                    .refs
                    .iter()
                    .filter(|tag| !self.tags.contains_key(*tag))
                    .cloned()
                    .collect();
            }
        }
        if frozen || self.tasks[..declared].iter().any(|t| t.head.is_some()) {
            self.check_frozen(source, declared)?;
            frozen::check_library_calls(file)?;
        }
        Ok(())
    }

    pub(super) fn observe(&mut self, path: &Path) -> Result<(), String> {
        const FORMAT: &str = "airr-plan-state-1";
        let fail = |e: std::io::Error| format!("{}: {e}", path.display());
        let old = match fs::read(path) {
            Ok(data) => {
                let invalid = || format!("not an AirR plan state file: {}", path.display());
                let state: Observations = serde_json::from_slice(&data).map_err(|_| invalid())?;
                if state.format != FORMAT {
                    return Err(invalid());
                }
                Some(state)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(fail(e)),
        };
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs();
        let mut next = Observations {
            format: FORMAT.into(),
            current: BTreeMap::new(),
            transitions: BTreeMap::new(),
        };
        for node in &mut self.tasks {
            let transitions = node
                .progress_history
                .windows(2)
                .filter(|pair| pair[0].entry.status != pair[1].entry.status)
                .count();
            let Some(note) = node.progress_history.last_mut() else {
                continue;
            };
            let since = old
                .as_ref()
                .filter(|s| s.transitions.get(&node.name).copied().unwrap_or(0) == transitions)
                .and_then(|s| s.current.get(&node.name))
                .filter(|(status, _)| *status == note.entry.status)
                .map_or(now, |(_, start)| *start);
            note.elapsed_secs = Some(now.saturating_sub(since));
            if transitions != 0 {
                next.transitions.insert(node.name.clone(), transitions);
            }
            next.current
                .insert(node.name.clone(), (note.entry.status.clone(), since));
        }
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut tmp = tempfile::NamedTempFile::new_in(parent).map_err(fail)?;
        serde_json::to_writer(&mut tmp, &next).map_err(|e| e.to_string())?;
        if old.is_some() {
            tmp.persist(path)
        } else {
            tmp.persist_noclobber(path)
        }
        .map_err(|e| fail(e.error))?;
        Ok(())
    }

    // One writer owns a set of declarations. Keep the graph at declaration
    // granularity even when calls cross between the same two groups both ways.
    fn groups(&self) -> BTreeMap<&str, Group<'_>> {
        let owners: BTreeMap<_, _> = self
            .tasks
            .iter()
            .filter_map(|t| t.group.as_deref().map(|group| (&t.name, group)))
            .collect();
        let mut groups = BTreeMap::<_, Group<'_>>::new();
        for node in &self.tasks {
            let Some(name) = node.group.as_deref() else {
                continue;
            };
            let group = groups.entry(name).or_default();
            group.members.push(&node.name);
            group.written += usize::from(matches!(
                node.status,
                "implemented" | "locally_checked" | "checked"
            ));
            group.checked += usize::from(node.status == "checked");
            group.locally_checked += usize::from(node.status == "locally_checked");
            if node.status != "checked"
                && node
                    .progress_history
                    .last()
                    .is_some_and(|p| p.entry.status == "blocked")
            {
                group.blocked.push(&node.name);
            }
            for dep in node.depends_on.union(&node.calls) {
                if let Some(&other) = owners.get(dep)
                    && other != name
                {
                    group.depends_on.insert(other);
                }
            }
        }
        groups
    }

    pub(super) fn summary(&self) {
        for (name, group) in self.groups() {
            eprintln!(
                "  group {name}  {}/{} written, {} blocked",
                group.written,
                group.members.len(),
                group.blocked.len()
            );
        }
        for t in &self.tasks {
            if t.status != "implemented" || !t.progress_history.is_empty() {
                eprintln!(
                    "  {} {}  {}  {} sample(s)",
                    t.kind, t.name, t.status, t.samples
                );
                for (i, p) in t.progress_history.iter().enumerate() {
                    let when = if i + 1 == t.progress_history.len() {
                        if t.status == "checked" {
                            "last report"
                        } else {
                            "current"
                        }
                    } else {
                        "previous"
                    };
                    eprintln!("    {when} line {}  {}", p.entry.line, p.label());
                    for tag in &p.entry.refs {
                        if let Some(&(j, k)) = self.tags.get(tag) {
                            let target = &self.tasks[j];
                            eprintln!(
                                "      ref {tag} -> {} line {}",
                                target.name, target.progress_history[k].entry.line
                            );
                        }
                    }
                }
            }
        }
    }

    pub(super) fn set_status(&mut self, status: &str) {
        for t in &mut self.tasks {
            if t.status == "implemented" {
                if status == "checked" {
                    t.status = "checked";
                } else if status == "preview" && t.has_obligation {
                    t.status = "locally_checked";
                }
            }
        }
    }

    #[cfg(feature = "galactic")]
    pub(super) fn into_tasks(self) -> Vec<(String, Option<u32>, usize)> {
        self.tasks
            .into_iter()
            .map(|n| (n.name, n.work, n.samples))
            .collect()
    }

    pub(super) fn report(
        &self,
        mermaid: bool,
        pending: &[Task],
        status: &str,
        error: Option<&String>,
    ) {
        let status = if status == "checked" && self.tasks.iter().any(|t| t.status == "missing") {
            "incomplete"
        } else {
            status
        };
        let groups = self.groups();
        if !mermaid {
            let nodes: Vec<_> = self
                .tasks
                .iter()
                .map(|node| ReportNode {
                    node,
                    progress: node.progress_history.last(),
                })
                .collect();
            println!(
                "{}",
                serde_json::json!({"status":status,"pending":pending,"nodes":nodes,"groups":groups,"error":error})
            );
            return;
        }
        let ids: BTreeMap<_, _> = self
            .tasks
            .iter()
            .enumerate()
            .map(|(i, t)| (t.name.as_str(), i))
            .collect();
        println!("flowchart TD");
        println!(
            "  %% file: {status}. Solid arrows are calls, dotted arrows are planned dependencies, thick arrows link progress tags."
        );
        if error.is_some() {
            println!("  failed[\"Check failed · see diagnostics\"]:::blocked");
        }
        let render = |i: usize, t: &Node| {
            let mut label = format!("{} {} · {}", t.kind, t.name, t.status);
            if t.samples != 0 {
                label.push_str(&format!(" · {} samples", t.samples));
            }
            if let Some(work) = t.work {
                label.push_str(&format!(" · {work} points"));
            }
            let mut class = t.status;
            if let Some(p) = t.progress_history.last() {
                if t.status != "checked" {
                    class = &p.entry.status;
                }
                if t.progress_history.len() > 1 {
                    label.push_str(&format!(" · {} updates", t.progress_history.len()));
                }
                if t.status == "checked" {
                    label.push_str(" · last report");
                }
                label.push_str(&format!(" · {}", p.label()));
            }
            println!("  n{i}[\"{}\"]:::{class}", escape(&label));
        };
        for (i, (name, group)) in groups.iter().enumerate() {
            println!(
                "  subgraph g{i}[\"{} · {}/{} written · {} checked\"]",
                escape(name),
                group.written,
                group.members.len(),
                group.checked
            );
            for member in &group.members {
                let id = ids[member];
                render(id, &self.tasks[id]);
            }
            println!("  end");
        }
        for (i, t) in self
            .tasks
            .iter()
            .enumerate()
            .filter(|(_, t)| t.group.is_none())
        {
            render(i, t);
        }
        for (i, t) in self.tasks.iter().enumerate() {
            for dep in &t.calls {
                println!("  n{i} --> n{}", ids[dep.as_str()]);
            }
            for dep in t.depends_on.difference(&t.calls) {
                println!("  n{i} -.-> n{}", ids[dep.as_str()]);
            }
            if let Some(p) = t.progress_history.last() {
                let targets: BTreeSet<_> = p
                    .entry
                    .refs
                    .iter()
                    .filter_map(|tag| self.tags.get(tag).map(|&(j, _)| j))
                    .filter(|&j| i != j)
                    .collect();
                for j in targets {
                    println!("  n{i} ==>|progress| n{j}");
                }
            }
        }
        println!("  classDef planned,pending,missing fill:#f1f5f9,stroke:#64748b,color:#0f172a");
        println!("  classDef working,implemented fill:#dbeafe,stroke:#2563eb,color:#1e3a8a");
        println!("  classDef locally_checked fill:#ccfbf1,stroke:#0f766e,color:#134e4a");
        println!("  classDef blocked fill:#fee2e2,stroke:#dc2626,color:#7f1d1d");
        println!("  classDef checked fill:#dcfce7,stroke:#16a34a,color:#14532d");
    }
}

fn escape(label: &str) -> String {
    // All IDs and classes are compiler-generated. Keep untrusted labels
    // inside one quoted node even when they contain directives or HTML.
    let mut out = String::new();
    for c in label.chars() {
        if c.is_alphanumeric() || " _-.,:·".contains(c) {
            out.push(c);
        } else if c.is_whitespace() || c.is_control() {
            out.push(' ');
        } else {
            out.push_str(&format!("#{};", c as u32));
        }
    }
    out
}

impl Graph {
    pub(super) fn has_heads(&self) -> bool {
        self.tasks.iter().any(|n| n.head.is_some())
    }

    // Work on the exact input passed to the checker. A lookup stub may
    // change byte columns even when it preserves the original line count.
    pub(super) fn resolve(
        &mut self,
        input: &str,
        cfg: &crate::cfg::Cfg,
        declared: bool,
    ) -> Result<(), String> {
        let file = crate::parser::parse_from_line(input, 1, cfg, false)
            .map_err(|e| e.diagnostic.at("preview"))?;
        let positions = crate::parser::spans(input, 1)
            .map(|t| (t.pos, t.range.start))
            .collect::<std::collections::HashMap<_, _>>();
        let names = self
            .tasks
            .iter()
            .map(|n| n.name.clone())
            .collect::<BTreeSet<_>>();
        let trace = cfg.preview.trace.as_ref().unwrap().0.lock().unwrap();
        for n in &mut self.tasks {
            let Some((pos, end)) = file
                .functions
                .iter()
                .map(|f| (f.name, f.pos, &f.contract.body_span))
                .chain(
                    file.proofs
                        .iter()
                        .map(|p| (p.proof.name(), p.pos, &p.body_span)),
                )
                .find_map(|(name, pos, span)| {
                    if name == n.name {
                        Some((pos, span.as_ref()?.end))
                    } else {
                        None
                    }
                })
            else {
                return Err(format!("missing frozen declaration {}", n.name));
            };
            let start = positions
                .get(&pos)
                .copied()
                .ok_or("missing declaration position")?;
            n.calls.clear();
            for (at, name) in trace.iter() {
                if positions.get(at).is_some_and(|p| (start..end).contains(p)) {
                    if names.contains(name) {
                        n.calls.insert(name.clone());
                    } else {
                        n.shared_refs.insert(name.clone());
                    }
                }
            }
            if declared && let Some(dep) = n.calls.difference(&n.depends_on).next() {
                return Err(format!("undeclared dependency {} -> {dep}", n.name));
            }
        }
        Ok(())
    }
}

impl Graph {
    /// A workspace draft has one complete declaration. The plan command
    /// also accepts a well-formed assembled snapshot for convenience.
    pub(super) fn isolate(
        &self,
        name: &str,
        draft: &str,
        cfg: &crate::cfg::Cfg,
    ) -> Result<(String, Vec<std::ops::Range<usize>>), String> {
        let target = self
            .tasks
            .iter()
            .find(|t| t.name == name)
            .ok_or("unknown frozen target")?;
        let scope = crate::parser::parse_from_line(&self.shared, 1, cfg, false)
            .map_err(|e| e.diagnostic.at("frozen plan"))?;
        let file = crate::parser::parse_in_scope(
            draft,
            crate::parser::spans(draft, 1),
            1,
            cfg,
            false,
            Some(&scope),
        )
        .map_err(|e| e.diagnostic.at("draft"))?;
        let mut spans = file
            .functions
            .iter()
            .map(|f| (f.name, &f.contract.body_span))
            .chain(file.proofs.iter().map(|p| (p.proof.name(), &p.body_span)))
            .filter_map(|(n, s)| (n == name).then_some(s.as_ref()).flatten());
        let span = spans.next().ok_or("missing target body")?;
        if spans.next().is_some() {
            return Err("ambiguous target declaration".into());
        }
        let marker = |kind: &str| if kind == "proof fn" { "by {" } else { "{" };
        let single = file.functions.len() + file.proofs.len() == 1;
        if single {
            let prefix = frozen::tokens(&draft[..span.start]);
            let expected = || {
                frozen::tokens(target.head.as_deref().unwrap())
                    .chain(frozen::tokens(marker(&target.kind)))
            };
            if !(prefix.eq(expected())
                || frozen::tokens(&draft[..span.start])
                    .eq(frozen::tokens(&self.shared).chain(expected())))
                || !frozen::tokens(&draft[span.end..]).eq(["}"])
            {
                return Err("draft crosses frozen declaration boundary".into());
            }
        } else {
            // Validate the selected head against the preceding body boundary.
            let start = file
                .functions
                .iter()
                .filter_map(|f| f.contract.body_span.as_ref())
                .chain(file.proofs.iter().filter_map(|p| p.body_span.as_ref()))
                .filter(|s| s.end < span.start)
                .map(|s| s.end + 1)
                .max()
                .unwrap_or(0);
            let expected = frozen::tokens(if start == 0 { &self.shared } else { "" })
                .chain(frozen::tokens(target.head.as_deref().unwrap()))
                .chain(frozen::tokens(marker(&target.kind)));
            if !frozen::tokens(&draft[start..span.start]).eq(expected) {
                return Err("frozen target head changed".into());
            }
        }
        let mut code = format!("{}\n", self.shared.trim());
        let mut owned = vec![];
        for t in &self.tasks {
            let body = if t.name == name {
                draft[span.clone()].trim()
            } else if let Some(body) = &t.private_body {
                if t.group != target.group
                    || (t.kind != "proof fn" && !(t.kind == "fn" && target.kind == "fn"))
                {
                    return Err(format!("invalid private declaration {}", t.name));
                }
                body.trim()
            } else {
                "plan()"
            };
            let start = code.len();
            code.push_str(&format!(
                "{}\n{}\n{body}\n}}\n\n",
                t.head.as_deref().unwrap().trim(),
                marker(&t.kind)
            ));
            if t.name == name || t.private_body.is_some() {
                owned.push(start..code.len());
            }
        }
        Ok((code, owned))
    }

    // Reject recursion among actual bodies before running any sample.
    // Other tasks are lookup stubs. The publisher checks the union again.
    pub(super) fn check_private_cycles(&self, target: &str) -> Result<(), String> {
        let owned = self
            .private_names()
            .chain([target])
            .collect::<BTreeSet<_>>();
        let edges = self
            .tasks
            .iter()
            .filter(|n| owned.contains(n.name.as_str()))
            .map(|n| {
                let deps = n
                    .calls
                    .iter()
                    .map(String::as_str)
                    .filter(|d| owned.contains(d))
                    .collect();
                (n.name.as_str(), deps)
            })
            .collect();
        Self::check_cycles(edges)
    }

    pub(super) fn private_names(&self) -> impl Iterator<Item = &str> {
        self.tasks
            .iter()
            .filter(|n| n.private_body.is_some())
            .map(|n| n.name.as_str())
    }

    pub(super) fn assumptions(&self, name: &str) -> Vec<serde_json::Value> {
        use sha2::{Digest, Sha256};
        let n = self.tasks.iter().find(|n| n.name == name).unwrap();
        let shared_digest = std::cell::OnceCell::new();
        self.tasks
            .iter()
            .filter(|t| n.calls.contains(&t.name))
            .map(|t| {
                let digest = Sha256::digest(t.head.as_deref().unwrap().as_bytes());
                serde_json::json!({"name":t.name,"sha256":format!("{digest:x}")})
            })
            .chain(n.shared_refs.iter().map(|name| {
                // Conservatively invalidate all users if any shared definition changes.
                let digest = shared_digest
                    .get_or_init(|| format!("{:x}", Sha256::digest(self.shared.as_bytes())));
                serde_json::json!({"name":name,"shared_sha256":digest})
            }))
            .collect()
    }
}
