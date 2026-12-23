//! Fixed assignments. Workers edit a body and may attach complete private
//! proofs or task-local executable helpers. Progress travels with the source but has its own merge rule.
use super::*;
use crate::parser::{self, Kind};
mod proposal;
use proposal::Layout;
pub(super) use proposal::verify;

#[derive(Clone, Copy, PartialEq, Default, Serialize, Deserialize)]
enum PrivateKind {
    #[default]
    #[serde(rename = "proof fn")]
    Proof,
    #[serde(rename = "fn")]
    Function,
}

#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct PrivateDecl {
    #[serde(default)]
    kind: PrivateKind,
    name: String,
    head: String,
    body: String,
}

impl PrivateDecl {
    // Compare tokens, keeping token boundaries and literal contents. Never
    // use this summary as validation evidence or a compilation cache key.
    fn fingerprint(&self) -> String {
        let source = self.source();
        let mut digest = Sha256::new();
        for (_, token) in crate::plan::brief::tokens(&source, &[], false) {
            digest.update((token.len() as u64).to_le_bytes());
            digest.update(token);
        }
        format!("{:x}", digest.finalize())
    }

    fn source(&self) -> String {
        let prefix = if self.kind == PrivateKind::Proof {
            "by "
        } else {
            ""
        };
        format!("{}\n{prefix}{{\n{}\n}}\n", self.head, self.body)
    }

    fn declaration(&self, task: &Task) -> Json {
        json!({"kind":self.kind,"group":task.group,"name":self.name,"head":self.head})
    }
}

pub struct Draft {
    pub body: String,
    pub notes: Vec<Json>,
    pub private_decls: Vec<PrivateDecl>,
    private_spans: Vec<std::ops::Range<usize>>,
    progress_spans: Vec<std::ops::Range<usize>>,
}

impl Draft {
    pub fn changed_names(&self, base: &Self) -> Vec<&str> {
        self.private_decls
            .iter()
            .filter(|d| {
                !base
                    .private_decls
                    .iter()
                    .any(|old| old.name == d.name && old.fingerprint() == d.fingerprint())
            })
            .map(|d| d.name.as_str())
            .collect()
    }

    pub fn check_prefix(&self, base: &Self, prefix: &str) -> Result<()> {
        for d in &self.private_decls {
            ensure!(
                d.name.starts_with(prefix)
                    || base
                        .private_decls
                        .iter()
                        .any(|old| old.name == d.name && old.kind == d.kind),
                "new declaration {} needs prefix {prefix}",
                d.name
            );
        }
        Ok(())
    }

    fn index(&self) -> Result<Json> {
        let mut entries = BTreeMap::new();
        for (decl, span) in self.private_decls.iter().zip(&self.private_spans) {
            let entry = json!({"start":span.start, "end":span.end, "kind":decl.kind,
                              "sha256":decl.fingerprint()});
            ensure!(
                entries.insert(&decl.name, entry).is_none(),
                "duplicate private declaration {}",
                decl.name
            );
        }
        Ok(json!(entries))
    }

    fn locate_costs(&self, task: &Task, text: &str, report: &mut Json) {
        let Some(profile) = report.get_mut("vc_profile") else {
            return;
        };
        // Keep the frame small even for --smoke. The full list is available
        // from plan --timings --json, not copied into every team revision.
        if let Some(obj) = profile.as_object_mut() {
            obj.remove("goals");
            obj.remove("truncated");
        }
        for key in ["hottest", "last"] {
            if let Some(row) = profile.get_mut(key) {
                self.locate_failure(task, text, row);
                if let Some(hot) = row.get_mut("hot_definition") {
                    self.locate_failure(task, text, hot);
                }
            }
        }
    }

    fn locate_failure(&self, task: &Task, text: &str, report: &mut Json) {
        let Some(token) = report
            .as_object_mut()
            .and_then(|o| o.remove("target_token"))
        else {
            return;
        };
        let (Some(index), Some(delta)) = (token["index"].as_u64(), token["delta"].as_u64()) else {
            return;
        };
        // The compiler saw the same declarations, without progress metadata.
        // Match tokens so comments, indentation and inline proof bodies survive.
        let Some((pos, original)) =
            crate::plan::brief::tokens(text, &self.progress_spans, false).nth(index as usize)
        else {
            return;
        };
        if token["text"] != original {
            return;
        }
        let file = format!("drafts/{}.airr", task.task_id);
        let line = pos.line;
        let column = pos.column + delta as usize;
        let at = format!("{file}:{line}:{column}");
        let old = format!("preview.airr:{}:{}", report["line"], report["column"]);
        if let Some(error) = report["error"].as_str() {
            report["error"] = json!(error.replacen(&old, &at, 1));
        }
        report["file"] = json!(file);
        report["line"] = json!(line);
        report["column"] = json!(column);
        if report.get("operation").is_none() {
            crate::plan::brief::source_line(report, text, line);
        }
        if report["verification"] == "failed" {
            report["query_goal"] = json!(["query", "goal", at]);
        }
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub struct Task {
    pub task_id: String,
    pub item_id: String,
    pub name: String,
    pub kind: String,
    pub head: String,
    pub group: String,
    pub worker: String,
    #[serde(default)]
    pub work: Option<u32>,
    #[serde(default)]
    pub samples: usize,
    pub body_version: u64,
    pub body: String,
    #[serde(default, alias = "lemmas", skip_serializing_if = "Vec::is_empty")]
    pub private_decls: Vec<PrivateDecl>,
    pub notes: Vec<Json>,
    pub report: Option<Json>,
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub struct State {
    // Process-local package root. Never bind archived work to a host path.
    #[serde(skip)]
    pub preview_root: Option<PathBuf>,
    pub run_id: String,
    pub config: Json,
    pub spec: Json,
    pub spec_sha256: String,
    pub budget_sha256: String,
    pub revision: u64,
    pub plan_version: u64,
    pub plan_sha256: String,
    pub plan: Json,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub plan_smoke: Option<Json>,
    pub review: Option<Json>,
    pub decision: Option<Json>,
    pub phase: String,
    pub status: String,
    pub tasks: Vec<Task>,
    pub tracked: BTreeMap<String, String>,
    pub next_task: u64,
    pub next_item: u64,
    pub seal_seq: Option<i64>,
    pub source_sha256: String,
}

pub fn field<'a>(v: &'a Json, key: &str) -> Result<&'a str> {
    v[key]
        .as_str()
        .filter(|v| !v.trim().is_empty())
        .with_context(|| format!("missing {key}"))
}

fn progress_text(note: &Json) -> Result<String> {
    let mut args = vec![note["status"].to_string(), note["message"].to_string()];
    for k in ["author", "at", "tag", "refs"] {
        if !note[k].is_null() && note[k] != json!([]) {
            args.push(format!("{k} = {}", note[k]));
        }
    }
    Ok(format!("progress!({})", args.join(", ")))
}

// Resolve sample literals against the frozen types without shifting draft
// locations or treating shared declarations as part of the Worker's file.
fn parse_shared(shared: &str) -> Result<parser::SourceFile<'_>> {
    parser::parse_from_line(shared, 1, &Default::default(), false)
        .map_err(|e| anyhow::anyhow!(e.diagnostic.at("frozen plan")))
}

fn parse_draft<'a>(
    draft: &'a str,
    scope: &parser::SourceFile<'_>,
) -> std::result::Result<parser::SourceFile<'a>, parser::ParseError> {
    parser::parse_in_scope(
        draft,
        parser::spans(draft, 1),
        1,
        &Default::default(),
        false,
        Some(scope),
    )
}

impl Task {
    // Copy only parser-delimited declarations. A concurrent change to the
    // same declaration is a conflict even if the rest of the file matches.
    pub fn merge_private(
        &self,
        scope: &parser::SourceFile<'_>,
        base: &str,
        candidate: &str,
        current: &str,
        names: &[String],
        prefix: &str,
    ) -> Result<(String, BTreeMap<String, &'static str>)> {
        let old = self.split(base, scope)?;
        let parent = self.split(current, scope)?;
        let child = self.split(candidate, scope)?;
        let mut selected = BTreeMap::new();
        let mut changes = vec![];
        let mut merged = current.to_owned();
        for (d, span) in child.private_decls.iter().zip(&child.private_spans) {
            if !names.contains(&d.name) {
                continue;
            }
            let position =
                |draft: &Draft| draft.private_decls.iter().position(|p| p.name == d.name);
            let before = position(&old);
            if let Some(i) = before {
                ensure!(
                    old.private_decls[i].kind == d.kind
                        && old.private_decls[i].fingerprint() != d.fingerprint(),
                    "expected a changed declaration {}",
                    d.name
                );
            } else {
                ensure!(
                    d.name.starts_with(prefix),
                    "new declaration {} needs prefix {prefix}",
                    d.name
                );
            }
            let local = position(&parent);
            ensure!(
                before.map(|i| &base[old.private_spans[i].clone()])
                    == local.map(|i| &current[parent.private_spans[i].clone()]),
                "parent also changed {}",
                d.name
            );
            let source = &candidate[span.clone()];
            if let Some(i) = local {
                changes.push((parent.private_spans[i].clone(), source));
            } else {
                merged.push('\n');
                merged.push_str(source);
                merged.push('\n');
            }
            selected.insert(
                d.name.clone(),
                if d.kind == PrivateKind::Proof {
                    "proof"
                } else {
                    "helper"
                },
            );
        }
        ensure!(
            selected.len() == names.len(),
            "missing or duplicate private declaration"
        );
        changes.sort_by_key(|(span, _)| std::cmp::Reverse(span.start));
        for (span, text) in changes {
            merged.replace_range(span, text);
        }
        Ok((merged, selected))
    }

    fn open(&self) -> String {
        format!(
            "{}\n{}{{",
            self.head.trim(),
            if self.kind == "proof fn" { "by " } else { "" }
        )
    }

    pub fn draft(&self) -> Result<String> {
        let mut s = self.declaration()?;
        for lemma in &self.private_decls {
            s.push_str(&lemma.source());
        }
        Ok(s)
    }

    fn declaration(&self) -> Result<String> {
        let mut s = self.open();
        s.push('\n');
        for n in &self.notes {
            s.push_str(&progress_text(n)?);
            s.push('\n');
        }
        s.push_str(self.body.trim());
        s.push_str("\n}\n");
        Ok(s)
    }

    pub fn summary(&self) -> Json {
        let references = self
            .report
            .as_ref()
            .and_then(|r| r["assumptions"].as_array())
            .into_iter()
            .flatten()
            .map(|d| json!({"name":d["name"],"item_id":d["item_id"]}))
            .collect::<Vec<_>>();
        json!({"task_id":self.task_id,"item_id":self.item_id,"name":self.name,"kind":self.kind,
            "group":self.group,"worker":self.worker,"body_version":self.body_version,
            "work":self.work,"samples":self.samples,
            "private_proofs":self.private_decls.iter().filter(|p| p.kind == PrivateKind::Proof).map(|p| &p.name).collect::<Vec<_>>(),
            "private_functions":self.private_decls.iter().filter(|p| p.kind == PrivateKind::Function).map(|p| &p.name).collect::<Vec<_>>(),
            "task_version":1,"assignment_version":1,"progress_history":self.notes,
            "status":if self.report.is_some() {"locally_checked"} else {"pending"},
            "assumptions":references})
    }

    /// Enforce one file per task even if the compiler CLI also accepts
    /// assembled snapshots. Strip only metadata recognized by the parser.
    pub fn split(&self, draft: &str, scope: &parser::SourceFile<'_>) -> Result<Draft> {
        let file = parse_draft(draft, scope).map_err(|e| {
            anyhow::anyhow!(e.diagnostic.at(&format!("drafts/{}.airr", self.task_id)))
        })?;
        self.split_parsed(draft, &file)
    }

    fn split_parsed(&self, draft: &str, file: &parser::SourceFile<'_>) -> Result<Draft> {
        crate::plan::check_draft(draft, file).map_err(anyhow::Error::msg)?;
        let (span, notes) = if self.kind == "fn" {
            let f = file.functions.first().context("missing fn")?;
            (&f.contract.body_span, &f.contract.progress)
        } else {
            let p = file.proofs.first().context("missing proof fn")?;
            (&p.body_span, &p.progress)
        };
        let span = span.as_ref().context("missing body")?;
        ensure!(
            draft[..span.start].trim() == self.open(),
            "changed frozen head or crossed body boundary"
        );
        let mut cursor = span.end + 1;
        // Keep the source order for token-to-draft diagnostics. Only complete,
        // prefixed declarations after the assigned body belong to this task.
        let mut extra = vec![];
        for p in &file.proofs {
            let range = p.body_span.as_ref().context("missing proof body")?;
            if range != span {
                ensure!(
                    !p.planned && p.progress.is_empty(),
                    "private proof {} must be complete",
                    p.proof.name()
                );
                extra.push((range, p.proof.name(), PrivateKind::Proof));
            }
        }
        for f in &file.functions {
            let range = f
                .contract
                .body_span
                .as_ref()
                .context("missing helper body")?;
            if range != span {
                ensure!(
                    self.kind == "fn"
                        && !f.public
                        && !f.is_generic()
                        && !f.allow_panic
                        && !f.is_async
                        && !f.tile
                        && !f.const_only
                        && f.raises.is_none()
                        && !f.infer_raises
                        && f.contract.progress.is_empty()
                        && !f.contract.ensures.is_empty(),
                    "private fn {} must be a non-public synchronous function with ensures after an assigned fn",
                    f.name
                );
                extra.push((range, f.name, PrivateKind::Function));
            }
        }
        extra.sort_by_key(|(span, ..)| span.start);
        let mut private_decls = Vec::new();
        let mut private_spans = Vec::new();
        for (range, name, kind) in extra {
            let suffix = self
                .worker
                .strip_prefix("worker-")
                .context("only Workers can add private declarations")?;
            let prefix = format!("w{suffix}_");
            ensure!(
                name.starts_with(&prefix),
                "private declaration {name} needs prefix {prefix}"
            );
            let raw = draft
                .get(cursor..range.start - 1)
                .context("invalid private declaration boundary")?;
            private_spans.push(cursor + raw.len() - raw.trim_start().len()..range.end + 1);
            let header = raw.trim();
            let head = if kind == PrivateKind::Proof {
                let head = header
                    .strip_suffix("by")
                    .context("expected by before private proof body")?
                    .trim();
                let mut words = parser::spans(head, 1)
                    .filter(|t| !matches!(t.kind, Kind::Newline | Kind::End))
                    .map(|t| &head[t.range]);
                ensure!(
                    words.next() == Some("proof")
                        && words.next() == Some("fn")
                        && words.next() == Some(name),
                    "expected a private proof fn after the assigned body"
                );
                head
            } else {
                // Graph::validate independently parses each head in the frozen scope.
                header
            };
            let body = &draft[range.clone()];
            ensure!(
                !parser::spans(body, 1).any(|t| matches!(
                    &body[t.range],
                    "unsafe"
                        | "extern"
                        | "axiom"
                        | "fn"
                        | "mod"
                        | "use"
                        | "cfg"
                        | "assume"
                        | "plan"
                )),
                "unsupported construct in private declaration {name}"
            );
            private_decls.push(PrivateDecl {
                kind,
                name: name.into(),
                head: head.into(),
                body: body.trim().into(),
            });
            cursor = range.end + 1;
        }
        ensure!(
            draft[cursor..].trim().is_empty(),
            "changed frozen head or crossed body boundary"
        );
        let mut body = draft[span.clone()].to_owned();
        let tokens = parser::spans(&body, 1)
            .filter(|t| !matches!(t.kind, Kind::Newline | Kind::End))
            .map(|t| t.range)
            .collect::<Vec<_>>();
        let mut cuts = Vec::new();
        for (i, t) in tokens.iter().enumerate() {
            let word = &body[t.clone()];
            ensure!(
                !matches!(
                    word,
                    "unsafe" | "extern" | "axiom" | "fn" | "mod" | "use" | "cfg" | "assume"
                ),
                "unsupported construct {word}"
            );
            if word == "progress" && tokens.get(i + 1).is_some_and(|s| &body[s.clone()] == "!") {
                let j = (i + 2..tokens.len())
                    .find(|&j| &body[tokens[j].clone()] == ")")
                    .context("unfinished progress")?;
                let end = if tokens.get(j + 1).is_some_and(|s| &body[s.clone()] == ";") {
                    tokens[j + 1].end
                } else {
                    tokens[j].end
                };
                cuts.push(t.start..end);
            }
        }
        ensure!(cuts.len() == notes.len(), "invalid progress metadata");
        for cut in cuts.iter_mut().rev() {
            body.replace_range(cut.clone(), " ");
            cut.start += span.start;
            cut.end += span.start;
        }
        let mut notes = serde_json::to_value(notes)?.as_array().unwrap().clone();
        for n in &mut notes {
            n.as_object_mut().unwrap().remove("line");
        }
        Ok(Draft {
            body: body.trim().into(),
            notes,
            private_decls,
            private_spans,
            progress_spans: cuts,
        })
    }
}

// Local operator tool. No publisher requests, draft edits or compilation.
pub(super) fn index_drafts() -> Result<()> {
    #[derive(Deserialize)]
    struct Input {
        task: Task,
        #[serde(default)]
        shared: String,
        drafts: Vec<String>,
    }
    let input: Input = serde_json::from_reader(std::io::stdin().lock())?;
    let scope = parse_shared(&input.shared)?;
    let rows = input
        .drafts
        .iter()
        .map(|text| input.task.split(text, &scope)?.index())
        .collect::<Result<Vec<_>>>()?;
    println!("{}", json!(rows));
    Ok(())
}

impl State {
    pub fn preview_dir(&self) -> Result<tempfile::TempDir> {
        Ok(match &self.preview_root {
            Some(root) => tempfile::tempdir_in(root)?,
            None => tempfile::tempdir()?,
        })
    }

    pub fn draft_scope(&self) -> Result<parser::SourceFile<'_>> {
        parse_shared(self.plan["shared"].as_str().context("missing shared")?)
    }

    pub fn needs_review(&self) -> bool {
        self.config["budget"]["reviews"].as_u64() != Some(0)
    }

    pub fn work(&self) -> Json {
        crate::plan::work::report(self.tasks.iter().map(|t| crate::plan::work::Item {
            name: &t.name,
            group: Some(&t.group),
            work: t.work,
            pending: t.report.is_none(),
            task_id: Some(&t.task_id),
        }))
    }

    pub fn task(&self, id: &str) -> Result<&Task> {
        self.tasks
            .iter()
            .find(|t| t.task_id == id)
            .with_context(|| format!("unknown task {id}"))
    }

    pub fn source(&self) -> Result<String> {
        if self.tasks.is_empty() {
            return Ok(String::new());
        }
        let mut s = format!(
            "{}\n",
            self.plan["shared"]
                .as_str()
                .context("missing shared")?
                .trim()
        );
        let mut spans = Vec::new();
        for t in &self.tasks {
            let draft = t.declaration()?;
            spans.push((s.len() + t.open().len())..(s.len() + draft.len() - 2));
            s.push_str(&draft);
            s.push('\n');
        }
        // The authorized plan remains byte-identical. Only the derived layout
        // contains the supplementary declarations, after all tasks.
        let mut layout = self.plan.clone();
        for task in &self.tasks {
            for lemma in &task.private_decls {
                layout["tasks"]
                    .as_array_mut()
                    .unwrap()
                    .push(lemma.declaration(task));
                s.push_str(&lemma.source());
            }
        }
        crate::plan::validate_layout(&layout.to_string(), &s).map_err(anyhow::Error::msg)?;
        let parsed = parser::parse_from_line(&s, 1, &Default::default(), false)
            .map_err(|e| anyhow::anyhow!(e.diagnostic.at("app.airr")))?;
        let mut actual = parsed
            .functions
            .iter()
            .map(|f| (f.name, &f.contract.body_span))
            .chain(parsed.proofs.iter().map(|p| (p.proof.name(), &p.body_span)))
            .collect::<BTreeMap<_, _>>();
        for (t, span) in self.tasks.iter().zip(spans) {
            ensure!(
                actual.remove(t.name.as_str()).and_then(Option::as_ref) == Some(&span),
                "body crossed frozen boundary for {}",
                t.name
            );
        }
        Ok(s)
    }

    /// Direct solutions supply only the entry body. Build the archival plan
    /// from operator input and use the same frozen checks as a proposal.
    pub fn finish_entry(&mut self, body: &str) -> Result<()> {
        ensure!(
            self.phase == "planning",
            "finish requires an open planning phase"
        );
        let spec = &self.spec;
        ensure!(
            crate::plan::frozen_entries(spec).map_err(anyhow::Error::msg)?.len() == 1,
            "multiple public entries require a complete proposal"
        );
        let plan = json!({
            "spec": "Use the frozen entry contract.",
            "composition": "The Architect implements the entry in one function.",
            "gaps": [], "shared": spec["shared"],
            "tasks": [{
                "kind": "fn", "name": spec["entry"], "head": spec["head"],
                "budget": spec["budget"], "group": "architect",
                "obligation": "Meet the frozen contract and budget.",
                "architect_body": body
            }]
        });
        self.propose(plan)?;
        ensure!(
            self.tasks.len() == 1 && self.tasks[0].report.is_some(),
            "incomplete entry"
        );
        Ok(())
    }

    pub fn propose(&mut self, mut plan: Json) -> Result<()> {
        ensure!(
            matches!(self.phase.as_str(), "planning" | "reviewed")
                || (!self.needs_review() && self.phase == "proposed"),
            "not open for proposals"
        );
        field(&plan, "composition").context("plan.json composition")?;
        field(&plan, "spec").context("plan.json spec")?;
        let shared = plan["shared"]
            .as_str()
            .context("plan.json shared: missing shared source")?;
        let prefix = self.spec["shared"]
            .as_str()
            .context("missing frozen definitions")?;
        ensure!(
            prefix.is_empty()
                || shared.trim() == prefix
                || shared.trim().starts_with(&format!("{prefix}\n")),
            "plan.json shared: changed frozen definitions"
        );
        let mut groups = BTreeMap::new();
        let mut tasks = Vec::new();
        let mut ids = BTreeSet::new();
        let mut entry = None;
        let mut frozen = crate::plan::frozen_entries(&self.spec).map_err(anyhow::Error::msg)?;
        let rows = plan["tasks"]
            .as_array_mut()
            .context("plan.json tasks: missing tasks")?;
        // A declaration-only proposal retains the original assignment rules.
        let composed = rows.iter().any(|r| r.get("architect_body").is_some());
        ensure!(
            self.needs_review() || composed,
            "reviews=0 requires an architect_body for the entry and a passing composition smoke test"
        );
        for (i, row) in rows.iter_mut().enumerate() {
            let name = field(row, "name")
                .with_context(|| format!("plan.json tasks[{i}].name"))?
                .to_owned();
            let label = |key: &str| format!("plan.json tasks[{i}].{key} ({name})");
            ensure!(
                row.get("private_body").is_none(),
                "{}: private declarations belong to Worker drafts",
                label("private_body")
            );
            // Live scheduling derives dependency edges from each compiler result.
            row.as_object_mut()
                .context("invalid task")?
                .remove("depends_on");
            let required = |key: &str| field(row, key).with_context(|| label(key));
            required("obligation")?;
            required("budget")?;
            let group = required("group")?.to_owned();
            let kind = required("kind")?.to_owned();
            let head = required("head")?.trim().to_owned();
            ensure!(name != "main", "{}: main cannot be a task", label("name"));
            let (worker, body) = if row.get("architect_body").is_some() {
                ensure!(
                    kind == "fn" && group == "architect",
                    "{}: architect_body requires a function in group architect",
                    label("architect_body")
                );
                let raw = required("architect_body")?.trim();
                let body = raw
                    .strip_prefix('{')
                    .and_then(|b| b.strip_suffix('}'))
                    .with_context(|| {
                        format!(
                            "{}: expected architect_body with braces\n  | {}",
                            label("architect_body"),
                            raw.chars().take(240).collect::<String>()
                        )
                    })?;
                ("architect".to_owned(), body.trim().to_owned())
            } else {
                ensure!(
                    !composed || group != "architect",
                    "{}: missing architect_body",
                    label("architect_body")
                );
                let slot = groups.len() + 1;
                let worker = groups
                    .entry(group.clone())
                    .or_insert_with(|| format!("worker-{slot:03}"))
                    .clone();
                (worker, "plan()".to_owned())
            };
            if let Some(expected) = frozen.remove(name.as_str()) {
                ensure!(
                    name != self.spec["entry"] || !composed || worker == "architect",
                    "{}: missing architect_body for entry",
                    label("architect_body")
                );
                for (key, matches) in [
                    ("kind", kind == "fn"),
                    ("head", head == expected),
                    ("budget", row["budget"] == self.spec["budget"]),
                ] {
                    ensure!(
                        matches,
                        "{}: changed frozen entry or budget. Copy the original {key} verbatim.",
                        label(key)
                    );
                }
                if name == self.spec["entry"] {
                    entry = Some(tasks.len());
                }
            }
            let old = if let Some(id) = row["task_id"].as_str() {
                Some(self.task(id)?)
            } else {
                self.tasks.iter().find(|t| t.name == name && t.kind == kind)
            };
            let (task_id, item_id) = if let Some(t) = old {
                (t.task_id.clone(), t.item_id.clone())
            } else {
                self.next_task += 1;
                self.next_item += 1;
                (
                    format!("t-{:03}", self.next_task),
                    format!("i-{:03}", self.next_item),
                )
            };
            // The mapping is local to this run. Reuse starts with fresh identities.
            row.as_object_mut().unwrap().remove("task_id");
            ensure!(ids.insert(task_id.clone()), "duplicate task");
            tasks.push(Task {
                task_id,
                item_id,
                name,
                kind,
                head,
                group,
                worker,
                work: None,
                samples: 0,
                body_version: self.revision + 1,
                body,
                private_decls: vec![],
                notes: vec![],
                report: None,
            });
        }
        let entry = entry.context("missing frozen entry")?;
        if let Some(name) = frozen.keys().next() {
            bail!("missing frozen entry: {name}");
        }
        ensure!(
            groups.len() as u64 <= self.config["workers"].as_u64().unwrap_or(64),
            "too many groups"
        );
        if self.plan["shared"] != plan["shared"] {
            self.tracked.clear();
        }
        self.plan = plan;
        self.tasks = tasks;
        self.plan_smoke = None;
        self.plan_version += 1;
        self.review = None;
        self.phase = "proposed".into();
        let checked = proposal::compile(self, entry)?;
        ensure!(checked.len() == self.tasks.len(), "unexpected task count");
        for (i, mut result) in checked.into_iter().enumerate() {
            let t = &self.tasks[i];
            ensure!(t.name == result.name, "unexpected task order");
            ensure!(
                result.report.is_some() == (t.worker == "architect"),
                "missing architect check"
            );
            if let Some(report) = &mut result.report {
                ensure!(report["task_id"] == t.task_id, "unexpected architect task");
                self.bind_report(report, true)?;
            }
            let t = &mut self.tasks[i];
            t.work = result.work;
            t.samples = result.samples;
            t.report = result.report;
        }
        if composed {
            self.add_dependencies()?;
            let entry = &self.tasks[entry];
            self.plan_smoke = Some(
                json!({"status":"passed","entry":entry.name,"entry_cases":entry.samples,
                "sample_calls":self.tasks.iter().map(|t| t.samples).sum::<usize>(),
                "lookup_rows":self.tasks.iter().filter(|t| t.worker != "architect").map(|t| t.samples).sum::<usize>()}),
            );
        }
        self.plan_sha256 = hash(self.plan.to_string());
        Ok(())
    }

    /// Revise one pending internal contract. Build a fresh proposal on the
    /// original spec, then recheck accepted callers against the new head.
    /// The publisher discards this candidate if any of these checks fail.
    pub fn amend(&mut self, id: &str, edits: &[String]) -> Result<Vec<String>> {
        let task = self.task(id)?;
        ensure!(
            self.phase == "dispatched"
                && !self.needs_review()
                && self.config["architect_recovery"] == true
                && task.worker != "architect"
                && task.report.is_none()
                && !crate::plan::frozen_entries(&self.spec)
                    .map_err(anyhow::Error::msg)?
                    .contains_key(task.name.as_str()),
            "only a pending internal Worker contract can be amended"
        );
        let name = task.name.clone();
        let mut plan = self.plan.clone();
        let i = self.tasks.iter().position(|t| t.task_id == id).unwrap();
        let head = client::replacements(&task.head, edits, false)?;
        ensure!(head.trim() != task.head, "unchanged contract");
        plan["tasks"][i]["head"] = json!(head);

        let previous = self.tasks.clone();
        self.phase = "planning".into();
        self.propose(plan)?;
        let mut recheck = vec![];
        for (t, old) in self.tasks.iter_mut().zip(previous) {
            ensure!(
                t.task_id == old.task_id && t.worker == old.worker,
                "changed assignment"
            );
            if t.worker == "architect" {
                continue;
            }
            if t.task_id == id {
                t.notes = old.notes;
                continue;
            }
            if let Some(report) = &old.report {
                let uses = |row: &Json| {
                    row["assumptions"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .any(|dep| dep["name"] == name)
                };
                if uses(report)
                    || ["private_proofs", "private_functions"]
                        .iter()
                        .flat_map(|key| report[*key].as_array())
                        .flatten()
                        .any(uses)
                {
                    recheck.push((old.task_id.clone(), old.draft()?));
                }
            }
            *t = old;
        }
        let mut checked = vec![];
        if !recheck.is_empty() {
            let rows = inspect(
                self,
                recheck
                    .iter()
                    .map(|(id, text)| (id.as_str(), text.as_str())),
                true,
            )?;
            for mut report in rows {
                let caller = field(&report, "task_id")?.to_owned();
                ensure!(
                    report["status"] == "locally_checked" && report["smoke"]["status"] != "failed",
                    "amended {name} breaks caller {caller}: {}",
                    report["error"].as_str().unwrap_or("sample failed")
                );
                self.bind_report(&mut report, true)?;
                self.tasks
                    .iter_mut()
                    .find(|t| t.task_id == caller)
                    .unwrap()
                    .report = Some(report);
                checked.push(caller);
            }
        }
        self.acyclic()?;
        self.phase = "dispatched".into();
        self.decision = Some(
            json!({"method":"amend","task_id":id,"plan_version":self.plan_version,
            "plan_sha256":self.plan_sha256,"rechecked":checked}),
        );
        Ok(checked)
    }

    fn verify_proposal(&mut self, entry: usize) -> Result<()> {
        ensure!(entry < self.tasks.len(), "missing entry");
        let batch = crate::modules::PreviewProofs::default();
        let composed = self.tasks.iter().any(|t| t.worker == "architect");
        let source = self.source().map_err(|e| {
            anyhow::Error::msg(self.proposal_error(Layout::Assembled, &format!("{e:#}")))
        })?;
        if composed {
            // After checking frozen boundaries, reject a bad entry before
            // checking the entire math library. Never publish this preview.
            let task = &self.tasks[entry];
            let draft = task.draft()?;
            let target = (task.task_id.as_str(), draft.as_str());
            let preview = inspect_with(self, std::iter::once(target), false, Some(&batch))?;
            checked_architect_body(preview.first().context("missing entry preview")?)?;
        }
        // Validate all signatures and samples with no bodies before
        // executing the first Architect case.
        let scope = self.draft_scope()?;
        let mut declarations = format!("{}\n", self.plan["shared"].as_str().unwrap());
        for task in &self.tasks {
            if task.worker != "architect" {
                task.split(&task.draft()?, &scope)
                    .with_context(|| format!("invalid initial draft for {}", task.name))?;
            }
            declarations.push_str(&format!("{}\nplan()\n}}\n", task.open()));
        }
        let nodes = batch
            .frozen(&self.plan.to_string(), &declarations, composed, false)
            .map_err(|why| anyhow::Error::msg(self.proposal_error(Layout::Declarations, &why)))?;
        ensure!(nodes.len() == self.tasks.len(), "unexpected task count");
        for (i, (t, (name, work, samples))) in self.tasks.iter_mut().zip(nodes).enumerate() {
            ensure!(name == t.name, "unexpected task order");
            t.work = work;
            t.samples = samples;
            ensure!(
                !composed || t.kind != "fn" || t.samples > 0,
                "plan.json tasks[{i}].head: {} needs #[plan] cases before dispatch\n  | {}",
                t.name,
                t.head.lines().next().unwrap_or_default()
            );
        }
        if !composed {
            return Ok(());
        }
        // Each body must stand on peer contracts and run against their rows.
        // A separate run below exercises the actual calls between these bodies.
        let mut drafts = vec![];
        let scope = self.draft_scope()?;
        for t in self.tasks.iter().filter(|t| t.worker == "architect") {
            let draft = t.draft()?;
            ensure!(
                t.split(&draft, &scope)?.notes.is_empty(),
                "progress belongs to the execution phase"
            );
            drafts.push((t.task_id.as_str(), draft));
        }
        let reports = inspect_with(
            self,
            drafts.iter().map(|(id, d)| (*id, d.as_str())),
            true,
            Some(&batch),
        )?;
        for report in reports {
            let name = checked_architect_body(&report)?;
            if report["smoke"]["status"] != "passed" {
                let cases = report["smoke"]["cases"]
                    .as_array()
                    .context("missing smoke cases")?;
                let failed = cases
                    .iter()
                    .filter(|row| row["status"] != "passed")
                    .collect::<Vec<_>>();
                let mut fields = BTreeSet::new();
                for case in &failed {
                    let (owner, key) = if let Some(peer) = case["function"].as_str() {
                        (peer, "head")
                    } else {
                        (name, "architect_body")
                    };
                    if let Some(i) = self.tasks.iter().position(|t| t.name == owner) {
                        let source = self.plan["tasks"][i][key].as_str().unwrap_or_default();
                        fields.insert(format!(
                            "plan.json tasks[{i}].{key} ({owner})\n  | {}",
                            source
                                .trim()
                                .lines()
                                .next()
                                .unwrap_or_default()
                                .chars()
                                .take(240)
                                .collect::<String>()
                        ));
                    }
                }
                bail!(
                    "{name}: smoke {}: {}\n{}",
                    report["smoke"]["status"],
                    json!(failed),
                    fields.into_iter().collect::<Vec<_>>().join("\n")
                );
            }
            let task = self
                .tasks
                .iter_mut()
                .find(|t| t.task_id == report["task_id"])
                .context("unknown architect task")?;
            task.report = Some(report);
        }
        self.acyclic()?;
        self.add_dependencies()?;
        batch
            .frozen(&self.plan.to_string(), &source, true, true)
            .map_err(|why| {
                anyhow::anyhow!(
                    "composition smoke failed: {}",
                    self.proposal_error(Layout::Assembled, &why)
                )
            })?;
        Ok(())
    }

    fn add_dependencies(&mut self) -> Result<()> {
        // The frozen whole-file check needs declared task edges. Only use
        // references resolved by the compiler, never agent-supplied edges.
        let names = self
            .tasks
            .iter()
            .map(|t| t.name.as_str())
            .collect::<BTreeSet<_>>();
        for (t, row) in self
            .tasks
            .iter()
            .zip(self.plan["tasks"].as_array_mut().unwrap())
        {
            if let Some(report) = &t.report {
                let deps = report["assumptions"]
                    .as_array()
                    .context("missing assumptions")?
                    .iter()
                    .filter_map(|dep| dep["name"].as_str())
                    .filter(|n| names.contains(n))
                    .collect::<BTreeSet<_>>();
                row["depends_on"] = json!(deps);
            }
        }
        Ok(())
    }

    pub fn bind_report(&mut self, report: &mut Json, submit: bool) -> Result<()> {
        for key in ["private_proofs", "private_functions"] {
            for proof in report
                .get_mut(key)
                .and_then(Json::as_array_mut)
                .into_iter()
                .flatten()
            {
                if submit {
                    proof["item_id"] = json!(self.track(field(proof, "name")?));
                }
                self.bind_dependencies(proof, submit)?;
            }
        }
        self.bind_dependencies(report, submit)
    }

    fn bind_dependencies(&mut self, report: &mut Json, submit: bool) -> Result<()> {
        let mut lookup = BTreeMap::new();
        if let Some(deps) = report["assumptions"].as_array_mut() {
            for dep in deps {
                let name = field(dep, "name")?.to_owned();
                let id = if submit {
                    Some(self.track(&name))
                } else {
                    self.tasks
                        .iter()
                        .find(|t| t.name == name)
                        .map(|t| t.item_id.clone())
                        .or_else(|| self.tracked.get(&name).cloned())
                };
                dep["item_id"] = json!(id);
                lookup.insert(name, id);
            }
        }
        if let Some(names) = report
            .pointer_mut("/smoke/sample_dependencies")
            .and_then(Json::as_array_mut)
        {
            for name in names {
                if let Some(id) = name.as_str().and_then(|k| lookup.get(k)) {
                    *name = json!(id);
                }
            }
        }
        Ok(())
    }

    pub fn track(&mut self, name: &str) -> String {
        if let Some(t) = self.tasks.iter().find(|t| t.name == name) {
            return t.item_id.clone();
        }
        self.tracked
            .entry(name.to_owned())
            .or_insert_with(|| {
                self.next_item += 1;
                format!("i-{:03}", self.next_item)
            })
            .clone()
    }

    pub fn append(
        &mut self,
        index: usize,
        mut note: Json,
        agent: &str,
        reserved: &BTreeSet<String>,
    ) -> Result<()> {
        let task = &self.tasks[index];
        let tags = self
            .tasks
            .iter()
            .flat_map(|t| &t.notes)
            .filter_map(|n| n["tag"].as_str())
            .collect::<BTreeSet<_>>();
        if let Some(tag) = note["tag"].as_str().map(str::to_owned) {
            if let Some(old) = task.notes.iter().find(|n| n["tag"] == tag) {
                for k in ["author", "at"] {
                    if note[k].is_null() {
                        note[k] = old[k].clone();
                    }
                }
                ensure!(&note == old, "conflicting progress tag {tag}");
                return Ok(());
            }
            ensure!(!tags.contains(tag.as_str()), "duplicate progress tag {tag}");
        } else {
            let base = format!("coord-{}-{}", task.task_id, self.revision + 1);
            let mut tag = base.clone();
            let mut suffix = 0;
            while tags.contains(tag.as_str()) || reserved.contains(&tag) {
                suffix += 1;
                tag = format!("{base}-{suffix}");
            }
            note["tag"] = json!(tag);
        }
        if note["author"].is_null() {
            note["author"] = json!(agent);
        }
        ensure!(note["author"] == agent, "invalid progress author");
        if note["at"].is_null() {
            note["at"] = json!(now());
        }
        self.tasks[index].notes.push(note);
        self.tasks[index].body_version = self.revision + 1;
        Ok(())
    }

    pub fn acyclic(&self) -> Result<()> {
        // Check the union at publication time. A sibling may have changed a
        // lemma while this candidate was in the compiler.
        let mut heads = BTreeMap::new();
        for (index, task) in self.tasks.iter().enumerate() {
            // Graph::assumptions hashes the original head including outer
            // whitespace. Rendering a draft trims that whitespace.
            let original = field(&self.plan["tasks"][index], "head")?;
            ensure!(
                heads
                    .insert(task.name.as_str(), (hash(original), None))
                    .is_none(),
                "duplicate declaration"
            );
            for p in &task.private_decls {
                ensure!(
                    heads
                        .insert(
                            &p.name,
                            (hash(&p.head), Some((&task.worker, &task.task_id, p.kind)))
                        )
                        .is_none(),
                    "duplicate private declaration {}",
                    p.name
                );
            }
        }
        let mut open = BTreeMap::new();
        for task in &self.tasks {
            let Some(report) = &task.report else { continue };
            let mut rows = vec![report];
            for (key, kind) in [
                ("private_proofs", PrivateKind::Proof),
                ("private_functions", PrivateKind::Function),
            ] {
                let helpers = report[key]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                ensure!(
                    helpers.iter().map(|r| r["name"].as_str()).eq(task
                        .private_decls
                        .iter()
                        .filter(|p| p.kind == kind)
                        .map(|p| Some(p.name.as_str()))),
                    "private declaration report mismatch"
                );
                rows.extend(helpers);
            }
            for row in rows {
                let mut deps = BTreeSet::new();
                for dep in row["assumptions"].as_array().into_iter().flatten() {
                    let name = field(dep, "name")?;
                    if dep.get("shared_sha256").is_some() {
                        ensure!(
                            !heads.contains_key(name),
                            "shadowed shared declaration {name}"
                        );
                        continue;
                    }
                    let (digest, owner) = heads
                        .get(name)
                        .with_context(|| format!("missing referenced declaration {name}"))?;
                    ensure!(
                        owner.is_none_or(|(worker, id, kind)| worker == &task.worker
                            && (kind == PrivateKind::Proof || id == &task.task_id)),
                        "foreign private declaration {name}"
                    );
                    ensure!(
                        dep["sha256"] == *digest,
                        "changed referenced declaration {name}"
                    );
                    deps.insert(name);
                }
                open.insert(field(row, "name")?, deps);
            }
        }
        while !open.is_empty() {
            let k = *open
                .iter()
                .find(|(_, deps)| deps.iter().all(|d| !open.contains_key(d)))
                .context("cyclic task references")?
                .0;
            open.remove(k);
        }
        Ok(())
    }
}

fn checked_architect_body(report: &Json) -> Result<&str> {
    let name = field(report, "name")?;
    if report["status"] != "locally_checked" {
        let error = report["error"].as_str().unwrap_or("check failed");
        if error.contains("plan.json ") {
            bail!("{error}");
        }
        bail!("{name}: {error}");
    }
    Ok(name)
}

// Local proof success alone says nothing about whether all samples ran.
// A standalone proof declaration has no executable cases by design.
pub fn smoke_complete(row: &Json) -> bool {
    row["smoke"]["status"] == "passed"
        || (row["kind"] == "proof fn" && row["smoke"]["status"] == "not_applicable")
}

pub fn compiler(dir: &Path) -> Command {
    // Keep serving with the original executable even if cargo replaces the
    // path during a run. The process-local test cache has the same lifetime.
    let mut c = tool(dir, "/proc/self/exe");
    c.arg("--server=off");
    c
}

pub(super) fn tool(dir: &Path, program: impl AsRef<std::ffi::OsStr>) -> Command {
    let mut c = Command::new(program);
    c.current_dir(dir).env_clear();
    for var in [
        "PATH",
        "HOME",
        "RUSTUP_HOME",
        "RUSTUP_TOOLCHAIN",
        "CARGO_HOME",
        "TMPDIR",
    ] {
        if let Some(v) = std::env::var_os(var) {
            c.env(var, v);
        }
    }
    c
}

// A local --target checks its own body against declarations. Follow its
// resolved dependencies inside the draft, without selecting the caller.
fn check_private(dir: &Path, root: &PrivateDecl, private_decls: &[PrivateDecl]) -> Result<Json> {
    let mut pending = vec![root];
    let mut checked = BTreeMap::new();
    let mut answer = Json::Null;
    while let Some(p) = pending.pop() {
        if checked.contains_key(&p.name) {
            continue;
        }
        let out = compiler(dir)
            .args([
                "plan",
                "--offline",
                "--vc=native",
                "--used-proofs",
                "--timings",
                "--brief",
                "--target",
                &p.name,
                "app.airr",
            ])
            .output()?;
        let mut info: Json = serde_json::from_slice(&out.stdout)
            .with_context(|| String::from_utf8_lossy(&out.stderr).into_owned())?;
        info["goal"] = json!(p.head);
        if root.kind == PrivateKind::Proof {
            info["requested_proof"] = json!(root.name);
        } else {
            info["requested_function"] = json!(root.name);
        }
        if info["error"]
            .as_str()
            .is_some_and(|s| s.contains("unknown proof declaration"))
        {
            info["hint"] = json!(
                "Check proof imports. For a program constant, pass a Nat parameter to the proof and supply the constant by name at the call site."
            );
        }
        if info["status"] != "locally_checked" {
            return Ok(info);
        }
        ensure!(out.status.success(), "private declaration checker failed");
        let mut deps = vec![];
        for dep in info["assumptions"]
            .as_array()
            .context("missing proof assumptions")?
        {
            if let Some(other) = private_decls.iter().find(|q| q.name == dep["name"]) {
                deps.push(other.name.clone());
                pending.push(other);
            }
        }
        checked.insert(p.name.clone(), deps);
        if p.name == root.name {
            if feedback::power_signature(&root.source()).is_some() {
                info["hint"] = json!(crate::plan::brief::POWER_CALL);
            }
            answer = info;
        }
    }
    for (key, kind) in [
        ("checked_proofs", PrivateKind::Proof),
        ("checked_functions", PrivateKind::Function),
    ] {
        let names = checked
            .keys()
            .filter(|name| {
                private_decls
                    .iter()
                    .any(|d| d.name == name.as_str() && d.kind == kind)
            })
            .collect::<Vec<_>>();
        if !names.is_empty() {
            answer[key] = json!(names);
        }
    }
    while !checked.is_empty() {
        let key = checked
            .iter()
            .find(|(_, deps)| deps.iter().all(|d| !checked.contains_key(d)))
            .context("cyclic private declaration dependencies")?
            .0
            .clone();
        checked.remove(&key);
    }
    Ok(answer)
}

/// The queried body is verbatim. As in --target, peers contribute only
/// their frozen declarations, even after they have published a body.
pub fn proof_query(state: &State, req: &Request) -> Result<Json> {
    let [target] = req.targets.as_slice() else {
        bail!("expected one query target")
    };
    let task = state.task(&target.task_id)?;
    let draft = &target.draft;
    let file = parse_draft(draft, &state.draft_scope()?)
        .map_err(|e| anyhow::anyhow!(e.diagnostic.at(&format!("drafts/{}.airr", task.task_id))))?;
    let parsed = task.split_parsed(draft, &file)?;
    let action = field(&req.data, "query")?;
    let steps: Vec<String> = serde_json::from_value(req.data["steps"].clone())?;
    let proof = match (action, steps.as_slice()) {
        ("proof" | "helper", [name]) => Some(
            parsed
                .private_decls
                .iter()
                .find(|p| p.name == *name && (p.kind == PrivateKind::Proof) == (action == "proof"))
                .context("expected a matching private declaration in this draft")?,
        ),
        _ => None,
    };
    ensure!(
        proof.is_some()
            || (matches!(action, "goal" | "lemma" | "suggest") && steps.is_empty())
            || (action == "try"
                && !steps.is_empty()
                && steps.iter().all(|s| !s.is_empty() && !s.starts_with('-'))),
        "expected proof, helper, goal, lemma, suggest or try with proof steps"
    );
    let line = req.data["line"].as_u64().context("missing line")? as usize;
    let col = req.data["column"].as_u64().context("missing column")? as usize;
    ensure!(
        line > 0
            && col > 0
            && draft
                .lines()
                .nth(line - 1)
                .is_some_and(|s| col <= s.chars().count() + 1),
        "position outside draft"
    );
    let mut source = format!("{}\n", state.plan["shared"].as_str().unwrap().trim());
    let shift = source.lines().count();
    let offset = source.len();
    source.push_str(draft);
    for peer in state.tasks.iter().filter(|t| t.task_id != task.task_id) {
        source.push_str(&format!("\n{}\nplan()\n}}\n", peer.open()));
        if peer.worker == task.worker {
            for proof in peer
                .private_decls
                .iter()
                .filter(|p| p.kind == PrivateKind::Proof)
            {
                source.push_str(&format!("{}\nby {{ plan() }}\n", proof.head));
            }
        }
    }
    let dir = state.preview_dir()?;
    let path = dir.path().join("app.airr");
    fs::write(&path, source)?;
    let mut info: Json = if let Some(p) = proof {
        check_private(dir.path(), p, &parsed.private_decls)?
    } else {
        let out = compiler(dir.path())
            .args(["query", action, &format!("app.airr:{}:{col}", shift + line)])
            .args(steps)
            .args(["--plan", "--json"])
            .output()?;
        serde_json::from_slice(&out.stdout)
            .with_context(|| String::from_utf8_lossy(&out.stderr).into_owned())?
    };
    let remap = |row: &mut Json| {
        let Some(n) = row["line"].as_u64().map(|n| n as usize) else {
            return;
        };
        if let Some(file) = row["file"].as_str()
            && file != "app.airr"
            && Path::new(file) != path
        {
            return;
        }
        if n <= shift || n > shift + draft.lines().count() {
            row["file"] = json!("app.airr");
            return;
        }
        row["file"] = json!(format!("drafts/{}.airr", task.task_id));
        row["line"] = json!(n - shift);
        if let Some(error) = row["error"].as_str() {
            row["error"] = json!(error.replacen(
                &format!("app.airr:{n}:"),
                &format!("drafts/{}.airr:{}:", task.task_id, n - shift),
                1
            ));
        }
        for key in ["byte_start", "byte_end"] {
            if let Some(byte) = row[key].as_u64() {
                row[key] = json!(byte.saturating_sub(offset as u64));
            }
        }
    };
    if proof.is_some() {
        remap(&mut info);
        for key in ["last", "hottest"] {
            if let Some(row) = info["vc_profile"].get_mut(key) {
                remap(row);
                if let Some(hot) = row.get_mut("hot_definition") {
                    remap(hot);
                }
            }
        }
    } else {
        for row in info["results"]
            .as_array_mut()
            .context("missing query results")?
        {
            remap(row);
        }
    }
    for key in ["diagnostic", "other_diagnostic"] {
        if let Some(error) = info.get_mut(key) {
            remap(error);
        }
    }
    if proof.is_none() && info["results"].as_array().is_some_and(Vec::is_empty) {
        let filename = format!("drafts/{}.airr", task.task_id);
        info["requested"] = json!({"file":filename, "line":line, "column":col});
        let error = info
            .get("diagnostic")
            .or_else(|| info.get("other_diagnostic"));
        let (reason, hint) = if let Some(error) = error.filter(|e| e["line"].is_number()) {
            let earlier = error["file"] == filename
                && (error["line"].as_u64(), error["column"].as_u64())
                    < (Some(line as u64), Some(col as u64));
            info["blocked_at"] =
                json!({"file":error["file"], "line":error["line"], "column":error["column"]});
            if earlier {
                (
                    "earlier_error",
                    "Fix the earlier diagnostic and retry the requested position.",
                )
            } else {
                (
                    "check_failed",
                    "Inspect the blocking diagnostic before retrying this query.",
                )
            }
        } else if info["proof_state"].is_object() && action != "goal" {
            (
                "no_candidates",
                "No candidates matched the available goal. Inspect its premises.",
            )
        } else {
            (
                "no_goal",
                "No goal is available here. Select a proof step or a verified expression.",
            )
        };
        info["reason"] = json!(reason);
        info["hint"] = json!(hint);
        let byte = draft
            .split_inclusive('\n')
            .take(line - 1)
            .map(str::len)
            .sum::<usize>()
            + draft
                .lines()
                .nth(line - 1)
                .unwrap()
                .chars()
                .take(col - 1)
                .map(char::len_utf8)
                .sum::<usize>();
        if reason == "earlier_error"
            && let Some(p) = file.proofs.iter().find(|p| {
                p.proof.name() != task.name
                    && (p.pos.line, p.pos.column) <= (line, col)
                    && p.body_span.as_ref().is_some_and(|span| byte <= span.end)
            })
        {
            info["next"] = json!(["proof", task.task_id, p.proof.name()]);
            info["hint"] = json!(
                "Run next to check this private proof and its dependencies independently of its caller."
            );
        } else if reason == "earlier_error"
            && let Some(f) = file.functions.iter().find(|f| {
                f.name != task.name
                    && (f.pos.line, f.pos.column) <= (line, col)
                    && f.contract
                        .body_span
                        .as_ref()
                        .is_some_and(|span| byte <= span.end)
            })
        {
            info["next"] = json!(["helper", task.task_id, f.name]);
            info["hint"] = json!(
                "Run next to check this private function and its dependencies independently of its caller."
            );
        }
    }
    info["task_id"] = json!(task.task_id);
    info["read_revision"] = json!(target.base_revision);
    Ok(info)
}

pub fn inspect<'a>(
    state: &State,
    drafts: impl Iterator<Item = (&'a str, &'a str)>,
    smoke: bool,
) -> Result<Vec<Json>> {
    inspect_with(state, drafts, smoke, None)
}

fn inspect_with<'a>(
    state: &State,
    drafts: impl Iterator<Item = (&'a str, &'a str)>,
    smoke: bool,
    batch: Option<&crate::modules::PreviewProofs>,
) -> Result<Vec<Json>> {
    let dir = state.preview_dir()?;
    let failed = |error: String| {
        json!({"status":"failed","error":error,"type_check":"not_run",
        "verification":"not_run","preview_compile":"not_run","smoke":{"status":"not_run"}})
    };
    let scope = state.draft_scope()?;
    let drafts = drafts
        .map(|(id, text)| {
            let task = state.task(id)?;
            let draft = match parse_draft(text, &scope) {
                Ok(file) => task
                    .split_parsed(text, &file)
                    .map_err(|e| failed(format!("{e:#}"))),
                Err(e) => {
                    let mut row = failed(String::new());
                    let path = format!("drafts/{id}.airr");
                    row["error"] = json!(crate::plan::brief::failure(
                        &mut row,
                        e.diagnostic,
                        &path,
                        text
                    ));
                    Err(row)
                }
            };
            Ok((task, text, draft))
        })
        .collect::<Result<Vec<_>>>()?;
    let mut results = vec![];
    for (t, text, draft) in &drafts {
        let check = || -> Result<Json> {
            let draft = match draft {
                Ok(draft) => draft,
                Err(row) => return Ok(row.clone()),
            };
            // Only this task's helpers supply bodies. Peers in the same seat
            // supply checked statements, exactly like the published contracts.
            let mut plan = state.plan.clone();
            let rows = plan["tasks"].as_array_mut().context("missing tasks")?;
            for peer in state.tasks.iter().filter(|p| p.worker == t.worker) {
                let proofs = drafts
                    .iter()
                    .find(|(task, ..)| task.task_id == peer.task_id)
                    .and_then(|(_, _, d)| d.as_ref().ok())
                    .map(|d| &d.private_decls)
                    .unwrap_or(&peer.private_decls);
                for proof in proofs {
                    if peer.task_id != t.task_id && proof.kind == PrivateKind::Function {
                        continue;
                    }
                    let mut row = proof.declaration(peer);
                    if peer.task_id == t.task_id {
                        row["private_body"] = json!(proof.body);
                    }
                    rows.push(row);
                }
            }
            let source = format!("{}\n{}\n}}\n", t.open(), draft.body);
            let mut result = if let Some(batch) = batch {
                batch.target(&plan.to_string(), &t.name, &source, smoke)
            } else {
                fs::write(dir.path().join("plan.json"), plan.to_string())?;
                fs::write(dir.path().join("target.airr"), source)?;
                let mut c = compiler(dir.path());
                // The nested plan preview resolves imports from its temporary
                // directory. Keep it below this disposable package workspace.
                c.env("TMPDIR", dir.path());
                c.args([
                    "plan",
                    "--offline",
                    "--tasks",
                    "plan.json",
                    "--target",
                    &t.name,
                    "--timings",
                ]);
                c.arg(if smoke { "--smoke" } else { "--used-proofs" });
                // Proposals return only the error string. Keep the goal and
                // hypotheses there, including when the entry preview fails.
                c.arg(if smoke || t.worker == "architect" {
                    "--json"
                } else {
                    "--brief"
                });
                let out = c.arg("target.airr").output()?;
                let result: Json = serde_json::from_slice(&out.stdout)
                    .with_context(|| String::from_utf8_lossy(&out.stderr).into_owned())?;
                ensure!(
                    out.status.success() || result["status"] == "failed",
                    "compiler failed"
                );
                result
            };
            if t.worker == "architect"
                && let Some(error) = result["error"].as_str()
            {
                let mut message = state.proposal_error(Layout::Preview(&t.name), error);
                if error.contains("cannot prove ensures")
                    && !error.contains(" sample ")
                    && let Some(i) = state
                        .tasks
                        .iter()
                        .position(|task| task.task_id == t.task_id)
                {
                    message.push_str(&format!(
                        "\n  Check plan.json tasks[{i}].architect_body ({}).",
                        t.name
                    ));
                }
                if let Some(hint) = result["hint"].as_str() {
                    message.push_str(&format!("\n  help: {hint}"));
                }
                result["error"] = json!(message);
            } else {
                draft.locate_failure(t, text, &mut result);
            }
            draft.locate_costs(t, text, &mut result);
            if smoke && result["status"] == "locally_checked" {
                for key in ["private_proofs", "private_functions"] {
                    for item in result
                        .get_mut(key)
                        .and_then(Json::as_array_mut)
                        .into_iter()
                        .flatten()
                    {
                        if let Some(decl) =
                            draft.private_decls.iter().find(|p| p.name == item["name"])
                        {
                            item["declaration_sha256"] = json!(decl.fingerprint());
                        }
                    }
                }
            }
            Ok(result)
        };
        let mut result = check().unwrap_or_else(|e| failed(format!("{e:#}")));
        result["task_id"] = json!(t.task_id);
        result["draft_sha256"] = json!(hash(text));
        result["kind"] = json!(t.kind);
        result["item_id"] = json!(t.item_id);
        result["name"] = json!(t.name);
        results.push(result);
    }
    Ok(results)
}
