//! Goal-directed, offline theorem lookup. A match is only a way to generate
//! candidates. The only steps returned by suggest are successful try results.
use super::{Action, Request, execute::Results};
use crate::{
    analysis::Document,
    cfg::Cfg,
    modules::{Project, RustInputs},
    workspace::Cache,
};
use airr_proof_ir::{
    Bundle, ClaimEvidence, LemmaMatch, Module, Pending, ProofOptions, ProofSource, SearchGoal,
};
use serde_json::{Value, json};
use std::collections::HashSet;
use std::path::Path;

const MAX_ROOTS: usize = 512;
const MAX_REPLAYS: usize = 24;

struct Hit {
    name: String,
    source: String,
    matched: LemmaMatch,
}

struct Catalog<'a> {
    goal: &'a SearchGoal,
    options: ProofOptions,
    hits: Vec<Hit>,
    truncated: bool,
    library_error: Option<String>,
}

impl Catalog<'_> {
    fn scan(
        &mut self,
        env: &Pending,
        names: impl IntoIterator<Item = String>,
        spell: impl Fn(&str) -> String,
        source: &str,
    ) {
        let mut checker = None;
        for name in names {
            let spelling = spell(&name);
            let Some(matched) = self.goal.match_lemma(env, &name, &spelling) else {
                continue;
            };
            let checker = checker.get_or_insert_with(|| {
                env.library_with_policy(
                    self.options.budget.unwrap_or_default(),
                    self.options.policy.clone(),
                )
            });
            if checker.check_named(&name, true).is_err() {
                continue;
            }
            self.hits.push(Hit {
                name: spelling,
                source: source.into(),
                matched,
            });
        }
    }

    fn local(&mut self, project: &Project<'_>, index: usize, doc: &Document, cwd: &Path) {
        let file = &project.modules[0].file;
        let target = project.proof_name(0, file.proofs[index].proof.name());
        let candidates = file
            .proofs
            .iter()
            .enumerate()
            .map(|(i, d)| (0, i, d.proof.name().to_owned()))
            .chain(project.imported_proofs(0));
        let mut seen = HashSet::new();
        for (owner, i, spelling) in candidates {
            if (owner, i) == (0, index) || !seen.insert((owner, i)) {
                continue;
            }
            if seen.len() > MAX_ROOTS {
                self.truncated = true;
                break;
            }
            let module = &project.modules[owner];
            let d = &module.file.proofs[i];
            if let ProofSource::Claim(c) = &d.proof
                && matches!(
                    c.evidence,
                    ClaimEvidence::Axiom | ClaimEvidence::Strategy(_)
                )
            {
                continue;
            }
            let Ok((env, name)) = project.claim_environment(owner, i) else {
                continue;
            };
            // Exclude lemmas depending on the very proof being edited.
            if env.find(&target).is_some() {
                continue;
            }
            let path = if owner == 0 {
                &doc.path
            } else {
                Path::new(module.source.as_ref())
            };
            let src = format!(
                "{}:{}:{}",
                path.strip_prefix(cwd).unwrap_or(path).display(),
                d.pos.line,
                d.pos.column
            );
            self.scan(&env, [name], |_| spelling.clone(), &src);
        }
    }

    fn installed(&mut self, project: &Project<'_>, path: &Path) -> anyhow::Result<()> {
        let mut left = MAX_ROOTS;
        for (alias, module, path) in project.proof_catalog(path)? {
            if left == 0 {
                self.truncated = true;
                break;
            }
            let source = if module.is_empty() {
                path.display().to_string()
            } else {
                format!("{module} ({})", path.display())
            };
            let spell = |name: &str| format!("{alias}::{}", name.replace('.', "::"));
            let mut visit = || -> anyhow::Result<()> {
                match path.extension().and_then(|e| e.to_str()) {
                    Some("airp") => {
                        let file = Module::open(&path)?;
                        let mut names = file
                            .entries()
                            .filter(|e| e.public && e.kind() == "theorem")
                            .map(|e| e.name.display())
                            .take(left + 1)
                            .collect::<Vec<_>>();
                        self.truncated |= names.len() > left;
                        names.truncate(left);
                        left -= names.len();
                        if !names.is_empty() {
                            self.scan(&file.load()?, names, spell, &source);
                        }
                    }
                    Some("airpi") => {
                        let file = Bundle::open(&path)?;
                        let mut names = file
                            .roots()
                            .map(|(n, _)| n.to_string())
                            .take(left + 1)
                            .collect::<Vec<_>>();
                        self.truncated |= names.len() > left;
                        names.truncate(left);
                        left -= names.len();
                        if !names.is_empty() {
                            self.scan(&file.load(&names)?, names, spell, &source);
                        }
                    }
                    _ => anyhow::bail!("expected an .airp or .airpi library"),
                }
                Ok(())
            };
            if let Err(why) = visit() {
                self.library_error
                    .get_or_insert_with(|| format!("{source}: {why:#}"));
            }
        }
        Ok(())
    }
}

impl Request {
    pub(super) fn search_proof(
        &self,
        cache: &Cache,
        doc: &Document,
        line: usize,
        column: usize,
    ) -> Value {
        let mut cfg = Cfg::editor();
        let arena = typed_arena::Arena::new();
        let mut out = Results::default();
        let source = self.goal_source(doc, &mut cfg);
        let at = cfg
            .preview
            .columns
            .generated(crate::diagnostic::Position { line, column });
        let inputs = self.proof_inputs(cache, at.line, at.column);
        let project = match source.and_then(|source| {
            Project::prepare_sources(
                &doc.path,
                Some(source),
                doc.path.display().to_string(),
                &arena,
                false,
                &cfg,
                RustInputs::Workspace {
                    inputs: &inputs,
                    module: false,
                },
                false,
            )
        }) {
            Ok(project) => project,
            Err(e) => {
                out.incomplete = true;
                let mut value = out.finish(self.action);
                value["diagnostic"] = json!({"line":e.pos.line,"column":e.pos.column,"kind":e.kind,"message":e.message});
                return value;
            }
        };
        let query = inputs.goal_query.as_ref().unwrap();
        let steps = query.steps.borrow();
        let Some((pos, _)) = steps.site else {
            return out.finish(self.action);
        };
        let pos = cfg.preview.columns.original(pos);
        let Some(index) = project.modules[0]
            .file
            .proofs
            .iter()
            .position(|d| Some(d.proof.name()) == steps.name.as_deref())
        else {
            return out.finish(self.action);
        };
        drop(steps);
        let checked = project.claim_environment(0, index);
        let Some((goal, state)) = query.lookup.take() else {
            if let Err(e) = checked {
                out.incomplete = true;
                let mut value = out.finish(self.action);
                value["diagnostic"] = json!({"line":pos.line,"column":pos.column,"kind":"ProofError","message":e.root_cause().to_string()});
                return value;
            }
            return out.finish(self.action);
        };
        let mut replay = self.replayer(cache, doc, line, column);
        let mut seen = HashSet::new();
        if self.action == Action::Suggest {
            let mut candidates = state.suggestions.clone();
            if let Some(goal) = &goal {
                candidates.extend(goal.local_steps());
            } else if !state.truncated
                && let Some(target) = state.goals.first()
            {
                // This comparison only proposes names. Replay checks the
                // actual types, including bound variables and shadowing.
                for local in &state.locals {
                    if local.ty == *target {
                        candidates.push(format!("exact({})", local.name));
                    }
                }
            }
            Self::suggestions(candidates, &mut replay, &mut seen, &mut out);
            // A chain of local implications may have no single matching
            // lemma. Ask the standard strategy, then retry its short script
            // with ordinary source resolution at the exact cursor position.
            if !out.rows.iter().any(|r| r["outcome"] == "closed") && !state.truncated {
                let mut searches = vec!["std::proof::aesop?()"];
                if state
                    .locals
                    .iter()
                    .any(|l| l.ty == "Nat" || l.ty.starts_with("List<"))
                {
                    searches.push("std::proof::aesop?(config(induction = true))");
                }
                for step in searches {
                    if seen.len() >= MAX_REPLAYS {
                        out.truncated = true;
                        break;
                    }
                    seen.insert(step.into());
                    let mut trial = replay(step.into());
                    if trial["incomplete"] == true {
                        continue;
                    }
                    let Some(row) = trial["results"].get_mut(0) else {
                        continue;
                    };
                    if row["outcome"] != "closed" {
                        continue;
                    }
                    if let Some(script) = row["proof_search"]["suggestion"].as_str() {
                        Self::suggestions([script.to_owned()], &mut replay, &mut seen, &mut out);
                    }
                    // A multi-step script cannot replace a single trial
                    // step. Keep the successful call and its checked script.
                    if !out.rows.iter().any(|r| r["outcome"] == "closed") {
                        out.rows.push(row.take());
                    }
                    break;
                }
            }
        }
        let Some(goal) = &goal else {
            if self.action == Action::Lemma {
                out.incomplete = true;
                let mut value = out.finish(self.action);
                value["diagnostic"] = json!({"line":pos.line,"column":pos.column,"kind":"ProofError",
                    "message":"proof search needs a fully determined first-order goal"});
                return value;
            }
            let mut result = self.finish_search(out, &state);
            result["local_only"] = json!(true);
            return result;
        };
        let mut catalog = Catalog {
            goal,
            options: project.proof_options(),
            hits: vec![],
            truncated: false,
            library_error: None,
        };
        if let Ok(env) = Pending::order_library() {
            catalog.scan(
                &env,
                env.declarations().map(|d| env.display_name(d.name)),
                |name| name.replace('.', "::"),
                "Init",
            );
        } else {
            catalog.library_error = Some("cannot read the built-in Init library".into());
        }
        catalog.local(&project, index, doc, &self.cwd);
        if self.action == Action::Lemma
            && let Err(why) = catalog.installed(&project, &doc.path)
        {
            catalog.library_error = Some(format!("{why:#}"));
        }
        catalog.hits.sort_by(|a, b| {
            (a.matched.premises.len(), &a.name, &a.source).cmp(&(
                b.matched.premises.len(),
                &b.name,
                &b.source,
            ))
        });
        out.truncated |= catalog.truncated;
        out.incomplete = catalog.library_error.is_some();
        if self.action == Action::Lemma {
            for hit in catalog.hits {
                out.rows.push(json!({"name":hit.name,"kind":"theorem","type":hit.matched.ty,
                    "source":hit.source,"premises":hit.matched.premises,"line":pos.line,"column":pos.column,
                    "file":doc.path.strip_prefix(&self.cwd).unwrap_or(&doc.path)}));
            }
        } else {
            let candidates = catalog.hits.into_iter().flat_map(|hit| hit.matched.steps);
            Self::suggestions(candidates, &mut replay, &mut seen, &mut out);
        }
        let mut result = self.finish_search(out, &state);
        if let Some(message) = catalog.library_error {
            result["diagnostic"] = json!({"kind":"ProofLibraryError","message":message});
        }
        result
    }

    fn suggestions(
        candidates: impl IntoIterator<Item = String>,
        replay: &mut impl FnMut(String) -> Value,
        seen: &mut HashSet<String>,
        out: &mut Results,
    ) {
        for step in candidates {
            if !seen.insert(step.clone()) {
                continue;
            }
            if seen.len() > MAX_REPLAYS {
                out.truncated = true;
                break;
            }
            let mut trial = replay(step);
            if trial["incomplete"] == true {
                continue;
            }
            let Some(row) = trial["results"].get_mut(0) else {
                continue;
            };
            if row["outcome"] == "closed" || row["outcome"] == "progress" {
                out.rows.push(row.take());
            }
        }
    }

    fn finish_search(&self, mut out: Results, state: &airr_proof_ir::ProofState) -> Value {
        if self.action == Action::Suggest {
            out.rows.sort_by_key(|r| {
                let goals = r["after"]["goals"].as_array().unwrap();
                (
                    goals
                        .iter()
                        .any(|g| g.as_str().is_some_and(|s| s.contains('?'))),
                    goals.len(),
                )
            });
            for (i, row) in out.rows.iter_mut().enumerate() {
                row["index"] = json!(i + 1);
            }
        }
        out.truncated |= out.rows.len() > self.limit;
        out.rows.truncate(self.limit);
        let mut result = out.finish(self.action);
        result["proof_state"] = json!(state);
        result
    }
}
