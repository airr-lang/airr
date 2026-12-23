use super::*;
use scheduler::Job;

fn native_handoff(config: &Config, continuing: bool) -> Option<(&str, &str)> {
    if config.mode != Mode::Native {
        return None;
    }
    let key = if continuing && config.messages.contains_key("worker-resume") {
        "worker-resume"
    } else {
        "dispatch"
    };
    config.messages.get(key).map(|body| (key, body.as_str()))
}

// Archive the embedded version once. Even after an upgrade, resume must use
// exactly the same rules as the original dispatch.
pub fn templates() -> BTreeMap<String, String> {
    macro_rules! parts {
        ($($path:literal),*)=>{BTreeMap::from([$((format!("{}.md",$path),include_str!(concat!("../prompts/",$path,".md")).into())),*])};
    }
    parts!(
        "common",
        "roles/solo",
        "roles/native",
        "roles/architect",
        "roles/worker",
        "roles/integrate",
        "tools/project",
        "tools/solo",
        "tools/dispatch",
        "tools/frozen",
        "tools/plan",
        "tools/fork",
        "tools/helper",
        "tools/recovery",
        "tools/branches",
        "tools/body",
        "resume"
    )
}

pub fn render(h: &Harness, job: &Job, continuing: bool) -> Result<Json> {
    let run = &h.run;
    let config = &run.config;
    let worker = job.agent != "architect";
    let s = archive::state(&h.db)?;
    let dynamic = s.config["dynamic"] == true;
    let inherited = dynamic && worker;
    let recovery = job.unit == "recovery";
    let helper = &job.assignment["helper"];
    let key = match (worker, continuing) {
        (false, false) => "first",
        (true, false) => "dispatch",
        (false, true) => "resume",
        (true, true) => "worker-resume",
    };
    let mut parts = vec![];
    let mut text = String::new();
    let mut push = |name: &str, body: &str| {
        parts.push(json!({"source":name,"sha256":hash(body),"bytes":body.len()}));
        text.push_str(body);
        text.push_str("\n\n");
    };
    if !recovery
        && helper.is_null()
        && let Some(message) = config.messages.get(key)
    {
        push(&format!("operator/{key}.md"), message);
    }
    // A supplied experiment brief already defines the task and role. Keep the
    // full policy and usage in the receipt, outside the OpenCode conversation.
    let brief = config.experiment.is_some()
        && matches!(config.mode, Mode::Solo | Mode::Native)
        && config.messages.contains_key(key);
    let mut names = vec![];
    if recovery {
        names.push("tools/recovery");
    } else if helper.is_object() {
        names.push("tools/helper");
    } else if inherited {
        if !continuing {
            names.push("tools/fork");
        }
    } else if !brief
        && !(dynamic && config.experiment.is_some() && config.messages.contains_key(key))
    {
        names.push("common");
        names.push(match job.unit.as_str() {
            "integrate" => "roles/integrate",
            "plan" => "roles/architect",
            "solo" => "roles/solo",
            "native" => "roles/native",
            _ => "roles/worker",
        });
    }
    // Continuing Workers and helpers inherit the first Worker turn.
    if config.frozen() && !recovery && helper.is_null() && !(inherited && continuing) {
        names.extend([
            "tools/frozen",
            if worker { "tools/body" } else { "tools/plan" },
        ]);
        if inherited {
            names.push("tools/branches");
        }
    } else if !config.frozen() {
        names.push("tools/project");
        if config.airr_solo() && run.templates.contains_key("tools/solo.md") {
            names.push("tools/solo");
        }
        if job.unit == "plan" {
            names.push("tools/dispatch");
        }
    }
    if continuing {
        names.push("resume");
    }
    for name in names {
        let path = format!("{name}.md");
        push(
            &path,
            run.templates
                .get(&path)
                .context("missing archived template")?,
        );
    }
    if config.container_shell() {
        push(
            "shell",
            "You can run shell commands in the solver container, including grep, rg and pipelines. Work in your own draft and use Galactic for publication.",
        );
    }
    if !inherited && !recovery {
        push("goal", &run.goal);
    }
    let mut handoff = None;
    if let Some((source, body)) = native_handoff(config, continuing) {
        handoff = Some(json!({"source":format!("operator/{source}.md"),
            "path":".galactic-handoff.md","sha256":hash(body),"bytes":body.len()}));
        push(
            "native handoff",
            "Ask each native subagent to read .galactic-handoff.md before starting.",
        );
    }
    let mut constraints = json!({"task_id":job.unit,"agent":job.agent,"assignment":job.assignment,"file":config.file,
        "target":config.target,"write_scope":job.files,"worker_limit":config.workers,
        "baseline_sha256":hash(serde_json::to_vec(&run.baseline)?),"revision":s.revision,
        "plan_sha256":s.plan_sha256,"spec":config.spec,"budget":config.budget,
        "remaining_seconds":config.budget.run_seconds.saturating_sub(h.elapsed()/1000),
        "usage":meter::summary(&h.db,config)?});
    if brief || dynamic {
        let seconds = constraints["remaining_seconds"].as_u64().unwrap();
        let cost = constraints["usage"]["remaining_usd"]
            .as_f64()
            .map(|n| format!(" and ${n:.2}"))
            .unwrap_or_default();
        push(
            "budget",
            &format!("Remaining budget is {seconds} seconds{cost}."),
        );
    }
    let mut child_results = None;
    if dynamic {
        let mut summary = json!({"agent":job.agent,"task_id":job.unit,"assignment":job.assignment});
        if !worker && !recovery {
            summary["spec"] = json!(&config.spec);
            summary["worker_limit"] = json!(config.workers);
        } else if worker && continuing {
            if helper.is_null() {
                let tasks: Vec<_> = job.assignment["tasks"]
                    .as_array()
                    .context("missing tasks")?
                    .iter()
                    .map(|t| json!({"task_id":t["task_id"],"name":t["name"]}))
                    .collect();
                summary["assignment"] = json!({"tasks":tasks,"prefix":job.assignment["prefix"]});
            }
            if let Some(msg) = branches::guidance(&h.db, &job.agent)? {
                summary["architect_instructions"] = json!(msg);
                constraints["architect_instructions"] = json!(msg);
            }
            let children = branches::children(&h.db, &job.agent)?;
            if !children.is_empty() {
                let note = if children.iter().any(|child| child["status"] == "confirming") {
                    "A seat opened during join. Use confirm or cancel for every offer now, then end this turn to release the borrowed seat."
                } else {
                    "Children returned. Inspect the candidates and adopt what you need."
                };
                push("children", &format!("{note}\n{}", json!(children)));
                child_results = Some(json!(children));
            }
        }
        if helper.is_object() {
            summary = json!({"agent":job.agent,"task_id":helper["task"],"owner":helper["owner"],"prefix":helper["prefix"],"goal":helper["goal"],"depth":helper["depth"]});
        }
        push("assignment", &summary.to_string());
    } else if !brief {
        push("assignment", &serde_json::to_string(&constraints)?);
    }
    if let Some(e) = &config.experiment
        && !worker
        && !config.frozen()
    {
        let mut delivery = format!("Draft paths {}.", json!(e.files));
        if let [lang] = e.final_languages.as_slice() {
            delivery.push_str(&format!(
                " Finish with your final version in {}.",
                e.files[lang]
            ));
        } else {
            delivery.push_str(&format!(
                " Select one of {} by writing submission.json such as {}.",
                json!(e.final_languages),
                json!({"language":e.final_languages[0]})
            ));
        }
        push("delivery", &delivery);
    }
    if continuing {
        let last:Option<String>=h.db.query_row("SELECT detail FROM events WHERE agent=? AND status IN ('failed','rejected','blocked','incomplete') ORDER BY seq DESC LIMIT 1",[&job.agent],|r|r.get(0)).optional()?;
        let feedback = json!({"last":last,"checks":run.checks,"previous_error":run.error});
        push(
            "diagnostics",
            &feedback.to_string().chars().take(16384).collect::<String>(),
        );
    }
    let permissions =
        driver::select(config.driver())?.permissions(config, job, &h.draft(&job.agent));
    let mut message = json!({"version":1,"sources":parts,"sha256":hash(&text),"text":text,
        "permissions":permissions,"handoff":handoff,"agent":job.agent,"continuing":continuing});
    if brief || dynamic {
        message["assignment"] = constraints;
    }
    if let Some(guide) = config.guide() {
        message["guide"] =
            json!({"source":"operator/guide.md","sha256":hash(guide),"bytes":guide.len()});
    }
    if let Some(results) = child_results {
        message["children"] = results;
    }
    Ok(message)
}

pub fn preview(h: &Harness) -> Result<Json> {
    let jobs = scheduler::pending(h)?;
    let mut messages = vec![];
    for job in &jobs {
        messages.push(render(h, job, scheduler::previous(h, job)?.is_some())?);
    }
    Ok(
        json!({"driver":h.run.config.driver(),"mode":h.run.config.mode,"messages":messages,
        "policy":h.run.config.policy()}),
    )
}

pub fn save(h: &Harness, id: &str, job: &Job, continuing: bool, version: &str) -> Result<String> {
    let mut message = render(h, job, continuing)?;
    if let Some((_, body)) = native_handoff(&h.run.config, continuing) {
        write(h.draft(&job.agent).join(".galactic-handoff.md"), body)?;
    }
    let text = message["text"].take().as_str().unwrap().to_owned();
    message.as_object_mut().unwrap().remove("text");
    message["driver"] = json!(h.run.config.driver());
    message["cli_version"] = json!(version);
    let base = h.root.join("messages").join(id);
    write(base.with_extension("md"), &text)?;
    write(
        base.with_extension("json"),
        serde_json::to_vec_pretty(&message)?,
    )?;
    Ok(text)
}
