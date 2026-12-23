//! An operator owns the queue. OpenCode native delegation never enters it.
//! Project assignments are disjoint file sets. Frozen assignments come from
//! the existing publisher and keep its body/version/dependency checks.
use super::*;
use driver::{Driver, End, Notice, Session, Turn};
use std::collections::VecDeque;

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Assignment {
    goal: String,
    files: Vec<String>,
}

#[derive(Serialize, Deserialize)]
struct Dispatch {
    base: Tree,
    assignments: Vec<Assignment>,
}

pub struct Job {
    pub agent: String,
    pub unit: String,
    pub files: Vec<String>,
    pub assignment: Json,
}

fn dispatch(h: &Harness) -> Result<Option<Dispatch>> {
    let raw: Option<String> =
        h.db.query_row(
            "SELECT detail FROM events WHERE method='team' AND status='dispatched'",
            [],
            |r| r.get(0),
        )
        .optional()?;
    Ok(raw.map(|s| serde_json::from_str(&s)).transpose()?)
}

fn plan(h: &Harness) -> Result<Dispatch> {
    let assignments: Vec<Assignment> =
        read(h.draft("architect").join("team.json")).context("blocked: expected team.json")?;
    let base = h.snapshot("architect", "dispatch")?;
    tree::validate(&h.run.baseline, &base, &h.run.config)?;
    let mut owners = BTreeSet::new();
    ensure!(assignments.len() <= 256, "too many assignments");
    for task in &assignments {
        ensure!(
            !task.goal.trim().is_empty() && !task.files.is_empty(),
            "empty assignment"
        );
        for name in &task.files {
            tree::relative(name)?;
            ensure!(
                tree::writable(&h.run.config, name) && owners.insert(name),
                "invalid or overlapping write scope: {name}"
            );
        }
    }
    let frozen = Dispatch { base, assignments };
    h.event("architect", "team", "dispatched", &json!(frozen))?;
    Ok(frozen)
}

fn merge(h: &Harness, job: &Job, files: &Tree) -> Result<()> {
    let dispatch = dispatch(h)?.context("missing dispatch")?;
    let dir = h.draft("architect");
    let current = tree::capture(&h.root, &dir, &h.run.config, false)?;
    tree::validate(&dispatch.base, files, &h.run.config)?;
    let mut changes = Tree::new();
    for name in tree::changed(&dispatch.base, files) {
        ensure!(
            job.files.iter().any(|f| f == name),
            "worker changed unassigned {name}"
        );
        ensure!(
            current.get(name) == dispatch.base.get(name) || current.get(name) == files.get(name),
            "integration conflict in {name}"
        );
        changes.insert(name.to_owned(), files[name].clone());
    }
    tree::materialize(&h.root, &dir, &changes)?;
    h.snapshot("architect", "merge")?;
    h.event(
        &job.agent,
        "merge",
        "published",
        &json!({"unit":job.unit,"files":changes}),
    )?;
    Ok(())
}

// Experiment drafts are private to each seat. Their writable scope can be
// larger than the single entry file selected for delivery.
fn experiment_scope(config: &Config) -> Vec<String> {
    match &config.experiment {
        None => Vec::new(),
        Some(e) if config.writable.is_empty() => e.files.values().cloned().collect(),
        Some(_) => config.writable.clone(),
    }
}

// Advice and lexical references are context, never evidence of a proof dependency.
pub(super) fn worker_job(config: &Config, s: &State, worker: &str) -> Result<Job> {
    let tasks = s
        .tasks
        .iter()
        .filter(|t| t.worker == worker && t.report.is_none())
        .collect::<Vec<_>>();
    let files = tasks
        .iter()
        .map(|t| format!("drafts/{}.airr", t.task_id))
        .chain(experiment_scope(config))
        .collect();
    let mut assignment = json!({"prefix":format!("w{}_",&worker[7..])});
    if s.config["dynamic"] == true {
        let rows = s.plan["tasks"].as_array().context("missing tasks")?;
        let row = |task: &Task| {
            rows.iter()
                .find(|r| r["name"] == task.name)
                .context("missing contract")
        };
        let refers = |r: &Json, name: &str| {
            ["head", "hint", "obligation"]
                .iter()
                .filter_map(|k| r[*k].as_str())
                .any(|v| {
                    v.split(|c: char| c != '_' && !c.is_alphanumeric())
                        .any(|w| w == name)
                })
                || r["depends_on"]
                    .as_array()
                    .is_some_and(|deps| deps.iter().any(|d| d == name))
        };
        let mut own = vec![];
        let mut related = vec![];
        for t in &s.tasks {
            let r = row(t)?;
            if t.worker == worker && t.report.is_none() {
                let mut info = json!({"task_id":t.task_id,"worker":worker});
                for key in ["name", "group", "head", "budget", "obligation", "hint"] {
                    if let Some(v) = r.get(key) {
                        info[key] = v.clone();
                    }
                }
                own.push(info);
            } else if tasks
                .iter()
                .any(|k| refers(r, &k.name) || row(k).is_ok_and(|r| refers(r, &t.name)))
            {
                let mut head = t.head.trim_start();
                while head.starts_with("#[plan(") || head.starts_with("#[work(") {
                    let Some((_, tail)) = head.split_once(")]") else {
                        break;
                    };
                    head = tail.trim_start();
                }
                related.push(json!({"task_id":t.task_id,"name":t.name,"head":head}));
            }
        }
        assignment["tasks"] = json!(own);
        assignment["contracts"] = json!(related);
    } else {
        assignment["tasks"] = json!(tasks);
        assignment["contracts"] = s.plan["tasks"].clone();
    }
    Ok(Job {
        agent: worker.into(),
        unit: worker.into(),
        files,
        assignment,
    })
}

pub fn pending(h: &Harness) -> Result<Vec<Job>> {
    let config = &h.run.config;
    let s = archive::state(&h.db)?;
    let architect = |unit: &str, assignment: Json| {
        let files = if config.frozen() || config.experiment.is_some() {
            experiment_scope(config)
        } else if !config.writable.is_empty() {
            config.writable.clone()
        } else {
            vec!["*.airr".into(), "*.rs".into()]
        };
        vec![Job {
            agent: "architect".into(),
            unit: unit.into(),
            files,
            assignment,
        }]
    };
    if config.frozen() {
        return match s.phase.as_str() {
            "sealed" => Ok(vec![]),
            "planning" | "proposed" => {
                Ok(architect("plan", json!({"phase":s.phase,"plan":s.plan})))
            }
            "dispatched" => {
                let mut jobs = vec![];
                for worker in s
                    .tasks
                    .iter()
                    .filter(|t| t.report.is_none())
                    .map(|t| &t.worker)
                    .collect::<BTreeSet<_>>()
                {
                    jobs.push(worker_job(config, &s, worker)?);
                }
                Ok(jobs)
            }
            _ => bail!("blocked: publisher phase {}", s.phase),
        };
    }
    match config.mode {
        Mode::Solo => Ok(architect("solo", Json::Null)),
        Mode::Native => Ok(architect("native", Json::Null)),
        Mode::Galactic => {
            let Some(d) = dispatch(h)? else {
                return Ok(architect("plan", Json::Null));
            };
            let mut jobs = vec![];
            for (i, task) in d.assignments.iter().enumerate() {
                let agent = format!("worker-{:03}", i + 1);
                if !h.db.query_row("SELECT EXISTS(SELECT 1 FROM events WHERE agent=? AND method='merge' AND status='published')",
                    [&agent],|r|r.get::<_,bool>(0))? {
                    jobs.push(Job{agent:agent.clone(),unit:agent,files:task.files.clone(),assignment:json!(task)});
                }
            }
            if jobs.is_empty() {
                jobs = architect("integrate", json!(d.assignments));
            }
            Ok(jobs)
        }
    }
}

pub fn previous(h: &Harness, job: &Job) -> Result<Option<String>> {
    Ok(h.db
        .query_row(
            "SELECT id FROM jobs WHERE unit=? ORDER BY rowid DESC LIMIT 1",
            [&job.unit],
            |r| r.get(0),
        )
        .optional()?)
}

fn session(h: &Harness, agent: &str) -> Result<Option<String>> {
    Ok(h.db.query_row("SELECT session FROM jobs WHERE agent=? AND session IS NOT NULL ORDER BY rowid DESC LIMIT 1",
        [agent],|r|r.get(0)).optional()?)
}

struct Active {
    job: Job,
    id: String,
    start: u64,
    cli: Box<dyn Session>,
}

fn launch(h: &Harness, driver: &dyn Driver, version: &str, job: Job) -> Result<Active> {
    meter::check(h, &job.agent)?;
    let config = &h.run.config;
    let prior = job.unit == "recovery" || previous(h, &job)?.is_some();
    let cwd = h.draft(&job.agent);
    if job.agent != "architect" && !prior && job.assignment["helper"].is_null() {
        let base = dispatch(h)?
            .map(|d| d.base)
            .unwrap_or_else(|| h.run.baseline.clone());
        tree::materialize(&h.root, &cwd, &base)?;
    }
    let n = h.db.query_row(
        "SELECT count(*) FROM jobs WHERE agent=?",
        [&job.agent],
        |r| r.get::<_, i64>(0),
    )? + 1;
    let id = format!("{}-1-{n}", job.agent);
    let caps = driver.capabilities();
    let parent = if job.agent != "architect" && config.fork && caps.fork && !prior {
        if let Some(s) = job.assignment["helper"]["session"].as_str() {
            Some(s.to_owned())
        } else {
            session(h, "architect")?
        }
    } else {
        None
    };
    let resume = if caps.resume {
        session(h, &job.agent)?
    } else {
        None
    };
    if cwd.join("blocked.md").is_file() {
        fs::rename(
            cwd.join("blocked.md"),
            h.root.join("messages").join(format!("{id}.blocked.md")),
        )?;
    }
    let prompt = prompts::save(h, &id, &job, prior, version)?;
    let model = config
        .model_profile
        .as_ref()
        .map(|p| &p.name)
        .or(config.model.as_ref());
    let start = h.elapsed();
    let tx = h.db.unchecked_transaction()?;
    tx.execute(
        "INSERT INTO jobs(id,unit,agent,at_ms) VALUES(?,?,?,?)",
        params![id, job.unit, job.agent, start as i64],
    )?;
    tx.execute(
        "INSERT INTO attempts(id,role,model,budget,status) VALUES(?,?,?,?,'starting')",
        params![id, job.agent, model, serde_json::to_string(&config.budget)?],
    )?;
    h.event(
        &job.agent,
        "attempt",
        "starting",
        &json!({"attempt":id,"unit":job.unit,"model":model,
        "message":format!("messages/{id}.md"),"sha256":hash(&prompt),"elapsed_ms":start,
        "resume":resume,"fork":parent,"parent":job.assignment["helper"]["parent"],"driver":caps.name,"cli_version":version}),
    )?;
    if h.dynamic && job.agent != "architect" {
        let borrowed = tx.query_row(
            "SELECT EXISTS(SELECT 1 FROM branches WHERE parent=? AND status='confirming')",
            [&job.agent],
            |r| r.get::<_, bool>(0),
        )?;
        if !borrowed {
            tx.execute("DELETE FROM waiting WHERE agent=?", [&job.agent])?;
            tx.execute("DELETE FROM guidance WHERE agent=?", [&job.agent])?;
        }
        if job.assignment["helper"].is_object() {
            ensure!(tx.execute("UPDATE branches SET status='running' WHERE agent=? AND status IN ('queued','running')",[&job.agent])?==1,"branch cancelled");
        }
    }
    tx.commit()?;
    let turn = Turn {
        id: &id,
        job: &job,
        cwd,
        root: &h.root,
        config,
        prompt: &prompt,
        session: resume,
        parent,
    };
    let cli = match driver.start(turn) {
        Ok(cli) => cli,
        Err(why) => {
            let tx = h.db.unchecked_transaction()?;
            tx.execute("UPDATE attempts SET status='not_started' WHERE id=?", [&id])?;
            h.event(
                &job.agent,
                "attempt",
                "not_started",
                &json!({"attempt":id,"error":why.to_string()}),
            )?;
            tx.commit()?;
            return Err(why);
        }
    };
    let tx = h.db.unchecked_transaction()?;
    tx.execute("UPDATE jobs SET pid=? WHERE id=?", params![cli.pid(), id])?;
    tx.execute("UPDATE attempts SET status='running' WHERE id=?", [&id])?;
    tx.commit()?;
    Ok(Active {
        job,
        id,
        start,
        cli,
    })
}

impl Active {
    fn poll(&mut self, h: &Harness) -> Result<Option<End>> {
        let mut events = vec![];
        let result = self.cli.poll(&mut events);
        for event in events {
            let agent = &self.job.agent;
            match event {
                Notice::Session(s) => {
                    let changed = h.db.execute(
                        "UPDATE jobs SET session=? WHERE id=? AND session IS NULL",
                        params![s, self.id],
                    )?;
                    if changed == 0 {
                        ensure!(
                            h.db.query_row(
                                "SELECT session=? FROM jobs WHERE id=?",
                                params![s, self.id],
                                |r| r.get::<_, bool>(0)
                            )?,
                            "session disagrees with the recorded native fork boundary"
                        );
                    }
                }
                Notice::Step {
                    session,
                    message,
                    tokens,
                } => meter::charge(h, agent, &self.id, &session, &message, tokens)?,
                Notice::Progress { kind, detail } => {
                    h.event(
                        agent,
                        h.run.config.driver(),
                        &kind,
                        &json!({"attempt":self.id,"event":detail,"elapsed_ms":h.elapsed()}),
                    )?;
                }
            }
        }
        let end = result?;
        meter::check(h, &self.job.agent)?;
        ensure!(
            h.elapsed() - self.start < h.run.config.budget.turn_seconds.saturating_mul(1000),
            "budget reached: turn_seconds"
        );
        Ok(end)
    }

    fn finish(&mut self, h: &mut Harness, mut end: End) -> Result<()> {
        self.cli.cancel();
        let id = &self.id;
        let agent = &self.job.agent;
        let now = h.elapsed();
        let mut record = meter::attempt(h, id, end.metered)?;
        if end.success
            && (h.run.config.budget.metered() || end.handoff_boundary.is_some())
            && record["step_usage_complete"] != true
        {
            end.success = false;
            end.reason = Some("budget stopped: unknown_usage".into());
        }
        let decision = if self.job.unit == "recovery" && end.success {
            recovery::finish(h, &self.job, id)
        } else {
            Ok(())
        };
        let status = if end.success {
            "finished"
        } else {
            "incomplete"
        };
        record["attempt"] = json!(id);
        record["session"] = json!(session(h, agent)?);
        if let Some(boundary) = end.handoff_boundary {
            record["handoff_boundary"] = json!(boundary);
        }
        record["children"] = json!(end.children);
        record["start_ms"] = json!(self.start);
        record["end_ms"] = json!(now);
        record["run_started_s"] = json!(self.start as f64 / 1000.);
        record["run_elapsed_s"] = json!(now as f64 / 1000.);
        record["elapsed_s"] = json!((now - self.start) as f64 / 1000.);
        record["stop_reason"] = json!(end.reason);
        let tx = h.db.unchecked_transaction()?;
        tx.execute(
            "UPDATE attempts SET status=?,estimated_usd=?,usage=? WHERE id=?",
            params![
                status,
                record["estimated_inference_usd"].as_f64(),
                record.to_string(),
                id
            ],
        )?;
        tx.execute("UPDATE jobs SET pid=NULL WHERE id=?", [id])?;
        h.run.elapsed_ms = now;
        h.save()?;
        h.event(agent, "attempt", status, &record)?;
        tx.commit()?;
        if h.dynamic && agent != "architect" {
            branches::finish(h, &self.job, end.success)?;
            if !end.success
                && self.job.assignment["helper"].is_object()
                && record["step_usage_complete"] == true
            {
                h.snapshot(agent, status)?;
                return Ok(());
            }
        }
        if !end.success {
            h.snapshot(agent, status)?;
            bail!("{}", end.reason.as_deref().unwrap_or("driver failed"));
        }
        decision?;
        collect(h, &self.job)
    }
}

fn collect(h: &Harness, job: &Job) -> Result<()> {
    let agent = &job.agent;
    let files = h.snapshot(agent, "finished")?;
    let blocked = h.draft(agent).join("blocked.md");
    if blocked.is_file() {
        let why = fs::read_to_string(blocked)?;
        h.event(agent, "progress", "blocked", &json!({"reason":why}))?;
        bail!("blocked: {agent}: {why}");
    }
    if agent != "architect" && !h.run.config.frozen() {
        merge(h, job, &files)?;
    }
    Ok(())
}

// A crash can land after the CLI's exit was recorded but before a merge
// or final check. Only a *subsequent* failure/blocked result calls for a
// new turn. Contract tasks have their own transactional publication record.
fn completed(h: &Harness, job: &Job) -> Result<bool> {
    if h.run.config.frozen() {
        return Ok(false);
    }
    Ok(h.db.query_row(
        "SELECT EXISTS(
        SELECT 1 FROM jobs j JOIN events e ON json_extract(e.detail,'$.attempt')=j.id
        WHERE j.unit=? AND e.method='attempt' AND e.status='finished' AND
        e.seq>coalesce((SELECT max(seq) FROM events WHERE method='run' AND status!='running'),0))",
        [&job.unit],
        |r| r.get(0),
    )?)
}

fn batch(h: &mut Harness, driver: &dyn Driver, version: &str, jobs: Vec<Job>) -> Result<()> {
    let dynamic = h.dynamic && jobs.first().is_some_and(|j| j.agent != "architect");
    let mut queue = VecDeque::new();
    for job in jobs {
        if !dynamic || !branches::waiting(&h.db, &job.agent)? {
            queue.push_back(job);
        }
    }
    let mut active: Vec<Active> = vec![];
    let mut failure = None;
    let mut last_save = h.elapsed();
    loop {
        let architect = dynamic && active.iter().any(|a| a.job.unit == "recovery");
        let slots = h.run.config.workers.max(1) + usize::from(architect);
        while active.len() < slots {
            let next = if !queue.is_empty() {
                queue.pop_front()
            } else if dynamic && failure.is_none() {
                branches::next(h, slots - active.len())?
            } else {
                None
            };
            let Some(job) = next else { break };
            if completed(h, &job)? {
                h.event(
                    &job.agent,
                    "recovery",
                    "collected",
                    &json!({"unit":job.unit}),
                )?;
                collect(h, &job)?;
                continue;
            }
            match launch(h, driver, version, job) {
                Ok(turn) => active.push(turn),
                Err(why) => {
                    failure = Some(why);
                    queue.clear();
                    break;
                }
            }
        }
        if dynamic
            && !architect
            && failure.is_none()
            && let Some(job) = recovery::next(h, active.is_empty())?
        {
            match launch(h, driver, version, job) {
                Ok(turn) => active.push(turn),
                Err(why) => failure = Some(why),
            }
        }
        if active.is_empty() {
            break;
        }
        for i in (0..active.len()).rev() {
            let end = match active[i].poll(h) {
                Ok(None) => continue,
                Ok(Some(end)) => end,
                Err(why) => End {
                    reason: Some(format!("{why:#}")),
                    ..End::default()
                },
            };
            let mut turn = active.swap_remove(i);
            if let Err(why) = turn.finish(h, end) {
                failure.get_or_insert(why);
            }
        }
        if h.elapsed() - last_save >= 1000 {
            if dynamic {
                branches::expire(h)?;
            }
            last_save = h.elapsed();
            h.run.elapsed_ms = last_save;
            h.save()?;
        }
        if !active.is_empty() {
            std::thread::sleep(Duration::from_millis(25));
        }
    }
    if let Some(why) = failure {
        return Err(why);
    }
    Ok(())
}

pub fn run(h: &mut Harness, publisher: Option<Archive>) -> Result<()> {
    // Refuse to race an orphaned CLI after a publisher crash. Never infer
    // permission to kill a process based on a stored numeric PID.
    for pid in
        h.db.prepare("SELECT pid FROM jobs WHERE pid IS NOT NULL")?
            .query_map([], |r| r.get::<_, u32>(0))?
    {
        let pid = pid?;
        ensure!(
            !Path::new(&format!("/proc/{pid}")).exists(),
            "previous CLI process {pid} is still present"
        );
    }
    let driver = driver::select(h.run.config.driver())?;
    let version = driver.version(&h.root)?;
    let bin = h.root.join("bin");
    fs::create_dir_all(&bin)?;
    link(&bin.join("airr"), &std::env::current_exe()?)?;
    let frozen = publisher.is_some();
    if let Some(mut archive) = publisher {
        let mut package = h.draft("architect");
        if h.root.join("AirR.toml").is_file() {
            package = h.root.clone();
        } else if let Some(e) = &h.run.config.experiment {
            let source = tree::path(&package, &e.files["airr"])?;
            if let Some(dir) = source.parent().filter(|dir| dir.is_dir()) {
                package = dir.to_owned();
            }
        }
        archive.state.preview_root = Some(package);
        if archive.state.config["dynamic"] == true {
            branches::recover(&archive)?;
        }
        server::managed(archive)?;
    }
    loop {
        let jobs = pending(h)?;
        let Some(first) = jobs.first() else {
            break;
        };
        let phase = first.unit.clone();
        let worker = first.agent != "architect";
        batch(h, driver, &version, jobs)?;
        if frozen {
            let state = archive::state(&h.db)?;
            if state.phase == "sealed" {
                break;
            }
            ensure!(
                !worker && state.phase == "dispatched",
                "blocked: unresolved assignments in {}",
                state.phase
            );
        } else if phase == "plan" {
            if plan(h)?.assignments.is_empty() {
                break;
            }
        } else if !worker {
            break;
        }
    }
    Ok(())
}
