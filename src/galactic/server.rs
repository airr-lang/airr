use super::*;
use archive::Archive;
use harness::{branches, drafts};
use model::field;
use wire::Envelope;

struct Server {
    archive: Archive,
    candidates: locate::Candidates,
    in_flight: BTreeSet<String>,
    tested: BTreeMap<String, Arc<reuse::Tested>>,
}

fn initialize(args: &mut Vec<String>) -> Result<Option<State>> {
    let Some(file) = option(args, "--spec")? else {
        return Ok(None);
    };
    let spec: Json = read(file)?;
    for key in ["entry", "head", "budget"] {
        field(&spec, key)?;
    }
    ensure!(spec["shared"].is_string(), "missing frozen definitions");
    crate::plan::frozen_entries(&spec).map_err(anyhow::Error::msg)?;
    let config = option(args, "--config")?
        .map(read::<Json>)
        .transpose()?
        .unwrap_or(json!({}));
    ensure!(
        config["dispatch_by"].as_str().unwrap_or("architect") == "architect",
        "only the architect can dispatch"
    );
    let reviews = config["budget"].get("reviews");
    ensure!(
        reviews.is_none_or(Json::is_u64),
        "expected a nonnegative review limit"
    );
    let required = usize::from(reviews.and_then(Json::as_u64) != Some(0));
    ensure!(
        config["reviewers"].is_null()
            || config["reviewers"]
                .as_array()
                .is_some_and(|v| v.len() == required),
        "reviewer count does not match the review budget"
    );
    Ok(Some(State {
        run_id: nonce::<12>()?,
        phase: "planning".into(),
        status: "incomplete".into(),
        spec_sha256: hash(spec.to_string()),
        budget_sha256: hash(json!([spec["budget"], config["budget"]]).to_string()),
        source_sha256: hash(""),
        config,
        spec,
        ..State::default()
    }))
}

pub fn serve(mut args: Vec<String>) -> Result<()> {
    let path = PathBuf::from(option(&mut args, "--run-dir")?.context("expected --run-dir")?);
    let init = initialize(&mut args)?;
    let reuse = option(&mut args, "--reuse")?;
    ensure!(args.is_empty(), "{HELP}");
    let archive = Archive::open(&path, init)?;
    ensure!(
        !harness::managed(&archive.db),
        "use resume for a managed run"
    );
    let (listener, server) = bind(archive, reuse)?;
    println!(
        "{}",
        json!({"socket":server.archive.root.join("galactic.sock"),"run_id":server.archive.state.run_id})
    );
    listen(listener, server)
}

// Bind and install all capabilities before the first CLI can issue a request.
pub(super) fn managed(archive: Archive) -> Result<()> {
    let (listener, server) = bind(archive, None)?;
    std::thread::Builder::new().spawn(move || {
        if let Err(why) = listen(listener, server) {
            eprintln!("Galactic publisher stopped: {why:#}");
        }
    })?;
    Ok(())
}

fn bind(archive: Archive, reuse: Option<String>) -> Result<(UnixListener, Server)> {
    let mut server = Server {
        archive,
        candidates: Default::default(),
        in_flight: BTreeSet::new(),
        tested: BTreeMap::new(),
    };
    if let Some(old) = reuse {
        server.reuse(Path::new(&old))?;
    }
    server.install()?;
    let socket = server.archive.root.join("galactic.sock");
    if socket.exists() {
        fs::remove_file(&socket)?;
    }
    let listener = wire::socket(&socket, |p| UnixListener::bind(p))?;
    fs::set_permissions(&socket, fs::Permissions::from_mode(0o600))?;
    Ok((listener, server))
}

fn listen(listener: UnixListener, server: Server) -> Result<()> {
    let shared = Arc::new(Mutex::new(server));
    for connection in listener.incoming() {
        let mut stream = connection?;
        let shared = shared.clone();
        stream.set_read_timeout(Some(Duration::from_secs(10)))?;
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn(move || {
                let reply = wire::receive::<Envelope>(&mut stream)
                    .and_then(|env| handle(&shared, env))
                    .unwrap_or_else(
                        |e| json!({"version":1,"status":"rejected","error":format!("{e:#}")}),
                    );
                let _ = wire::send(&mut stream, &reply);
            })?;
    }
    Ok(())
}

impl Server {
    fn install(&self) -> Result<()> {
        let a = &self.archive;
        let s = &a.state;
        client::install(&a.root, &a.db, s, "architect", 1)?;
        // A direct finish archives a plan, but never opens a review session.
        if s.needs_review() && (s.phase == "proposed" || s.review.is_some()) {
            a.db.execute(
                "UPDATE sessions SET active=0 WHERE agent='reviewer' AND session_id!=?",
                [format!("reviewer-{}", s.plan_version)],
            )?;
            client::install(&a.root, &a.db, s, "reviewer", s.plan_version)?;
        }
        if s.decision.is_some() && s.phase != "stopped" {
            for w in s
                .tasks
                .iter()
                .map(|t| &t.worker)
                .filter(|w| *w != "architect")
                .collect::<BTreeSet<_>>()
            {
                client::install(&a.root, &a.db, s, w, 1)?;
            }
        }
        if s.config["dynamic"] == true && s.phase == "dispatched" {
            drafts::dispatch(a)?;
        }
        Ok(())
    }

    fn reuse(&mut self, old: &Path) -> Result<()> {
        let db = archive::database(old)?;
        let prior = archive::state(&db)?;
        let a = &mut self.archive;
        ensure!(
            a.state.revision == 0
                && prior.spec == a.state.spec
                && prior.config["budget"] == a.state.config["budget"]
                && prior.spec_sha256 == a.state.spec_sha256
                && prior.budget_sha256 == a.state.budget_sha256,
            "incompatible reuse"
        );
        // A composed proposal runs code during smoke. Check the original
        // plan and all required decisions before replaying that proposal.
        ensure!(
            prior.plan_sha256 == hash(prior.plan.to_string()) && prior.run_id != a.state.run_id,
            "plan digest changed, submit for review"
        );
        for (method, value) in [("review", &prior.review), ("dispatch", &prior.decision)] {
            if method == "review" && !a.state.needs_review() {
                ensure!(value.is_none(), "unexpected review for a direct dispatch");
                continue;
            }
            let item = value.as_ref().context("no recorded authorization")?;
            ensure!(
                item["run_id"] == prior.run_id
                    && item["plan_version"] == prior.plan_version
                    && item["plan_sha256"] == prior.plan_sha256,
                "stale approval"
            );
            let detail:String=db.query_row(
                "SELECT detail FROM events WHERE status='published' AND method=? AND request_id=? AND agent=?",
                params![method,field(item,"request_id")?,if method=="review" {"reviewer"}else{"architect"}],
                |r|r.get(0)).with_context(||format!("missing original {method} event"))?;
            ensure!(
                serde_json::from_str::<Json>(&detail)?["record"] == *item,
                "changed {method} record"
            );
        }
        let mut s = a.state.clone();
        s.propose(prior.plan.clone())?;
        ensure!(
            prior.plan_sha256 == s.plan_sha256,
            "plan digest changed, submit for review"
        );
        s.review = prior.review;
        s.decision = prior.decision;
        s.phase = "dispatched".into();
        let req = Request {
            version: 1,
            method: "dispatch".into(),
            request_id: nonce::<12>()?,
            run_id: s.run_id.clone(),
            session_id: "operator".into(),
            plan_version: 1,
            plan_sha256: s.plan_sha256.clone(),
            targets: vec![],
            data: json!({"origin":prior.run_id}),
        };
        a.register("operator", &req)?;
        a.finish(
            "operator",
            &req,
            s,
            json!({"status":"published","origin":prior.run_id}),
            true,
        )?;
        Ok(())
    }

    fn auth(&self, env: &Envelope) -> Result<String> {
        let r = &env.request;
        if self.archive.state.config["managed"] == true {
            let id = env.attempt.as_deref().context("missing active attempt")?;
            ensure!(
                self.archive.db.query_row(
                    "SELECT EXISTS(SELECT 1 FROM attempts a JOIN sessions s ON a.role=s.agent
                WHERE a.id=? AND s.session_id=? AND a.status='running')",
                    params![id, r.session_id],
                    |row| row.get::<_, bool>(0)
                )?,
                "expired attempt"
            );
        }
        ensure!(
            r.version == 1 && r.run_id == self.archive.state.run_id,
            "wrong protocol or run"
        );
        ensure!(
            !r.request_id.is_empty() && r.request_id.len() <= 128,
            "invalid request ID"
        );
        self.archive
            .db
            .query_row(
                "SELECT agent FROM sessions WHERE session_id=? AND token_hash=? AND active=1",
                params![r.session_id, hash(&env.credential)],
                |row| row.get(0),
            )
            .context("invalid session")
    }
}

fn handle(shared: &Mutex<Server>, env: Envelope) -> Result<Json> {
    let mut server = shared.lock().unwrap();
    let agent = server.auth(&env)?;
    let r = &env.request;
    if let Some(prior) = server.archive.register(&agent, r)? {
        return Ok(prior);
    }
    if !server.in_flight.insert(r.request_id.clone()) {
        return Ok(json!({"version":1,"status":"submitted","request_id":r.request_id}));
    }
    let start = Instant::now();
    let mut tested = None;
    let mut reused = None;
    let dynamic = server.archive.state.config["dynamic"] == true && agent.starts_with("worker-");
    let mut adoption = None;
    let mut versions = json!({});
    let validated = if dynamic && r.method == "adopt" {
        let prepared = serde_json::from_value::<Vec<String>>(r.data["args"].clone())
            .map_err(anyhow::Error::from)
            .and_then(|args| branches::Adoption::prepare(&server.archive, &agent, &args));
        let state = server.archive.state.clone();
        drop(server);
        let result = prepared.and_then(|change| {
            let merged = change.check(&state, r)?;
            adoption = Some((change, merged));
            Ok(vec![])
        });
        server = shared.lock().unwrap();
        result
    } else if matches!(
        r.method.as_str(),
        "submit" | "repair" | "test" | "check" | "query"
    ) {
        let state = server.archive.state.clone();
        let ready = validate(&server.archive, &agent, r).and_then(|_| {
            if dynamic {
                for t in &r.targets {
                    let version = drafts::save(
                        &server.archive,
                        &agent,
                        &t.task_id,
                        &r.method,
                        Some(t),
                        Some(&r.request_id),
                        None,
                    )?;
                    versions[&t.task_id] = json!(version.version);
                }
            }
            Ok(())
        });
        let prior = server.tested.get(&agent).cloned();
        drop(server);
        let result = ready.and_then(|_| {
            if r.method == "query" {
                model::proof_query(&state, r).map(|row| vec![row])
            } else {
                let key = if r.method == "test" || (r.method == "submit" && prior.is_some()) {
                    reuse::key(&state, &agent, r)
                } else {
                    None
                };
                if r.method == "submit"
                    && let Some(entry) = prior.filter(|e| e.matches(key.as_deref()))
                {
                    reused = Some(
                        json!({"request_id":entry.request,"test_elapsed_ms":entry.elapsed_ms}),
                    );
                    let mut rows = entry.rows.clone();
                    for row in &mut rows {
                        row["reused_from_test"] = json!(entry.request);
                        // Charge the original work only once.
                        row.as_object_mut().unwrap().remove("timings_ms");
                        row.as_object_mut().unwrap().remove("vc_profile");
                    }
                    return Ok(rows);
                }
                let rows = model::inspect(
                    &state,
                    r.targets
                        .iter()
                        .map(|t| (t.task_id.as_str(), t.draft.as_str())),
                    r.method != "check",
                )?;
                if r.method == "test"
                    && let Some(key) = key
                    && reuse::key(&state, &agent, r).as_ref() == Some(&key)
                {
                    tested = reuse::Tested::new(
                        key,
                        r.request_id.clone(),
                        start.elapsed().as_millis() as u64,
                        rows.clone(),
                    );
                }
                Ok(rows)
            }
        });
        server = shared.lock().unwrap();
        if reused.is_some() && state.revision != server.archive.state.revision {
            // A publication raced the dependency hash. Use the normal full
            // inspection against the current snapshot before attempting CAS.
            reused = None;
            let current = server.archive.state.clone();
            let ready = validate(&server.archive, &agent, r);
            drop(server);
            let checked = ready.and_then(|_| {
                model::inspect(
                    &current,
                    r.targets
                        .iter()
                        .map(|t| (t.task_id.as_str(), t.draft.as_str())),
                    true,
                )
            });
            server = shared.lock().unwrap();
            checked
        } else {
            result
        }
    } else {
        Ok(vec![])
    };
    server.in_flight.remove(&r.request_id);
    let mut next = server.archive.state.clone();
    let mut reports = vec![];
    let result = validated.and_then(|rows| {
        reports = rows;
        server.auth(&env)?;
        if let Some((change, merged)) = adoption {
            return Ok((change.apply(&server.archive, &agent, &merged)?, false));
        }
        perform(&mut server, &mut next, &agent, r, &mut reports)
    });
    let (mut out, publish) = match result {
        Ok(v) => v,
        Err(e) => {
            next = server.archive.state.clone();
            (
                json!({"status":"rejected","error":format!("{e:#}"),"targets":reports}),
                false,
            )
        }
    };
    out["elapsed_ms"] = json!(start.elapsed().as_millis() as u64);
    if let Some(record) = reused {
        out["test_reuse"] = record;
    }
    if dynamic {
        if versions != json!({}) {
            out["versions"] = versions;
        }
        out["resources"] = branches::resources(&server.archive, &agent)?;
    }
    let value = server.archive.finish(&agent, r, next, out, publish)?;
    if r.method == "test" {
        server.tested.remove(&agent);
        if value["status"] == "ok"
            && let Some(test) = tested
        {
            server.tested.insert(agent.clone(), Arc::new(test));
        }
    } else if publish {
        // The entire published source is part of every cache key.
        server.tested.clear();
    }
    if publish && r.method == "amend" {
        server.install()?;
        let task = &r.targets[0].task_id;
        let a = &server.archive;
        drafts::save(
            a,
            &a.state.task(task)?.worker,
            task,
            "amend",
            None,
            Some(&r.request_id),
            None,
        )?;
    }
    if matches!(r.method.as_str(), "propose" | "dispatch") {
        server.install()?;
    }
    if dynamic && publish && r.method == "progress" {
        let task = &r.targets[0].task_id;
        let blocked = r.data["status"] == "blocked";
        if blocked {
            drafts::save(
                &server.archive,
                &agent,
                task,
                "blocked",
                None,
                Some(&r.request_id),
                None,
            )?;
        }
        server.archive.db.execute("INSERT INTO recovery(task,blocked) VALUES(?,?) ON CONFLICT(task) DO UPDATE SET blocked=excluded.blocked",params![task,blocked])?;
    }
    if publish && matches!(r.method.as_str(), "submit" | "repair") {
        for t in &r.targets {
            branches::close_task(&server.archive, &t.task_id)?;
        }
    }
    if ((r.method == "dispatch" && value["status"] == "published")
        || (dynamic && r.method == "join" && value["wait"] == true)
        || (dynamic
            && matches!(r.method.as_str(), "confirm" | "cancel")
            && value["status"] == "ok"
            && value["resources"]["confirm_forks"].is_null()
            && branches::waiting(&server.archive.db, &agent)?))
        && server.archive.state.config["managed"] == true
    {
        // Only the publisher can signal a handoff. The attempt was checked
        // by auth, and the assignments and Worker workspaces are now ready.
        let id = env.attempt.as_deref().context("missing active attempt")?;
        write(
            server
                .archive
                .root
                .join("bin")
                .join(format!("{id}.dispatch")),
            &r.request_id,
        )?;
    }
    Ok(value)
}

fn validate(a: &Archive, agent: &str, r: &Request) -> Result<()> {
    let s = &a.state;
    ensure!(s.phase == "dispatched", "source writes closed");
    let repair = matches!(r.method.as_str(), "repair" | "amend");
    if repair {
        ensure!(
            agent == "architect"
                && s.config["architect_recovery"] == true
                && r.plan_sha256 == s.plan_sha256
                && r.targets.len() == 1,
            "expected one Architect recovery target on the frozen plan"
        );
    } else {
        ensure!(
            agent.starts_with("worker-"),
            "only workers may edit dispatched tasks"
        );
    }
    ensure!(r.plan_version == s.plan_version, "stale plan");
    ensure!(!r.targets.is_empty(), "no targets");
    let mut seen = BTreeSet::new();
    for target in &r.targets {
        ensure!(seen.insert(&target.task_id), "duplicate task");
        let task = s.task(&target.task_id)?;
        ensure!(
            (repair
                || task.worker == agent
                || (s.config["dynamic"] == true
                    && matches!(r.method.as_str(), "check" | "test" | "query")
                    && branches::owns(&a.db, agent, &target.task_id)?))
                && target.task_version == 1
                && target.assignment_version == 1,
            "not assigned"
        );
        let base = archive::revision(&a.db, target.base_revision)?;
        let before = base.task(&target.task_id)?;
        ensure!(
            base.plan_version == s.plan_version && before.body_version == target.body_version,
            "invalid target base"
        );
        if repair {
            // Rechecked under the publisher lock after the ordinary submit checks.
            // A Worker may have solved or withdrawn the blocker during validation.
            ensure!(
                task.worker.starts_with("worker-")
                    && task.worker == before.worker
                    && task.report.is_none()
                    && before.report.is_none()
                    && task.body_version == before.body_version
                    && task.notes == before.notes,
                "recovery target already solved or changed"
            );
        }
        if r.method == "submit"
            && (task.body != before.body || task.private_decls != before.private_decls)
        {
            let new = task.split(&target.draft, &s.draft_scope()?)?;
            ensure!(
                new.body == task.body && new.private_decls == task.private_decls,
                "implementation conflict at revision {}\n{}",
                task.body_version,
                diff(&task.draft()?, &target.draft)?
            );
        }
    }
    Ok(())
}

fn diff(before: &str, after: &str) -> Result<String> {
    let dir = tempfile::tempdir()?;
    fs::write(dir.path().join("published"), before)?;
    fs::write(dir.path().join("draft"), after)?;
    let out = Command::new("diff")
        .current_dir(dir.path())
        .args(["-u", "published", "draft"])
        .output()?;
    ensure!(matches!(out.status.code(), Some(0 | 1)), "diff failed");
    Ok(String::from_utf8(out.stdout)?)
}

fn perform(
    server: &mut Server,
    s: &mut State,
    agent: &str,
    r: &Request,
    reports: &mut [Json],
) -> Result<(Json, bool)> {
    let a = &server.archive;
    let method = r.method.as_str();
    let v = &r.data;
    let mut result = json!({"status":"published"});
    let mut publish = false;
    let current = r.plan_version == s.plan_version && r.plan_sha256 == s.plan_sha256;
    match method {
        "resources" | "fork" | "children" | "join" | "cancel" | "confirm" | "draft" | "restore"
        | "history" | "diff"
            if v["args"].is_array() =>
        {
            let args: Vec<String> = serde_json::from_value(v["args"].clone())?;
            result = branches::control(a, agent, method, &args)?;
        }
        "work" if v.get("plan").is_some() => {
            ensure!(
                agent == "architect",
                "only the architect can estimate a draft plan"
            );
            let work =
                crate::plan::plan_work(&v["plan"].to_string()).map_err(anyhow::Error::msg)?;
            result = json!({"status":"ok","work":work});
        }
        "propose" | "finish" => {
            ensure!(
                agent == "architect" && current,
                "only the current architect can {method}"
            );
            if method == "finish" {
                s.finish_entry(field(v, "body")?)?;
            } else {
                s.propose(v["plan"].clone())?;
            }
            result["tasks"] = json!(s.tasks.iter().map(Task::summary).collect::<Vec<_>>());
            result["plan_smoke"] = json!(s.plan_smoke);
            publish = true;
        }
        "review" | "dispatch" | "stop" => {
            ensure!(current, "stale review or decision");
            let record = json!({"run_id":s.run_id,"request_id":r.request_id,"plan_version":s.plan_version,
                "plan_sha256":s.plan_sha256,"message":field(v,"message")?,"at":now(),"agent":agent});
            if method == "review" {
                ensure!(
                    s.needs_review() && agent == "reviewer" && s.phase == "proposed",
                    "no current review assigned"
                );
                s.review = Some(record.clone());
                s.phase = "reviewed".into();
            } else {
                ensure!(agent == "architect", "only the architect can decide");
                if s.needs_review() {
                    ensure!(
                        s.phase == "reviewed" && s.review.is_some(),
                        "architect decision requires this version's review"
                    );
                } else {
                    ensure!(
                        s.phase == "proposed"
                            && s.review.is_none()
                            && s.plan_smoke
                                .as_ref()
                                .is_some_and(|p| p["status"] == "passed"),
                        "direct dispatch requires a checked composition"
                    );
                }
                s.decision = Some(record.clone());
                s.phase = if method == "stop" {
                    "stopped"
                } else {
                    "dispatched"
                }
                .into();
            }
            result["record"] = record;
        }
        "confirm-use" => result = server.candidates.confirm(s, r)?,
        "amend" => {
            validate(a, agent, r)?;
            ensure!(
                s.config["dynamic"] == true && !a.db.query_row(
                    "SELECT EXISTS(SELECT 1 FROM attempts WHERE role!='architect' AND status IN ('starting','running'))",
                    [], |row| row.get::<_, bool>(0))?,
                "amend after Workers exit"
            );
            let id = &r.targets[0].task_id;
            let edits: Vec<String> = serde_json::from_value(v["edits"].clone())?;
            let checked = s.amend(id, &edits)?;
            result["task_id"] = json!(id);
            result["rechecked"] = json!(checked);
            result["plan_sha256"] = json!(s.plan_sha256);
            publish = true;
        }
        "query" => {
            validate(a, agent, r)?;
            result = reports[0].take();
        }
        "diff" | "progress" | "check" | "test" | "submit" | "repair" => {
            validate(a, agent, r)?;
            if method == "progress" {
                ensure!(r.targets.len() == 1, "expected one task");
                let i = s
                    .tasks
                    .iter()
                    .position(|t| t.task_id == r.targets[0].task_id)
                    .unwrap();
                let mut note = json!({"status":field(v,"status")?,"message":field(v,"message")?});
                for key in ["tag", "refs"] {
                    if !v[key].is_null() {
                        note[key] = v[key].clone();
                    }
                }
                let before = s.tasks[i].notes.len();
                s.append(i, note, agent, &BTreeSet::new())?;
                ensure!(
                    s.tasks[i].notes.len() > before,
                    "progress tag already published"
                );
                result["progress"] = json!(s.tasks[i].notes.last());
                publish = true;
            } else if method == "diff" {
                let mut diffs = BTreeMap::new();
                for t in &r.targets {
                    diffs.insert(&t.task_id, diff(&s.task(&t.task_id)?.draft()?, &t.draft)?);
                }
                result = json!({"status":"ok","diffs":diffs});
            } else {
                let submit = matches!(method, "submit" | "repair");
                for (report, target) in reports.iter_mut().zip(&r.targets) {
                    if let Some(error) = report["error"].as_str() {
                        let suggestions = harness::probes::suggestions(
                            &client::workspace(&a.root, "architect", 1),
                            error,
                        );
                        if !suggestions.is_empty() {
                            report["imports"] = json!(suggestions);
                        }
                    }
                    feedback::annotate(
                        &a.db,
                        agent,
                        s.plan_version,
                        report,
                        &target.draft,
                        submit,
                    )?;
                    s.bind_report(report, submit)?;
                }
                ensure!(
                    reports.iter().all(|t| t["status"] == "locally_checked"),
                    "one or more targets failed"
                );
                if method == "test" {
                    ensure!(
                        reports.iter().all(model::smoke_complete),
                        "sample run failed or incomplete. Inspect targets[].smoke. Missing peer samples still allow independent submission"
                    );
                }
                if submit {
                    ensure!(
                        reports.iter().all(|t| t["smoke"]["status"] != "failed"),
                        "one or more smoke cases failed"
                    );
                    let scope = s.draft_scope()?;
                    let changes = r
                        .targets
                        .iter()
                        .map(|t| s.task(&t.task_id)?.split(&t.draft, &scope))
                        .collect::<Result<Vec<_>>>()?;
                    let reserved = changes
                        .iter()
                        .flat_map(|draft| &draft.notes)
                        .filter_map(|n| n["tag"].as_str().map(str::to_owned))
                        .collect();
                    for ((t, report), draft) in r.targets.iter().zip(reports.iter()).zip(changes) {
                        let i = s.tasks.iter().position(|x| x.task_id == t.task_id).unwrap();
                        for note in draft.notes {
                            s.append(i, note, agent, &reserved)?;
                        }
                        s.tasks[i].body = draft.body;
                        s.tasks[i].private_decls = draft.private_decls;
                        s.tasks[i].body_version = s.revision + 1;
                        s.tasks[i].report = Some(report.clone());
                    }
                    s.acyclic()?;
                    publish = true;
                } else {
                    result["status"] = json!("ok");
                }
                result["targets"] = json!(reports);
            }
        }
        "pull" => {
            ensure!(s.phase == "dispatched", "no active tasks");
            ensure!(agent.starts_with("worker-"), "not a worker");
            let mut rows = vec![];
            for t in s.tasks.iter().filter(|t| t.worker == agent) {
                rows.push(
                    json!({"task_id":t.task_id,"body_version":t.body_version,"draft":t.draft()?}),
                );
            }
            ensure!(!rows.is_empty(), "not a worker");
            result = json!({"status":"ok","drafts":rows});
        }
        "status" if v["request"].is_string() => {
            let (session, status, out): (String, String, Option<String>) = a.db.query_row(
                "SELECT session_id,status,result FROM requests WHERE request_id=?",
                [field(v, "request")?],
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
            )?;
            ensure!(session == r.session_id, "other session");
            result = json!({"status":"ok","request_status":status,"result":out.map(|s|serde_json::from_str::<Json>(&s)).transpose()?});
        }
        "status" | "work" | "graph" | "history" | "read" | "checkout" | "locate" => {
            result = query(a, s, r, &mut server.candidates)?;
        }
        _ => bail!("unknown method"),
    }
    if publish {
        s.source()?;
    }
    Ok((result, publish))
}

fn query(
    a: &Archive,
    current: &State,
    r: &Request,
    candidates: &mut locate::Candidates,
) -> Result<Json> {
    let v = &r.data;
    let rev = v["revision"]
        .as_u64()
        .or(v["observed_revision"].as_u64())
        .or(v["base_revision"].as_u64())
        .unwrap_or(current.revision);
    let mut historical;
    let s = if rev != current.revision {
        historical = archive::revision(&a.db, rev)?;
        if historical.plan_version == current.plan_version {
            historical.tracked.clone_from(&current.tracked);
        }
        &historical
    } else {
        current
    };
    if r.method == "work" {
        return Ok(json!({"status":"ok","read_revision":rev,"work":s.work()}));
    }
    let mut tasks = s.tasks.iter().collect::<Vec<_>>();
    let mut selected = None;
    if let Some(id) = v["id"].as_str().filter(|_| r.method != "locate") {
        selected = Some(
            s.tasks
                .iter()
                .find(|t| t.task_id == id || t.item_id == id)
                .map(|t| t.item_id.as_str())
                .or_else(|| s.tracked.values().find(|i| *i == id).map(String::as_str))
                .context("unknown ID")?,
        );
        tasks.retain(|t| {
            Some(t.item_id.as_str()) == selected
                || (r.method == "graph"
                    && t.report
                        .as_ref()
                        .and_then(|v| v["assumptions"].as_array())
                        .is_some_and(|deps| deps.iter().any(|d| d["item_id"].as_str() == selected)))
        });
    }
    if let Some(name) = v["name"].as_str() {
        tasks.retain(|t| t.name.contains(name));
    }
    let mut result = json!({"status":"ok","phase":s.phase,"experiment":s.status,"seal_seq":s.seal_seq,
        "read_revision":rev, "plan_smoke":s.plan_smoke,
        "tasks":tasks.iter().map(|t|t.summary()).collect::<Vec<_>>(),"items":s.tracked});
    if r.method == "status" && r.session_id == "architect-1" {
        result["review"] = json!(s.review);
        result["decision"] = json!(s.decision);
    }
    if r.method == "checkout" {
        result["read_sha256"] = json!(s.source_sha256);
    }
    match r.method.as_str() {
        "read" | "checkout" | "locate" => {
            let src = archive::source(&a.root, &a.db, rev)?;
            if r.method == "locate" {
                return candidates.locate(
                    s,
                    r,
                    src,
                    s.plan_version == current.plan_version
                        && !v["revision"].is_number()
                        && (rev == current.revision || v["draft"].is_string()),
                );
            }
            result["source"] = if let Some(id) = selected {
                if let Some(t) = tasks.first() {
                    json!(t.draft()?)
                } else {
                    let index = locate::index(s, &src)?;
                    let i = index
                        .iter()
                        .position(|row| row["item_id"] == id)
                        .context("missing element")?;
                    let start = index[i]["byte_start"].as_u64().unwrap() as usize;
                    let begin = src[..start].rfind('\n').map_or(0, |p| p + 1);
                    let end = index
                        .get(i + 1)
                        .and_then(|n| n["byte_start"].as_u64())
                        .and_then(|e| src[..e as usize].rfind('\n'))
                        .unwrap_or(src.len());
                    json!(&src[begin..end])
                }
            } else {
                json!(src)
            };
        }
        "history" => {
            let mut rows = vec![];
            for n in 1..=rev {
                let prior = archive::revision(&a.db, n)?;
                if let Some(id) = selected {
                    if let Some(t) = prior
                        .tasks
                        .iter()
                        .find(|t| t.item_id == id && t.body_version == n)
                    {
                        rows.push(json!({"revision":n,"task":t.summary(),"draft":t.draft()?}));
                    } else if prior.tracked.values().any(|i| i == id) {
                        rows.push(json!({"revision":n,"item_id":id}));
                    }
                } else {
                    rows.push(json!({"revision":n,"source_sha256":prior.source_sha256}));
                }
            }
            result["history"] = json!(rows);
        }
        _ => (),
    }
    Ok(result)
}

pub fn operator(cmd: &str, args: Vec<String>) -> Result<()> {
    ensure!(args.len() == if cmd == "reopen" { 1 } else { 2 }, "{HELP}");
    let mut a = Archive::open(Path::new(&args[0]), None)?;
    let s = &mut a.state;
    let seq = s.seal_seq.context("no active seal")?;
    let tx = a.db.transaction()?;
    let mut detail = json!({"seal_seq":seq});
    if cmd == "reopen" {
        s.seal_seq = None;
        // Direct solutions have no Worker assignment to resume.
        s.phase = if s.decision.is_none() {
            "planning"
        } else {
            "dispatched"
        }
        .into();
        s.status = "incomplete".into();
    } else {
        let v: Json = read(&args[1])?;
        ensure!(
            s.phase == "sealed"
                && v["seal_seq"] == seq
                && v["source_sha256"] == s.source_sha256
                && v["plan_sha256"] == s.plan_sha256
                && v["run_id"] == s.run_id
                && v["spec_sha256"] == s.spec_sha256
                && v["budget_sha256"] == s.budget_sha256,
            "stale acceptance result"
        );
        s.status = if v["verification"] != "checked_and_replayed"
            || v["differential"] != "passed"
            || v["cases"].as_u64().unwrap_or(0) == 0
        {
            "failed"
        } else if s.config["approved_spec_sha256"] != s.spec_sha256 {
            "awaiting_specification_review"
        } else {
            "accepted"
        }
        .into();
        s.phase = "finished".into();
        tx.execute(
            "UPDATE seals SET result=? WHERE seq=?",
            params![v.to_string(), seq],
        )?;
        detail = v;
    }
    tx.execute(
        "UPDATE experiment SET state=? WHERE id=1",
        [serde_json::to_string(s)?],
    )?;
    archive::event(&tx, "operator", None, cmd, &s.status, s.revision, &detail)?;
    tx.commit()?;
    println!(
        "{}",
        json!({"status":s.status,"phase":s.phase,"seal_seq":s.seal_seq})
    );
    Ok(())
}
