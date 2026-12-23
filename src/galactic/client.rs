use super::model::field;
use super::*;
use wire::Session;

pub fn workspace(root: &Path, agent: &str, attempt: u64) -> PathBuf {
    root.join("agents").join(agent).join(attempt.to_string())
}

pub fn install(
    root: &Path,
    db: &Connection,
    state: &State,
    agent: &str,
    attempt: u64,
) -> Result<()> {
    let path = workspace(root, agent, attempt);
    for d in ["drafts", "requests", "checkouts"] {
        fs::create_dir_all(path.join(d))?;
    }
    let file = path.join(".galactic.json");
    let session = if file.exists() {
        read::<Session>(&file)?
    } else {
        Session {
            agent: agent.into(),
            session_id: format!("{agent}-{attempt}"),
            credential: nonce::<32>()?,
            run_id: state.run_id.clone(),
            socket: root.join("galactic.sock"),
        }
    };
    ensure!(
        session.agent == agent && session.run_id == state.run_id,
        "invalid local session"
    );
    write(file, serde_json::to_vec(&session)?)?;
    db.execute(
        "INSERT OR IGNORE INTO sessions VALUES(?,?,?,1)",
        params![session.session_id, agent, hash(&session.credential)],
    )?;
    let installed = path.join("base").is_symlink();
    if installed {
        if state.config["dynamic"] != true
            || !state
                .decision
                .as_ref()
                .is_some_and(|d| d["method"] == "amend")
            || read::<Json>(path.join("pin.json"))?["plan_version"] == state.plan_version
        {
            return Ok(());
        }
        // Workers have drained. Rebase pending bodies (including the Architect's
        // repair copies) without replacing private helpers or local edits.
        for task in state
            .tasks
            .iter()
            .filter(|t| t.report.is_none() && (t.worker == agent || agent == "architect"))
        {
            let file = path.join(format!("drafts/{}.airr", task.task_id));
            let pin = file.with_extension("json");
            if agent == "architect" && !pin.is_file() {
                continue;
            }
            let mut prior: Json = read(&pin)?;
            let base =
                archive::revision(db, prior["base_revision"].as_u64().context("missing base")?)?;
            let old = &base.task(&task.task_id)?.head;
            if old != &task.head {
                let draft = fs::read_to_string(&file)?;
                if let Some(body) = draft.trim_start().strip_prefix(old)
                    && (body.trim_start().starts_with('{') || body.trim_start().starts_with("by "))
                {
                    write(&file, format!("{}{body}", task.head))?;
                }
                prior["body_version"] = json!(task.body_version);
                prior["sha256"] = json!(hash(task.draft()?));
            }
            prior["base_revision"] = json!(state.revision);
            write(pin, prior.to_string())?;
        }
        if agent == "architect" {
            write(
                path.join("plan.json"),
                serde_json::to_vec_pretty(&state.plan)?,
            )?;
        }
    } else {
        for t in state.tasks.iter().filter(|t| t.worker == agent) {
            sync(
                &path,
                &t.task_id,
                &t.draft()?,
                state.revision,
                t.body_version,
            )?;
        }
    }
    link(
        &path.join("base"),
        &root.join("shared").join(state.revision.to_string()),
    )?;
    let mut pin = json!({"plan_version":state.plan_version});
    if agent == "architect" || agent == "reviewer" {
        pin["plan_sha256"] = json!(state.plan_sha256);
    }
    // Write this last so restarting can finish a partially installed amendment.
    write(path.join("pin.json"), pin.to_string())?;
    Ok(())
}

fn sync(dir: &Path, id: &str, draft: &str, revision: u64, body_version: u64) -> Result<bool> {
    let file = dir.join("drafts").join(format!("{id}.airr"));
    let base = file.with_extension("json");
    if file.exists() && (!base.exists() || read::<Json>(&base)?["sha256"] != hash(fs::read(&file)?))
    {
        return Ok(false);
    }
    write(&file, draft)?;
    write(
        base,
        json!({"sha256":hash(draft),"base_revision":revision,"body_version":body_version})
            .to_string(),
    )?;
    Ok(true)
}

fn valid(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 128
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
}

// Both forms accept only agent commands and fixed proposal and review paths.
fn restricted(input: &[String]) -> Result<(String, Vec<String>)> {
    let mut args: Vec<String> = match input {
        [] => read("request.json")?,
        [array] => serde_json::from_str(array).context("expected a JSON array of strings")?,
        _ => bail!("expected a single JSON argument or no arguments to read request.json"),
    };
    ensure!(!args.is_empty(), "expected an array of Galactic arguments");
    let cmd = args.remove(0);
    match cmd.as_str() {
        "finish" => ensure!(args.len() == 1, "expected one braced entry body"),
        "propose" => ensure!(args == ["plan.json"], "expected plan.json"),
        "work" => ensure!(
            args.is_empty() || args == ["plan.json"],
            "expected work [plan.json]"
        ),
        "review" => ensure!(args == ["feedback.md"], "expected feedback.md"),
        "status" | "read" | "graph" | "locate" | "query" | "proof" | "helper" | "history"
        | "confirm-use" | "pull" | "checkout" | "dispatch" | "stop" | "progress" | "diff"
        | "check" | "test" | "submit" | "--retry" | "edit" | "scratch" | "signature"
        | "details" | "draft" | "restore" | "resources" | "fork" | "children" | "join"
        | "cancel" | "confirm" | "adopt" => (),
        _ => bail!("unsupported request"),
    }
    Ok((cmd, args))
}

fn prepare(s: &Session, method: String, mut args: Vec<String>) -> Result<Request> {
    let id = match option(&mut args, "--request-id")? {
        Some(id) => id,
        None => nonce::<12>()?,
    };
    ensure!(valid(&id), "invalid request ID");
    let pin: Json = read("pin.json")?;
    let mut targets = vec![];
    let mut data = json!({});
    if let Some(rev) = option(&mut args, "--revision")? {
        data["revision"] = json!(rev.parse::<u64>()?);
    }
    match method.as_str() {
        "resources" | "fork" | "children" | "join" | "cancel" | "confirm" | "adopt" | "draft"
        | "restore" => data["args"] = json!(args),
        "history" | "diff"
            if ((method == "history" && args.len() == 1)
                || (method == "diff" && args.len() == 3))
                && s.agent.starts_with("worker-")
                && std::env::var_os("AIRR_GALACTIC_ATTEMPT").is_some()
                && args[0].starts_with("t-") =>
        {
            data["args"] = json!(args)
        }
        "status" => {
            data["request"] = json!(option(&mut args, "--request")?);
            data["name"] = json!(option(&mut args, "--name")?);
            ensure!(args.is_empty(), "{HELP}");
        }
        "read" | "graph" | "history" if args.len() <= 1 => data["id"] = json!(args.first()),
        "pull" | "checkout" if args.is_empty() => (),
        "work" if args.is_empty() => (),
        "finish" if args.len() == 1 => data["body"] = json!(args[0]),
        "propose" | "work" if args.len() == 1 => data["plan"] = read(&args[0])?,
        "review" if args.len() == 1 => data["message"] = json!(fs::read_to_string(&args[0])?),
        "dispatch" | "stop" => data["message"] = json!(args.join(" ")),
        "confirm-use" if !args.is_empty() => data["candidates"] = json!(args),
        "locate" => {
            data["annotate"] = json!(flag(&mut args, "--annotate"));
            ensure!(args.len() == 1, "locate FILE[:LINE:COLUMN]");
            let mut parts = args[0].split(':');
            let file = Path::new(parts.next().unwrap());
            if let Some(line) = parts.next() {
                let col = parts.next().context("missing column")?;
                data["position"] = json!([line.parse::<usize>()?, col.parse::<usize>()?]);
            }
            ensure!(parts.next().is_none(), "unexpected location");
            if data["revision"].is_null() && file.is_file() {
                let real = file.canonicalize()?;
                if real.parent() == Some(&Path::new("drafts").canonicalize()?) {
                    data["id"] = json!(
                        real.file_stem()
                            .and_then(|s| s.to_str())
                            .context("invalid draft")?
                    );
                    data["base_revision"] =
                        read::<Json>(real.with_extension("json"))?["base_revision"].clone();
                    data["draft"] = json!(fs::read_to_string(&real)?);
                } else {
                    let root = s.socket.parent().unwrap().join("shared");
                    let rev = real
                        .strip_prefix(root)?
                        .parent()
                        .context("invalid shared file")?
                        .to_str()
                        .context("invalid revision")?
                        .parse::<u64>()?;
                    ensure!(real.file_name().unwrap() == "app.airr", "expected app.airr");
                    if rev != 0 {
                        data["observed_revision"] = json!(rev);
                    }
                }
            }
        }
        "progress" | "diff" | "check" | "test" | "submit" | "query" | "repair" => {
            if method == "query" {
                ensure!(args.len() >= 2 && data["revision"].is_null(), "{HELP}");
                let mut parts = args[1].split(':');
                let id = parts
                    .next()
                    .unwrap()
                    .strip_prefix("drafts/")
                    .and_then(|s| s.strip_suffix(".airr"))
                    .context("expected drafts/TASK.airr:LINE:COLUMN")?;
                let line = parts.next().context("missing line")?.parse::<usize>()?;
                let col = parts.next().context("missing column")?.parse::<usize>()?;
                ensure!(parts.next().is_none(), "unexpected location");
                data = json!({"query":args[0],"line":line,"column":col,"steps":&args[2..]});
                args = vec![id.to_owned()];
            } else if method == "progress" {
                if let Some(tag) = option(&mut args, "--tag")? {
                    data["tag"] = json!(tag);
                }
                if let Some(list) = option(&mut args, "--refs")? {
                    data["refs"] = json!(list.split(',').collect::<Vec<_>>());
                }
                ensure!(args.len() >= 3, "progress TASK working|blocked MESSAGE");
                data["status"] = json!(args[1]);
                data["message"] = json!(args[2..].join(" "));
                args.truncate(1);
            }
            for task_id in args {
                ensure!(valid(&task_id), "invalid task ID");
                let path = Path::new("drafts").join(format!("{task_id}.airr"));
                let base: Json = read(path.with_extension("json"))?;
                targets.push(Target {
                    task_id,
                    base_revision: base["base_revision"].as_u64().context("missing base")?,
                    body_version: base["body_version"]
                        .as_u64()
                        .context("missing body version")?,
                    task_version: 1,
                    assignment_version: 1,
                    draft: if method == "progress" {
                        String::new()
                    } else {
                        fs::read_to_string(path)?
                    },
                });
            }
        }
        _ => bail!("{HELP}"),
    }
    Ok(Request {
        version: 1,
        method,
        run_id: s.run_id.clone(),
        session_id: s.session_id.clone(),
        request_id: id,
        plan_version: pin["plan_version"].as_u64().unwrap_or(0),
        plan_sha256: pin["plan_sha256"].as_str().unwrap_or_default().into(),
        targets,
        data,
    })
}

// Project only the agent's printed reply. Persisted results, direct CLI calls,
// --retry, --request and queries for a specific task keep the full record.
fn brief_tasks(out: &mut Json) {
    let Some(tasks) = out.get_mut("tasks").and_then(Json::as_array_mut) else {
        return;
    };
    for task in tasks {
        if let Some(fields) = task.as_object_mut() {
            fields.retain(|key, _| {
                matches!(
                    key.as_str(),
                    "task_id" | "name" | "worker" | "status" | "body_version" | "work" | "samples"
                )
            });
        }
    }
    out.as_object_mut().unwrap().remove("items");
}

pub(super) fn replacements(before: &str, edits: &[String], create: bool) -> Result<String> {
    let (pairs, remainder) = edits.as_chunks::<2>();
    ensure!(
        (1..=32).contains(&pairs.len()) && remainder.is_empty(),
        "expected 1 to 32 old/new pairs"
    );
    let mut text = before.to_owned();
    for (i, [old, new]) in pairs.iter().enumerate() {
        if i == 0 && create && old.is_empty() {
            text.clone_from(new);
            continue;
        }
        let at = text
            .find(old)
            .filter(|&at| !old.is_empty() && Some(at) == text.rfind(old))
            .with_context(|| format!("edit {} needs a unique match. Nothing written", i + 1))?;
        text.replace_range(at..at + old.len(), new);
    }
    Ok(text)
}

fn edit(args: &mut Vec<String>) -> Result<usize> {
    let n = match args.first().map(String::as_str) {
        Some("check" | "test" | "scratch") => 2,
        Some("proof" | "helper") => 3,
        _ => bail!("expected edit with check, test, proof, helper or scratch"),
    };
    ensure!(args.len() >= n, "missing edit target");
    let scratch = args[0] == "scratch";
    let path = if scratch {
        let file = harness::probes::scratch_path(&args[1])?;
        fs::create_dir_all(file.parent().unwrap())?;
        file
    } else {
        ensure!(valid(&args[1]), "invalid task");
        let path = Path::new("drafts").join(format!("{}.airr", args[1]));
        ensure!(
            path.canonicalize()? == std::env::current_dir()?.join(&path)
                && path.with_extension("json").is_file(),
            "expected an assigned draft"
        );
        path
    };
    let create = scratch && !path.try_exists()?;
    let before = if create {
        String::new()
    } else {
        fs::read_to_string(&path)?
    };
    let text = replacements(&before, &args[n..], create)?;
    let count = (args.len() - n) / 2;
    if !scratch && let Some(root) = std::env::var_os("AIRR_GALACTIC_RUN") {
        // Reject a malformed replacement before it overwrites the last
        // editable task. The publisher still checks every submitted draft.
        let db = archive::database(Path::new(&root))?;
        let state = archive::state(&db)?;
        let task = state.task(&args[1])?;
        task.split(&text, &state.draft_scope()?)
            .context("invalid task layout. Nothing written")?;
    }
    if create {
        let mut f = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
        f.write_all(text.as_bytes())?;
        f.persist_noclobber(path)?;
    } else {
        ensure!(
            fs::read_to_string(&path)? == before,
            "draft changed during edit"
        );
        write(path, text)?;
    }
    args.truncate(n);
    Ok(count)
}

fn brief_check(out: &mut Json) {
    if let Some(targets) = out["targets"].as_array_mut() {
        for t in targets {
            brief_check(t);
        }
    }
    if out["proof_state"]["goals"].is_array() {
        out["goals"] = out["proof_state"]["goals"].clone();
    }
    if out["feedback"]["kind"] == "vc_limit" {
        out["hotspot"] = out["vc_profile"]["hottest"].clone();
    }
    if let Some(cases) = out["smoke"]["cases"].as_array_mut() {
        cases.retain(|c| c["status"] != "passed");
        let extra = cases.len().saturating_sub(3);
        cases.truncate(3);
        if extra > 0 {
            out["smoke"]["omitted"] = json!(extra);
        }
    }
    if let Some(fields) = out.as_object_mut() {
        fields.retain(|k, _| {
            matches!(
                k.as_str(),
                "status"
                    | "targets"
                    | "smoke"
                    | "request_id"
                    | "versions"
                    | "revision"
                    | "task_id"
                    | "name"
                    | "requested_proof"
                    | "requested_function"
                    | "conditional"
                    | "error"
                    | "diagnostic"
                    | "file"
                    | "line"
                    | "column"
                    | "source"
                    | "hint"
                    | "imports"
                    | "feedback"
                    | "counterexample"
                    | "next"
                    | "query_goal"
                    | "blocked_at"
                    | "repeated"
                    | "goals"
                    | "hotspot"
                    | "resources"
                    | "seal_seq"
                    | "checked_proofs"
                    | "checked_functions"
            )
        });
    }
}

pub fn run(cmd: String, args: Vec<String>) -> Result<ExitCode> {
    let agent_request = cmd == "request";
    let (cmd, mut args) = if agent_request {
        restricted(&args)?
    } else {
        (cmd, args)
    };
    let mut edits = None;
    let cmd = if cmd == "edit" {
        edits = Some(edit(&mut args)?);
        args.remove(0)
    } else if cmd == "details" {
        ensure!(
            args.len() == 1 && valid(&args[0]),
            "expected details REQUEST_ID"
        );
        args.insert(0, "--request".into());
        "status".to_owned()
    } else {
        cmd
    };
    if agent_request
        && (matches!(cmd.as_str(), "scratch" | "signature")
            || (cmd == "query" && args.get(1).is_some_and(|a| a.starts_with("scratch/"))))
    {
        return harness::probes::run(&cmd, &args, edits);
    }
    let brief = agent_request
        && ((cmd == "status" && args.is_empty()) || matches!(cmd.as_str(), "propose" | "finish"));
    if cmd == "status" && args == ["--full"] {
        args.clear();
    }
    let cmd = if cmd == "proof" || cmd == "helper" {
        ensure!(
            args.len() == 2 && valid(&args[0]),
            "{cmd} TASK PRIVATE_NAME"
        );
        args = vec![cmd, format!("drafts/{}.airr:1:1", args[0]), args[1].clone()];
        "query".into()
    } else {
        cmd
    };
    let s: Session = read(".galactic.json").context("run from a Galactic workspace")?;
    let retry = if cmd == "--retry" {
        Some(args.first().context("missing ID")?.clone())
    } else {
        option(&mut args, "--retry")?
    };
    let req: Request = if let Some(id) = retry {
        ensure!(valid(&id), "invalid request ID");
        read(format!("requests/{id}.json"))?
    } else {
        let r = prepare(&s, cmd, args)?;
        let saved = Path::new("requests").join(format!("{}.json", r.request_id));
        let bytes = serde_json::to_vec(&r)?;
        if saved.exists() {
            ensure!(
                fs::read(saved)? == bytes,
                "request ID already used, retry with --retry ID"
            );
        } else {
            write(saved, bytes)?;
        }
        r
    };
    let mut out = wire::call(&s, req.clone())
        .with_context(|| format!("resume with --retry {}", req.request_id))?;
    if out["status"] != "rejected" && out["status"] != "submitted" {
        let rev = out["revision"].as_u64().context("missing revision")?;
        if matches!(req.method.as_str(), "status" | "propose" | "finish")
            && req.data["request"].is_null()
            && s.agent == "architect"
        {
            let pin: Json = read("pin.json")?;
            if out["plan_version"].as_u64() >= pin["plan_version"].as_u64() {
                write(
                    "pin.json",
                    json!({"plan_version":out["plan_version"],"plan_sha256":out["plan_sha256"]})
                        .to_string(),
                )?;
            }
        }
        if req.method == "submit" && out["status"] == "published" {
            for target in &req.targets {
                let base = Path::new("drafts").join(format!("{}.json", target.task_id));
                let pin: Json = read(&base)?;
                if pin["base_revision"].as_u64().is_some_and(|n| n < rev) {
                    // A retry must never overwrite edits made after sending.
                    write(base,json!({"base_revision":rev,"body_version":rev,"sha256":hash(&target.draft)}).to_string())?;
                }
            }
        }
        if req.method == "pull" {
            let mut preserved = vec![];
            for row in out["drafts"].as_array().context("missing drafts")? {
                let id = field(row, "task_id")?;
                if !sync(
                    Path::new("."),
                    id,
                    field(row, "draft")?,
                    rev,
                    row["body_version"].as_u64().unwrap(),
                )? {
                    preserved.push(id.to_owned());
                }
            }
            link(
                Path::new("./base"),
                &s.socket
                    .parent()
                    .unwrap()
                    .join("shared")
                    .join(rev.to_string()),
            )?;
            out["preserved"] = json!(preserved);
        }
        if req.method == "checkout" {
            let dir = Path::new("checkouts").join(out["read_revision"].to_string());
            fs::create_dir(&dir)?;
            let source = field(&out, "source")?;
            ensure!(
                hash(source) == out["read_sha256"],
                "checkout digest mismatch"
            );
            archive::git(&dir, &["init", "--template="], &[])?;
            write(dir.join("app.airr"), source)?;
            archive::git(&dir, &["add", "app.airr"], &[])?;
            archive::git(&dir, &["commit", "-m", "Published snapshot"], &[])?;
            archive::git(&dir, &["checkout", "--detach"], &[])?;
        }
    }
    if agent_request
        && out["versions"].is_object()
        && (matches!(req.method.as_str(), "check" | "test" | "submit")
            || matches!(req.data["query"].as_str(), Some("proof" | "helper")))
    {
        brief_check(&mut out);
    }
    if let Some(n) = edits {
        out["edits_applied"] = json!(n);
    }
    if brief && matches!(out["status"].as_str(), Some("ok" | "published")) {
        brief_tasks(&mut out);
    }
    if agent_request && std::env::var_os("AIRR_GALACTIC_ATTEMPT").is_some() {
        // request.json can change as soon as the call returns. Identify the
        // operation in its own result, including retries and rejections.
        out["method"] = json!(req.method);
    }
    println!("{out}");
    Ok(if out["status"] == "rejected" {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}
