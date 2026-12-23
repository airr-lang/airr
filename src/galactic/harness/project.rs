//! Draft tools and the single submission boundary. Reconstruct the exact input
//! from archive objects for final checks, independently of any tool response.
use super::*;

pub fn history(h: &Harness, action: &str, args: Vec<String>) -> Result<Json> {
    if action == "history" {
        ensure!(args.is_empty(), "{HELP}");
        let mut stmt = h.db.prepare("SELECT d.seq,d.agent,d.digest,e.status,e.at FROM drafts d JOIN events e ON d.seq=e.seq ORDER BY d.seq")?;
        let rows = stmt.query_map([], |r| Ok(json!({"seq":r.get::<_,i64>(0)?,"agent":r.get::<_,String>(1)?,
            "sha256":r.get::<_,String>(2)?,"action":r.get::<_,String>(3)?,"at":r.get::<_,String>(4)?})))?;
        return Ok(json!(rows.collect::<rusqlite::Result<Vec<_>>>()?));
    }
    ensure!(
        args.len() == 1 && h.run.candidate.is_none() && !h.run.config.frozen(),
        "expected an open project draft and one snapshot ID"
    );
    let seq = args[0].parse::<i64>()?;
    let files = saved(h, seq)?;
    let dir = h.draft("architect");
    let before = h.snapshot("architect", "before_restore")?;
    tree::materialize(&h.root, &dir, &files)?;
    for name in before.keys().filter(|n| !files.contains_key(*n)) {
        fs::remove_file(tree::path(&dir, name)?)?;
    }
    h.snapshot("architect", "restore")?;
    Ok(json!({"restored":seq}))
}

pub(super) fn saved(h: &Harness, seq: i64) -> Result<Tree> {
    let (digest, raw): (String, String) =
        h.db.query_row(
            "SELECT digest,files FROM drafts WHERE agent='architect' AND seq=?",
            [seq],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )
        .context("unknown draft")?;
    ensure!(hash(&raw) == digest, "snapshot digest mismatch");
    Ok(serde_json::from_str(&raw)?)
}

fn language(
    config: &Config,
    args: &mut Vec<String>,
    dir: &Path,
    finalizing: bool,
) -> Result<String> {
    if let Some(value) = option(args, "--language")? {
        ensure!(
            matches!(value.as_str(), "airr" | "rust"),
            "expected airr or rust"
        );
        return Ok(value);
    }
    if finalizing && let Some(e) = &config.experiment {
        let path = dir.join("submission.json");
        if path.try_exists()? {
            return Ok(model::field(&read::<Json>(path)?, "language")?.to_owned());
        }
        ensure!(
            e.final_languages.len() == 1,
            "choose --language or write submission.json"
        );
        return Ok(e.final_languages[0].clone());
    }
    Ok(if args
        .first()
        .or(config.file.as_ref())
        .is_some_and(|p| p.ends_with(".rs"))
    {
        "rust"
    } else {
        "airr"
    }
    .into())
}

pub(super) fn entry(config: &Config, lang: &str, files: &Tree) -> Result<String> {
    if let Some(e) = &config.experiment {
        return e.files.get(lang).cloned().context("missing language path");
    }
    if let Some(file) = &config.file {
        return Ok(file.clone());
    }
    let names = if lang == "rust" {
        ["src/lib.rs", "src/main.rs", "lib.rs", "main.rs"]
    } else {
        ["src/lib.airr", "src/main.airr", "app.airr", "main.airr"]
    };
    if let Some(name) = names.iter().find(|n| files.contains_key(**n)) {
        return Ok((*name).into());
    }
    let mut candidates = files
        .keys()
        .filter(|name| name.ends_with(if lang == "rust" { ".rs" } else { ".airr" }));
    let name = candidates
        .next()
        .context("no source found, specify --file")?;
    ensure!(
        candidates.next().is_none(),
        "multiple source files, specify --file"
    );
    Ok(name.clone())
}

// Read the compiler's complete stderr before shortening diagnostics for chat.
// Fail closed on missing, malformed or conflicting evidence from any unit.
fn trusted_z3(stderr: &str) -> Option<u64> {
    let mut total = None;
    for fields in stderr.lines().filter_map(|s| s.strip_prefix("VC core=")) {
        let (core, rest) = fields.split_once(" linear_cases=")?;
        let (cases, trusted) = rest.split_once(" trusted_z3=")?;
        core.parse::<u64>().ok()?;
        cases.parse::<u64>().ok()?;
        total = Some(u64::checked_add(total.unwrap_or(0), trusted.parse().ok()?)?);
    }
    total
}

fn diagnostic(text: &str) -> String {
    const HALF: usize = 8192;
    if text.len() <= HALF * 2 {
        return text.to_owned();
    }
    let first = text.floor_char_boundary(HALF);
    let last = text.ceil_char_boundary(text.len() - HALF);
    format!("{}\n...\n{}", &text[..first], &text[last..])
}

pub(super) fn invoke(mut command: Command, args: &[&str], timeout: Duration) -> Result<Json> {
    let start = Instant::now();
    let program = match command.get_program().to_str() {
        Some("/proc/self/exe") => "airr",
        Some("rustc") => "rustc",
        Some("cargo") => "cargo",
        _ => "test-binary",
    };
    let output = driver::output(command.args(args), timeout)?;
    let stderr = String::from_utf8_lossy(&output.stderr);
    let mut text = String::from_utf8_lossy(&output.stdout).into_owned();
    text.push_str(&stderr);
    let detail =
        serde_json::from_str::<Json>(text.trim()).unwrap_or_else(|_| json!(diagnostic(&text)));
    let mut report = json!({"program":program,"command":args,"exit":output.status.code(),
        "status":if output.status.success() {"passed"}else{"failed"},
        "output":detail,"elapsed_ms":start.elapsed().as_millis() as u64});
    if args.contains(&"--vc-report") {
        report["trusted_z3"] = json!(trusted_z3(&stderr));
    }
    Ok(report)
}

fn check(
    h: &Harness,
    dir: &Path,
    file: &str,
    lang: &str,
    action: &str,
    target: Option<&str>,
    timeout: Duration,
) -> Result<Json> {
    let path = tree::path(dir, file)?;
    ensure!(path.is_file(), "missing source {file}");
    if lang == "rust" {
        ensure!(
            matches!(action, "check" | "test") && target.is_none() && file.ends_with(".rs"),
            "expected a Rust source"
        );
        let project = path
            .ancestors()
            .skip(1)
            .take_while(|d| d.starts_with(dir))
            .find(|p| p.join("Cargo.toml").is_file());
        if let Some(root) = project {
            let mut command = model::tool(root, "cargo");
            command.env("CARGO_TARGET_DIR", dir.join("target"));
            let mut args = vec![action, "--offline"];
            if root.join("Cargo.lock").exists() {
                args.push("--locked");
            }
            return invoke(command, &args, timeout);
        }
        let tmp = tempfile::tempdir()?;
        let bin = tmp.path().join("draft");
        let mut cmd = model::tool(dir, "rustc");
        cmd.arg("-o").arg(&bin);
        let mut result = invoke(
            cmd,
            &[
                "--edition=2021",
                if action == "test" {
                    "--test"
                } else {
                    "--crate-type=lib"
                },
                file,
            ],
            timeout,
        )?;
        if action == "test" && result["status"] == "passed" {
            result = invoke(model::tool(dir, bin), &[], timeout)?;
        }
        return Ok(result);
    }
    ensure!(file.ends_with(".airr"), "expected an AirR file");
    let mut args = vec![action, "--offline"];
    let mut cwd = dir;
    let mut arg = file;
    if h.run.config.experiment.is_some() {
        cwd = path.parent().unwrap();
        arg = path.file_name().unwrap().to_str().unwrap();
    }
    let conditional = target.is_some() || action == "check-all";
    if conditional {
        args = vec!["plan", "--offline", "--vc=native", "--brief"];
        if let Some(name) = target {
            args.extend(["--target", name]);
        } else {
            args.push("--all-targets");
        }
        args.push(if action == "test" {
            "--smoke"
        } else {
            "--used-proofs"
        });
        args.push(arg);
    } else if action == "plan" {
        args.extend(["--vc=native", "--json", arg]);
    } else if action == "check" {
        if h.run
            .config
            .experiment
            .as_ref()
            .is_some_and(|e| e.verified_airr_required)
        {
            args.push("--vc=native");
        }
        args.extend(["--vc-report", arg]);
    } else if h.run.config.experiment.is_some() || !matches!(arg, "src/lib.airr" | "src/main.airr")
    {
        args.push(arg);
    }
    let mut report = invoke(model::compiler(cwd), &args, timeout)?;
    if conditional {
        report["conditional"] = json!(true);
        if report["output"]["status"] != "locally_checked"
            || (action == "test" && !model::smoke_complete(&report["output"]))
        {
            report["status"] = json!("failed");
        }
    } else if action == "plan" && report["output"]["status"] != "checked" {
        report["status"] = json!("failed");
    }
    Ok(report)
}

pub fn inspect(h: &Harness, agent: &str, action: &str, mut args: Vec<String>) -> Result<Json> {
    let dir = h.draft(agent);
    let config = &h.run.config;
    let (version, files) = h.snapshot_version(agent, action)?;
    let timeout = Duration::from_secs(config.budget.turn_seconds);
    let mut result = match action {
        "diff" if args.is_empty() => {
            json!({"diff":tree::diff(&h.root,&h.run.baseline,&files)?,"status":"ok"})
        }
        "query" => {
            if let Some(root) = option(&mut args, "--root")? {
                ensure!(
                    args.first().is_some_and(|a| a == "search")
                        && !args.iter().any(|a| a == "--root")
                        && tree::path(&dir, &root)?.is_dir()
                        && files.keys().any(|file| Path::new(file).starts_with(&root)),
                    "search root must be a directory in the draft"
                );
                args.extend(["--root".into(), root]);
            }
            ensure!(
                args.len() >= 2
                    && !args
                        .iter()
                        .any(|a| a.split(':').next().is_some_and(
                            |s| Path::new(s).is_absolute() || s.split('/').any(|p| p == "..")
                        )),
                "query expects a draft-relative target"
            );
            let mut argv = vec!["query"];
            argv.extend(args.iter().map(String::as_str));
            if !argv.contains(&"--brief") && !argv.contains(&"--json") {
                argv.push("--json");
            }
            invoke(model::compiler(&dir), &argv, timeout)?
        }
        "check" | "test" | "plan" | "preflight" => {
            let lang = language(config, &mut args, &dir, false)?;
            let target = option(&mut args, "--target")?;
            let all = flag(&mut args, "--all-targets");
            ensure!(
                !all || (action == "check" && target.is_none()),
                "expected check --all-targets"
            );
            ensure!(
                target.is_none() || matches!(action, "check" | "test"),
                "unexpected target"
            );
            ensure!(args.len() <= 1, "expected one file");
            let file = match args.pop() {
                Some(name) => name,
                None => entry(config, &lang, &files)?,
            };
            ensure!(files.contains_key(&file), "file is outside the draft");
            let layout = action == "preflight";
            let mut r = if layout
                || (lang == "airr"
                    && config.spec.is_some()
                    && file == entry(config, &lang, &files)?)
            {
                ensure!(lang == "airr", "preflight needs an AirR draft");
                solo::preflight(config, &tree::path(&dir, &file)?, None)?
            } else {
                Json::Null
            };
            if !layout && r["status"] != "failed" {
                let op = if all { "check-all" } else { action };
                r = check(h, &dir, &file, &lang, op, target.as_deref(), timeout)?;
            }
            r["file"] = json!(file);
            if let Some(name) = target {
                r["target"] = json!(name);
                solo::diagnose(h, agent, &mut r)?;
            }
            r["language"] = json!(lang);
            r
        }
        _ => bail!("unsupported draft tool"),
    };
    result["draft"] = json!(version);
    result["draft_sha256"] = json!(hash(serde_json::to_vec(&files)?));
    h.event(agent, action, model::field(&result, "status")?, &result)?;
    Ok(result)
}

// Exact commands avoid a shared request file for independent native subagents.
pub(super) const DRAFT_COMMANDS: &[&str] = &[
    "airr galactic tool test",
    "airr galactic tool test --language rust",
    "airr galactic tool check",
    "airr galactic tool check --language rust",
    "airr galactic tool diff",
];

pub fn tool(args: Vec<String>) -> Result<ExitCode> {
    let root = PathBuf::from(std::env::var("AIRR_GALACTIC_RUN")?);
    let h = Harness::open(root)?;
    let id = std::env::var("AIRR_GALACTIC_ATTEMPT")?;
    let agent: String =
        h.db.query_row(
            "SELECT role FROM attempts WHERE id=? AND status='running'",
            [id],
            |r| r.get(0),
        )
        .context("expired attempt")?;
    ensure!(std::env::current_dir()? == h.draft(&agent), "wrong draft");
    let structured = args == ["--stdin"];
    let mut request: Vec<String> = if structured {
        ensure!(
            h.run.config.airr_solo() || h.run.config.frozen(),
            "unexpected structured call"
        );
        let mut bytes = Vec::new();
        std::io::stdin()
            .take(wire::LIMIT as u64 + 1)
            .read_to_end(&mut bytes)?;
        ensure!(bytes.len() <= wire::LIMIT, "oversize request");
        serde_json::from_slice(&bytes)?
    } else if args.is_empty() {
        read("request.json")?
    } else {
        ensure!(
            !h.run.config.frozen()
                && DRAFT_COMMANDS
                    .contains(&format!("airr galactic tool {}", args.join(" ")).as_str()),
            "unsupported draft command"
        );
        args
    };
    if structured && h.run.config.frozen() {
        if !request.first().is_some_and(|a| a == "project") {
            return client::run("request".into(), vec![serde_json::to_string(&request)?]);
        }
        request.remove(0);
    }
    ensure!(!request.is_empty(), "empty request");
    let action = request.remove(0);
    let mut out = match action.as_str() {
        "history" | "restore" | "edit" => solo::command(&h, &agent, &action, &request)?,
        "signature" if h.run.config.airr_solo() => probes::signatures(&h, &request)?,
        _ => inspect(&h, &agent, &action, request)?,
    };
    out["method"] = json!(action);
    println!("{out}");
    Ok(if out["status"] == "failed" {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}

fn report(h: &mut Harness, name: &str, result: Json) -> Result<bool> {
    let passed = result["status"] == "passed";
    h.event("operator", name, model::field(&result, "status")?, &result)?;
    h.run.checks.push(result);
    h.save()?;
    Ok(passed)
}

fn verify(h: &mut Harness, files: &Tree, lang: &str, file: &str) -> Result<bool> {
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    tree::materialize(&h.root, root, files)?;
    let config = h.run.config.clone();
    let timeout = |h: &Harness| config.budget.remaining(h.elapsed());
    let source = tree::path(root, file)?;
    let cwd = source.parent().unwrap();
    let arg = source.file_name().unwrap().to_str().unwrap();
    if lang == "airr"
        && let Some(spec) = &config.spec
    {
        let path = dir.path().join(".spec.json");
        write(&path, serde_json::to_vec(spec)?)?;
        let mut result = invoke(
            model::compiler(cwd),
            &[
                "plan",
                "--offline",
                "--work",
                "--spec",
                path.to_str().unwrap(),
                arg,
            ],
            timeout(h)?,
        )?;
        if result["output"]["pending"]["tasks"] != 0 {
            result["status"] = json!("failed");
        }
        if !report(h, "contract", result)? {
            return Ok(false);
        }
    }
    if let Some(target) = &config.target {
        let r = check(h, root, file, lang, "check", Some(target), timeout(h)?)?;
        if !report(h, "target", r)? {
            return Ok(false);
        }
    }
    let strict = config
        .experiment
        .as_ref()
        .is_some_and(|e| e.verified_airr_required);
    if strict {
        let cert = root.join(".proof.json");
        for mode in ["--emit-vc", "--replay-vc"] {
            let mut r = invoke(
                model::compiler(cwd),
                &[
                    "check",
                    "--offline",
                    "--vc=native",
                    "--vc-report",
                    "--proof-axioms=airr-strict",
                    mode,
                    cert.to_str().unwrap(),
                    arg,
                ],
                timeout(h)?,
            )?;
            if r["trusted_z3"] != 0 {
                r["missing_proof_report"] =
                    json!(r["status"] == "passed" && r["trusted_z3"].is_null());
                r["status"] = json!("failed");
            }
            if !report(h, "proof", r)? {
                return Ok(false);
            }
        }
    }
    let mut entries = vec![file];
    if config.experiment.is_none() && lang == "airr" {
        for name in ["src/lib.airr", "src/main.airr"] {
            if files.contains_key(name) && name != file {
                entries.push(name);
            }
        }
        for name in tree::changed(&h.run.baseline, files) {
            if name.ends_with(".airr") && !name.contains('/') && name != file {
                entries.push(files.get_key_value(name).unwrap().0.as_str());
            }
        }
    }
    let mut project_tests = false;
    for name in entries {
        for action in ["check", "test"] {
            if action == "check" && strict {
                continue;
            }
            if action == "test" && matches!(name, "src/main.airr" | "src/lib.airr") {
                if project_tests {
                    continue;
                }
                project_tests = true;
            }
            let mut r = check(h, root, name, lang, action, None, timeout(h)?)?;
            r["language"] = json!(lang);
            if !report(h, action, r)? {
                return Ok(false);
            }
        }
    }
    if !project_tests
        && lang == "airr"
        && config.experiment.is_none()
        && files
            .keys()
            .any(|name| name.starts_with("tests/") && name.ends_with(".airr"))
    {
        let r = invoke(model::compiler(root), &["test", "--offline"], timeout(h)?)?;
        if !report(h, "test", r)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn submit(h: &mut Harness, mut args: Vec<String>) -> Result<()> {
    ensure!(
        h.run.receipt.is_none() && h.run.candidate.is_none(),
        "already submitted"
    );
    meter::check(h, "architect")?;
    ensure!(
        archive::compiler_digest()? == h.run.compiler_sha256,
        "compiler changed"
    );
    let config = h.run.config.clone();
    let dir = h.draft("architect");
    let lang = language(&config, &mut args, &dir, true)?;
    let mut state = archive::state(&h.db)?;
    if let Some(e) = &config.experiment {
        ensure!(
            e.final_languages.contains(&lang),
            "language not allowed for submission"
        );
    }
    ensure!(args.is_empty(), "submit accepts --language only");
    let mut files = h.snapshot("architect", "submit")?;
    let name = entry(&config, &lang, &files)?;
    if config.frozen() {
        ensure!(
            state.phase == "sealed",
            "blocked: unresolved contract assignments"
        );
        // Recovery works on task copies. The assembled publisher revision
        // below is the sole project source for these declarations.
        if state.config["architect_recovery"] == true {
            for task in &state.tasks {
                let path = format!("drafts/{}.airr", task.task_id);
                if !h.run.baseline.contains_key(&path) {
                    files.remove(&path);
                }
            }
        }
        let text = archive::source(&h.root, &h.db, state.revision)?;
        ensure!(
            hash(&text) == state.source_sha256,
            "published source changed"
        );
        files.insert(name.clone(), archive::put(&h.root, text.as_bytes())?);
    }
    tree::validate(&h.run.baseline, &files, &config)?;
    let digest = files
        .get(&name)
        .context("missing submission source")?
        .clone();
    if let Some(e) = &config.experiment {
        // Exclude prototypes, edits to supporting files and local build artifacts.
        files = h.run.baseline.clone();
        for other in e.files.values() {
            files.remove(other);
        }
        files.insert(name.clone(), digest.clone());
    }
    h.run.checks.clear();
    if !verify(h, &files, &lang, &name)? {
        h.record("failed", Some("final checks failed".into()))?;
        return Ok(());
    }
    let tx = h.db.unchecked_transaction()?;
    let submission = json!({"language":lang,"source_sha256":digest,
        "tree_sha256":hash(serde_json::to_vec(&files)?),"plan_sha256":state.plan_sha256});
    h.event("architect", "submit", "published", &submission)?;
    if let Some(e) = &config.experiment {
        // A contract team already sealed the publisher revision. Project
        // submissions allocate their seal only after the clean checks pass.
        let seq = if let Some(seq) = state.seal_seq {
            ensure!(state.source_sha256 == digest, "publisher seal mismatch");
            seq
        } else {
            let seq = h.event("operator", "seal", "sealed", &submission)?;
            tx.execute(
                "INSERT INTO seals VALUES(?,?,?,NULL)",
                params![seq, state.plan_sha256, digest],
            )?;
            state.seal_seq = Some(seq);
            state.phase = "sealed".into();
            state.source_sha256 = digest.clone();
            tx.execute(
                "UPDATE experiment SET state=? WHERE id=1",
                [serde_json::to_string(&state)?],
            )?;
            seq
        };
        let receipt = json!({"version":1,"run_id":state.run_id,"seal_seq":seq,"language":lang,
            "source_sha256":digest,"compiler_sha256":h.run.compiler_sha256,"toolchain_sha256":e.toolchain_sha256,
            "cases_sha256":e.cases_sha256,"spec_sha256":state.spec_sha256,"plan_sha256":state.plan_sha256,
            "budget_sha256":state.budget_sha256,"policy_sha256":hash(serde_json::to_vec(e)?),
            "config_sha256":hash(config.policy().to_string())});
        let sealed = h.root.join("sealed");
        fs::create_dir_all(&sealed)?;
        write(
            sealed.join(if lang == "airr" { "app.airr" } else { "lib.rs" }),
            archive::object(&h.root, &digest)?,
        )?;
        write(
            sealed.join("receipt.json"),
            serde_json::to_vec_pretty(&receipt)?,
        )?;
        h.run.receipt = Some(receipt);
        h.run.status = "sealed".into();
    } else {
        h.run.status = "ready".into();
    }
    h.run.candidate = Some(files);
    h.run.elapsed_ms = h.elapsed();
    h.run.error = None;
    h.event(
        "operator",
        "run",
        &h.run.status,
        &json!({"receipt":h.run.receipt,"elapsed_ms":h.run.elapsed_ms}),
    )?;
    h.save()?;
    tx.commit()?;
    Ok(())
}

pub fn finalize(h: &mut Harness, args: Vec<String>) -> Result<Json> {
    ensure!(
        args.len() == 1 && h.run.status == "sealed",
        "expected a sealed run and one result"
    );
    let result: Json = read(&args[0])?;
    let receipt = h.run.receipt.as_ref().context("missing receipt")?;
    let mut state = archive::state(&h.db)?;
    ensure!(
        result["receipt"] == *receipt
            && state.phase == "sealed"
            && receipt["seal_seq"] == json!(state.seal_seq)
            && receipt["run_id"] == state.run_id
            && receipt["source_sha256"] == state.source_sha256
            && receipt["spec_sha256"] == state.spec_sha256
            && receipt["budget_sha256"] == state.budget_sha256
            && receipt["plan_sha256"] == state.plan_sha256,
        "stale acceptance result"
    );
    let sealed = h.root.join("sealed");
    ensure!(
        read::<Json>(sealed.join("receipt.json"))? == *receipt
            && hash(fs::read(sealed.join(if receipt["language"] == "airr" {
                "app.airr"
            } else {
                "lib.rs"
            }))?)
                == receipt["source_sha256"],
        "sealed input changed"
    );
    let verified = receipt["language"] == "airr"
        && result["verification"] == "checked_and_replayed"
        && result["trusted_z3"] == 0;
    let passed = result["differential"] == "passed"
        && result["cases"].as_u64().unwrap_or(0) > 0
        && result["restrictions"] == "passed"
        && (!h
            .run
            .config
            .experiment
            .as_ref()
            .unwrap()
            .verified_airr_required
            || verified);
    h.run.status = if passed { "accepted" } else { "rejected" }.into();
    h.run.result = Some(result.clone());
    let tx = h.db.unchecked_transaction()?;
    state.status.clone_from(&h.run.status);
    state.phase = "finished".into();
    ensure!(
        tx.execute(
            "UPDATE seals SET result=? WHERE seq=? AND source_sha256=? AND result IS NULL",
            params![result.to_string(), state.seal_seq, state.source_sha256]
        )? == 1,
        "missing or finalized seal"
    );
    tx.execute(
        "UPDATE experiment SET state=? WHERE id=1",
        [serde_json::to_string(&state)?],
    )?;
    h.event("operator", "finalize", &h.run.status, &result)?;
    h.save()?;
    tx.commit()?;
    Ok(json!({"status":h.run.status,"verified":verified}))
}
