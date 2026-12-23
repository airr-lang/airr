//! Operator commands. The publisher lock covers the whole run, including
//! validation. Only the publisher can turn a mutable draft into a submission.
use super::*;
use archive::Archive;
use tree::Tree;

pub(super) mod branches;
pub(super) mod drafts;
mod driver;
mod meter;
mod opencode;
pub(super) mod probes;
mod project;
mod prompts;
mod recovery;
mod scheduler;
mod solo;
mod transcript;
mod tree;

#[derive(Clone, Copy, PartialEq, Serialize, Deserialize, Default)]
#[serde(rename_all = "lowercase")]
enum Mode {
    #[default]
    Solo,
    Native,
    Galactic,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Experiment {
    files: BTreeMap<String, String>,
    final_languages: Vec<String>,
    /// The operator supplies an isolated solver container. Local runs keep
    /// the restricted command set unless the experiment explicitly opts in.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    container_shell: bool,
    #[serde(default)]
    verified_airr_required: bool,
    cases_sha256: String,
    toolchain_sha256: String,
}

/// Display metadata is independent of the provider's routing identifier.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ModelProfile {
    name: String,
    reasoning_effort: String,
    context_tokens: u64,
}

#[derive(Default, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Config {
    mode: Mode,
    workers: usize,
    driver: Option<String>,
    model: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    model_profile: Option<ModelProfile>,
    file: Option<String>,
    target: Option<String>,
    inputs: Vec<String>,
    writable: Vec<String>,
    budget: meter::Budget,
    experiment: Option<Experiment>,
    spec: Option<Json>,
    messages: BTreeMap<String, String>,
    fork: bool,
}

impl Config {
    fn container_shell(&self) -> bool {
        self.experiment.as_ref().is_some_and(|e| e.container_shell)
    }

    fn frozen(&self) -> bool {
        self.mode == Mode::Galactic && self.spec.is_some()
    }

    fn airr_solo(&self) -> bool {
        self.mode == Mode::Solo
            && self.experiment.as_ref().map_or_else(
                || {
                    self.file
                        .as_ref()
                        .is_none_or(|name| name.ends_with(".airr"))
                },
                |e| e.verified_airr_required,
            )
    }

    fn guide(&self) -> Option<&str> {
        if self.airr_solo() || self.frozen() && self.fork {
            return self.messages.get("guide").map(String::as_str);
        }
        None
    }

    fn driver(&self) -> &str {
        self.driver.as_deref().unwrap_or("opencode")
    }

    fn policy(&self) -> Json {
        let messages: BTreeMap<_, _> = self.messages.iter().map(|(k, v)| (k, hash(v))).collect();
        let mut policy = json!({"mode": self.mode, "driver": self.driver(), "model": self.model,
            "workers":self.workers, "fork":self.fork, "budget":self.budget,
            "writable":self.writable,"inputs":self.inputs, "experiment":self.experiment,
            "spec_sha256":self.spec.as_ref().map(|spec|hash(spec.to_string())),
            "messages":messages});
        if let Some(profile) = &self.model_profile {
            policy["model_profile"] = json!(profile);
        }
        policy
    }

    fn validate(&self) -> Result<()> {
        if let Some(profile) = &self.model_profile {
            ensure!(
                !profile.name.trim().is_empty() && profile.context_tokens > 0,
                "invalid model profile"
            );
        }
        ensure!(
            matches!(
                (self.mode, self.workers),
                (Mode::Solo, 0) | (Mode::Native | Mode::Galactic, 1..=64)
            ),
            "use 1 to 64 workers in team modes and none in solo mode"
        );
        ensure!(
            !self.fork || self.mode == Mode::Galactic,
            "fork needs Galactic workers"
        );
        for name in self.inputs.iter().chain(&self.writable).chain(&self.file) {
            tree::relative(name)?;
        }
        ensure!(
            self.target.is_none() || self.file.is_some(),
            "--target requires --file"
        );
        if let Some(spec) = &self.spec {
            for key in ["entry", "head", "budget"] {
                model::field(spec, key)?;
            }
            ensure!(spec["shared"].is_string(), "missing spec.shared");
            crate::plan::frozen_entries(spec).map_err(anyhow::Error::msg)?;
        }
        if let Some(e) = &self.experiment {
            for key in [&e.toolchain_sha256, &e.cases_sha256] {
                ensure!(
                    key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit()),
                    "expected SHA-256 digest"
                );
            }
            ensure!(
                !e.final_languages.is_empty()
                    && e.final_languages.iter().all(|l| e.files.contains_key(l)),
                "missing submission path"
            );
            for (lang, name) in &e.files {
                tree::relative(name)?;
                ensure!(
                    matches!(lang.as_str(), "airr" | "rust")
                        && name.ends_with(if lang == "rust" { ".rs" } else { ".airr" })
                        && tree::writable(self, name),
                    "invalid {lang} draft"
                );
            }
            if e.verified_airr_required || self.frozen() {
                ensure!(
                    e.final_languages == ["airr"] && self.spec.is_some(),
                    "verified delivery requires a frozen AirR specification and only AirR"
                );
            }
        }
        self.budget.validate()?;
        driver::select(self.driver())?.capabilities().require(self)
    }
}

#[derive(Serialize, Deserialize)]
struct Run {
    version: u32,
    project: PathBuf,
    goal: String,
    config: Config,
    compiler_sha256: String,
    templates: BTreeMap<String, String>,
    baseline: Tree,
    status: String,
    elapsed_ms: u64,
    candidate: Option<Tree>,
    checks: Vec<Json>,
    receipt: Option<Json>,
    result: Option<Json>,
    error: Option<String>,
}

struct Harness {
    dynamic: bool,
    root: PathBuf,
    db: Connection,
    run: Run,
    start: Instant,
    offset_ms: u64,
}

pub(super) fn exists(root: &Path) -> bool {
    archive::database(root).is_ok_and(|db| managed(&db))
}

pub(super) fn managed(db: &Connection) -> bool {
    db.table_exists(None, "harness").unwrap_or(false)
}

fn load(db: &Connection) -> Result<Run> {
    let raw: String = db
        .query_row("SELECT state FROM harness WHERE id=1", [], |r| r.get(0))
        .context("expected a Galactic project run")?;
    let run: Run = serde_json::from_str(&raw)?;
    ensure!(run.version == 1, "unsupported project archive");
    Ok(run)
}

fn work(root: &Path, config: &Config, agent: &str) -> PathBuf {
    let seat = client::workspace(root, agent, 1);
    if config.frozen() {
        seat
    } else {
        seat.join("work")
    }
}

impl Harness {
    fn open(root: PathBuf) -> Result<Self> {
        let mut db = Connection::open_with_flags(
            root.join(archive::DATABASE),
            rusqlite::OpenFlags::SQLITE_OPEN_READ_WRITE,
        )?;
        db.busy_timeout(Duration::from_secs(10))?;
        // Concurrent tools read the publisher revision before inserting their
        // draft event. Acquire the writer slot before taking that snapshot.
        db.set_transaction_behavior(rusqlite::TransactionBehavior::Immediate);
        let run = load(&db)?;
        let dynamic = db.table_exists(None, "branches")?;
        let offset_ms = run.elapsed_ms;
        Ok(Self {
            dynamic,
            root,
            db,
            run,
            start: Instant::now(),
            offset_ms,
        })
    }

    fn elapsed(&self) -> u64 {
        self.offset_ms + self.start.elapsed().as_millis() as u64
    }

    fn draft(&self, agent: &str) -> PathBuf {
        work(&self.root, &self.run.config, agent)
    }

    fn event(&self, agent: &str, action: &str, status: &str, data: &Json) -> Result<i64> {
        let rev: i64 = self
            .db
            .query_row("SELECT max(revision) FROM revisions", [], |row| row.get(0))?;
        archive::event(&self.db, agent, None, action, status, rev as u64, data)
    }

    fn save(&self) -> Result<()> {
        self.db.execute(
            "UPDATE harness SET state=? WHERE id=1",
            [serde_json::to_string(&self.run)?],
        )?;
        Ok(())
    }

    fn record(&mut self, status: &str, error: Option<String>) -> Result<()> {
        self.run.elapsed_ms = self.elapsed();
        self.run.status = status.into();
        self.run.error = error;
        let tx = self.db.unchecked_transaction()?;
        self.event(
            "operator",
            "run",
            status,
            &json!({"elapsed_ms":self.run.elapsed_ms,"error":self.run.error}),
        )?;
        self.save()?;
        tx.commit()?;
        Ok(())
    }

    fn snapshot(&self, agent: &str, action: &str) -> Result<Tree> {
        Ok(self.snapshot_version(agent, action)?.1)
    }

    fn snapshot_version(&self, agent: &str, action: &str) -> Result<(i64, Tree)> {
        let files = tree::capture(&self.root, &self.draft(agent), &self.run.config, false)?;
        let digest = hash(serde_json::to_vec(&files)?);
        let tx = self.db.unchecked_transaction()?;
        let seq = self.event(agent, "draft", action, &json!({"sha256":digest}))?;
        tx.execute(
            "INSERT INTO drafts VALUES(?,?,?,?)",
            params![seq, agent, digest, serde_json::to_string(&files)?],
        )?;
        tx.commit()?;
        Ok((seq, files))
    }
}

fn new_run(mut args: Vec<String>) -> Result<ExitCode> {
    let mut config: Config = option(&mut args, "--config")?
        .map(read)
        .transpose()?
        .unwrap_or_default();
    let preview = flag(&mut args, "--preview");
    let prepare = flag(&mut args, "--prepare");
    let project = PathBuf::from(option(&mut args, "--project")?.unwrap_or_else(|| ".".into()))
        .canonicalize()?;
    ensure!(project.is_dir(), "expected project directory");
    let dir = option(&mut args, "--run-dir")?;
    if let Some(mode) = option(&mut args, "--mode")? {
        config.mode = serde_json::from_value(json!(mode))?;
    } else if config.mode == Mode::Solo
        && (config.workers > 0 || args.iter().any(|a| a == "--workers"))
    {
        config.mode = Mode::Galactic;
    }
    if let Some(count) = option(&mut args, "--workers")? {
        config.workers = count.parse()?;
    } else if config.workers == 0 && config.mode != Mode::Solo {
        config.workers = 5;
    }
    config.fork |= flag(&mut args, "--fork");
    for (name, field) in [
        ("--driver", &mut config.driver),
        ("--model", &mut config.model),
        ("--file", &mut config.file),
        ("--target", &mut config.target),
    ] {
        if let Some(value) = option(&mut args, name)? {
            *field = Some(value);
        }
    }
    config.budget.options(&mut args)?;
    if let Some(spec) = option(&mut args, "--spec")? {
        config.spec = Some(read(spec)?);
    }
    if let Some(folder) = option(&mut args, "--prompts")? {
        for name in ["first", "dispatch", "resume", "worker-resume", "guide"] {
            let path = Path::new(&folder).join(format!("{name}.md"));
            if path.try_exists()? {
                config
                    .messages
                    .insert(name.into(), fs::read_to_string(path)?);
            }
        }
        ensure!(
            config.messages.contains_key("first"),
            "expected first.md in --prompts"
        );
    }
    ensure!(
        args.len() == 1 && !args[0].trim().is_empty() && !(preview && prepare),
        "{HELP}"
    );
    config.validate()?;
    let tmp = preview.then(tempfile::tempdir).transpose()?;
    let run_id = nonce::<12>()?;
    let root = match (&tmp, dir) {
        (Some(t), _) => t.path().to_owned(),
        (_, Some(p)) => PathBuf::from(p),
        _ => project.join(".galactic").join(&run_id),
    };
    fs::create_dir_all(&root)?;
    ensure!(
        !root.is_symlink() && fs::read_dir(&root)?.next().is_none(),
        "expected an empty run directory"
    );
    let root = root.canonicalize()?;
    ensure!(
        !project.starts_with(&root),
        "run directory contains the project"
    );
    fs::set_permissions(&root, fs::Permissions::from_mode(0o700))?;
    fs::create_dir(root.join("objects"))?;
    let baseline = tree::capture(&root, &project, &config, true)?;
    if let Some(name) = &config.file {
        ensure!(baseline.contains_key(name), "unknown project file {name}");
    }
    for name in &config.inputs {
        ensure!(
            baseline
                .keys()
                .any(|file| Path::new(file).starts_with(name)),
            "missing input {name}"
        );
    }
    let spec = config
        .spec
        .clone()
        .unwrap_or(json!({"baseline":hash(serde_json::to_vec(&baseline)?)}));
    let state = State {
        run_id,
        spec_sha256: hash(spec.to_string()),
        spec,
        budget_sha256: hash(serde_json::to_vec(&config.budget)?),
        config: json!({"workers":config.workers,"budget":{"reviews":0},"managed":true,
            "dynamic":config.frozen() && config.fork,"architect_recovery":config.frozen() && config.fork,"project_draft":!config.frozen()}),
        phase: "planning".into(),
        status: "incomplete".into(),
        source_sha256: hash(""),
        ..State::default()
    };
    let archive = Archive::open(&root, Some(state))?;
    let compiler_sha256 = archive.db.query_row(
        "SELECT json_extract(detail,'$.compiler_sha256') FROM events WHERE method='init'",
        [],
        |r| r.get(0),
    )?;
    let run = Run {
        version: 1,
        project,
        goal: args.remove(0),
        config,
        compiler_sha256,
        templates: prompts::templates(),
        baseline,
        status: "prepared".into(),
        elapsed_ms: 0,
        candidate: None,
        checks: vec![],
        receipt: None,
        result: None,
        error: None,
    };
    let draft = work(&root, &run.config, "architect");
    tree::materialize(&root, &draft, &run.baseline)?;
    archive.db.execute_batch("CREATE TABLE harness(id INTEGER PRIMARY KEY,state TEXT NOT NULL);
        CREATE TABLE drafts(seq INTEGER PRIMARY KEY,agent TEXT,digest TEXT,files TEXT);
        CREATE TABLE jobs(id TEXT PRIMARY KEY,unit TEXT,agent TEXT,pid INTEGER,session TEXT,at_ms INTEGER);
        CREATE TABLE steps(session TEXT,message TEXT,attempt TEXT,usage TEXT,PRIMARY KEY(session,message));")?;
    if archive.state.config["dynamic"] == true {
        branches::init(&archive.db)?;
    }
    archive.db.execute(
        "INSERT INTO harness VALUES(1,?)",
        [serde_json::to_string(&run)?],
    )?;
    fs::create_dir(root.join("messages"))?;
    let h = Harness::open(root)?;
    h.snapshot("architect", "baseline")?;
    if preview {
        println!("{}", prompts::preview(&h)?);
        return Ok(ExitCode::SUCCESS);
    }
    if prepare {
        println!("{}", summary(&h.root, &h.db)?);
        return Ok(ExitCode::SUCCESS);
    }
    drive(h, archive)
}

fn drive(mut h: Harness, archive: Archive) -> Result<ExitCode> {
    ensure!(
        matches!(
            h.run.status.as_str(),
            "prepared" | "running" | "blocked" | "interrupted" | "failed"
        ),
        "run is already {}",
        h.run.status
    );
    ensure!(
        archive::compiler_digest()? == h.run.compiler_sha256,
        "compiler changed since preparation"
    );
    eprintln!("Galactic run {}", h.root.display());
    h.record("running", h.run.error.clone())?;
    // Only the socket publisher takes ownership. In the other modes keep
    // the archive lock here until the final checks and submission complete.
    let publisher = if h.run.config.frozen() {
        Some(archive)
    } else {
        None
    };
    let result = scheduler::run(&mut h, publisher).and_then(|_| project::submit(&mut h, vec![]));
    if let Err(why) = result {
        let message = format!("{why:#}");
        h.record(
            if message.starts_with("blocked") {
                "blocked"
            } else {
                "interrupted"
            },
            Some(message),
        )?;
    }
    println!("{}", summary(&h.root, &h.db)?);
    Ok(if matches!(h.run.status.as_str(), "ready" | "sealed") {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

pub(super) fn summary(root: &Path, db: &Connection) -> Result<Json> {
    let run = load(db)?;
    let draft = work(root, &run.config, "architect");
    let files = if let Some(files) = &run.candidate {
        files.clone()
    } else {
        let raw: String = db.query_row(
            "SELECT files FROM drafts WHERE agent='architect' ORDER BY seq DESC LIMIT 1",
            [],
            |r| r.get(0),
        )?;
        serde_json::from_str(&raw)?
    };
    let diff = tree::diff(root, &run.baseline, &files)?;
    let response: Option<String> = db
        .query_row(
            "SELECT json_extract(detail,'$.event.part.text') FROM events
        WHERE agent='architect' AND status='text' ORDER BY seq DESC LIMIT 1",
            [],
            |r| r.get(0),
        )
        .optional()?;
    let s = archive::state(db)?;
    Ok(
        json!({"version":1,"run_id":s.run_id,"run_dir":root,"draft":draft,"mode":run.config.mode,
        "status":run.status,"error":run.error,"elapsed_ms":run.elapsed_ms,"response":response,
        "driver":run.config.driver(),"policy":run.config.policy(),"checks":run.checks,"diff":diff,"receipt":run.receipt,
        "result":run.result,"usage":meter::summary(db,&run.config)?,
        "tasks":s.tasks.iter().map(Task::summary).collect::<Vec<_>>() }),
    )
}

pub(super) fn command(cmd: &str, mut args: Vec<String>) -> Result<ExitCode> {
    match cmd {
        "run" => return new_run(args),
        "driver" => {
            ensure!(args.len() <= 1, "{HELP}");
            let d = driver::select(args.first().map_or("opencode", String::as_str))?;
            println!("{}", serde_json::to_string(&d.capabilities())?);
            return Ok(ExitCode::SUCCESS);
        }
        "tool" => return project::tool(args),
        _ => (),
    }
    let root = if matches!(
        cmd,
        "resume" | "apply" | "view" | "report" | "finalize" | "reopen"
    ) {
        ensure!(!args.is_empty(), "{HELP}");
        args.remove(0)
    } else {
        option(&mut args, "--run-dir")?.context("expected --run-dir")?
    };
    let root = Path::new(&root).canonicalize()?;
    ensure!(exists(&root), "expected a Galactic project run");
    if cmd == "report" {
        ensure!(args.is_empty(), "{HELP}");
        let mut db = archive::database(&root)?;
        let tx = db.transaction()?;
        println!("{}", meter::report(&tx, &load(&tx)?.config)?);
        return Ok(ExitCode::SUCCESS);
    }
    if cmd == "view" {
        ensure!(args.is_empty(), "{HELP}");
        println!("{}", summary(&root, &archive::database(&root)?)?);
        return Ok(ExitCode::SUCCESS);
    }
    let preview = cmd == "resume" && flag(&mut args, "--preview");
    let publisher = (!preview).then(|| Archive::open(&root, None)).transpose()?;
    let mut h = Harness::open(root)?;
    if cmd == "resume" {
        if let Some(name) = option(&mut args, "--driver")? {
            driver::select(&name)?
                .capabilities()
                .require(&h.run.config)?;
            h.run.config.driver = Some(name);
        }
        ensure!(args.is_empty(), "{HELP}");
        if let Some(archive) = publisher {
            return drive(h, archive);
        }
        println!("{}", prompts::preview(&h)?);
        return Ok(ExitCode::SUCCESS);
    }
    let result = match cmd {
        "apply" => {
            let mut selected = vec![];
            while let Some(file) = option(&mut args, "--file")? {
                selected.push(file);
            }
            ensure!(args.is_empty(), "{HELP}");
            tree::apply(&h, selected)?
        }
        "submit" => {
            project::submit(&mut h, args)?;
            summary(&h.root, &h.db)?
        }
        "finalize" => project::finalize(&mut h, args)?,
        "reopen" => bail!("a project submission cannot be reopened"),
        "history" | "restore" => project::history(&h, cmd, args)?,
        _ => project::inspect(&h, "architect", cmd, args)?,
    };
    println!("{result}");
    Ok(
        if result["status"] == "failed" || result["status"] == "rejected" {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        },
    )
}

// The SQLite backup is the cutoff. Rebuild workspaces from the last recorded
// draft for each seat. Never copy a CLI home, socket or capability.
pub(super) fn backup(root: &Path, out: &Path, db: &Connection) -> Result<()> {
    let run = load(db)?;
    let mut keys = BTreeSet::new();
    keys.extend(run.baseline.values().cloned());
    if let Some(tree) = &run.candidate {
        keys.extend(tree.values().cloned());
    }
    let mut latest = BTreeMap::new();
    let mut stmt = db.prepare("SELECT d.agent,d.files,json_extract(e.detail,'$.task_id') IS NOT NULL FROM drafts d JOIN events e USING(seq) ORDER BY seq")?;
    let mut rows = stmt.query([])?;
    while let Some(row) = rows.next()? {
        let agent: String = row.get(0)?;
        tree::relative(&agent)?;
        let tree: Tree = serde_json::from_str(row.get_ref(1)?.as_str()?)?;
        keys.extend(tree.values().cloned());
        if row.get::<_, bool>(2)? {
            latest
                .entry(agent)
                .or_insert_with(|| run.baseline.clone())
                .extend(tree);
        } else {
            latest.insert(agent, tree);
        }
    }
    for key in keys {
        let data = archive::object(root, &key)?;
        archive::put(out, &data)?;
    }
    for (agent, files) in latest {
        tree::materialize(out, &work(out, &run.config, &agent), &files)?;
    }
    if run.config.frozen() {
        // The restored coordinator issues new local capabilities and pins.
        let copy = Connection::open(out.join(archive::DATABASE))?;
        copy.execute("DELETE FROM sessions", [])?;
        let s = archive::state(db)?;
        for task in s.tasks.iter().filter(|t| t.worker != "architect") {
            let dir = work(out, &run.config, &task.worker).join("drafts");
            fs::create_dir_all(&dir)?;
            write(
                dir.join(format!("{}.json", task.task_id)),
                json!({"base_revision":s.revision,
                "body_version":task.body_version,"sha256":hash(task.draft()?)})
                .to_string(),
            )?;
        }
    }
    fs::create_dir(out.join("messages"))?;
    let mut stmt = db.prepare("SELECT id FROM jobs")?;
    for id in stmt.query_map([], |r| r.get::<_, String>(0))? {
        let id = id?;
        tree::relative(&id)?;
        for ext in ["md", "json"] {
            let path = format!("messages/{id}.{ext}");
            write(out.join(&path), fs::read(root.join(&path))?)?;
        }
    }
    if let Some(receipt) = &run.receipt {
        let dir = out.join("sealed");
        fs::create_dir_all(&dir)?;
        let name = if receipt["language"] == "airr" {
            "app.airr"
        } else {
            "lib.rs"
        };
        write(
            dir.join(name),
            archive::object(root, model::field(receipt, "source_sha256")?)?,
        )?;
        write(
            dir.join("receipt.json"),
            serde_json::to_vec_pretty(receipt)?,
        )?;
    }
    Ok(())
}
