//! SQLite commits decide visibility. A Git staging ref protects objects
//! until the matching revision has been published and materialized.
use super::model::field;
use super::*;

pub const DATABASE: &str = "galactic.db";
const GIT: &str = "history/0001.git";
const BRANCH: &str = "refs/heads/run";
const STAGING: &str = "refs/galactic/staging";

pub fn git(dir: &Path, args: &[&str], input: &[u8]) -> Result<String> {
    let mut child = Command::new("git")
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_AUTHOR_NAME", "Galactic")
        .env("GIT_AUTHOR_EMAIL", "run@localhost")
        .env("GIT_COMMITTER_NAME", "Galactic")
        .env("GIT_COMMITTER_EMAIL", "run@localhost")
        .current_dir(dir)
        .args([
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "core.fsync=committed",
            "-c",
            "gc.auto=0",
        ])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child.stdin.take().unwrap().write_all(input)?;
    let out = child.wait_with_output()?;
    ensure!(
        out.status.success(),
        "git {}: {}",
        args[0],
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?)
}

pub(super) fn init_git(dir: &Path) -> Result<()> {
    fs::create_dir_all(dir)?;
    git(
        dir,
        &["init", "--bare", "--initial-branch=run", "--template="],
        &[],
    )?;
    Ok(())
}

pub fn database(root: &Path) -> Result<Connection> {
    let db = Connection::open_with_flags(
        root.join(DATABASE),
        rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY,
    )?;
    ensure!(
        db.query_row("pragma user_version", [], |r| r.get::<_, i64>(0))? == 1,
        "unsupported archive"
    );
    Ok(db)
}

pub fn state(db: &Connection) -> Result<State> {
    let raw: String = db.query_row("SELECT state FROM experiment WHERE id=1", [], |r| r.get(0))?;
    Ok(serde_json::from_str(&raw)?)
}

pub fn revision(db: &Connection, rev: u64) -> Result<State> {
    let raw: String = db
        .query_row(
            "SELECT state FROM revisions WHERE revision=?",
            [i64::try_from(rev)?],
            |r| r.get(0),
        )
        .context("unknown revision")?;
    Ok(serde_json::from_str(&raw)?)
}

pub fn source(root: &Path, db: &Connection, rev: u64) -> Result<String> {
    if rev == 0 {
        return Ok(String::new());
    }
    let (oid, digest): (String, String) = db.query_row(
        "SELECT oid,digest FROM revisions WHERE revision=?",
        [i64::try_from(rev)?],
        |r| Ok((r.get(0)?, r.get(1)?)),
    )?;
    ensure!(
        oid.len() == 40 && oid.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid Git commit"
    );
    let source = git(
        &root.join(GIT),
        &["cat-file", "blob", &format!("{oid}:app.airr")],
        &[],
    )?;
    ensure!(
        hash(&source) == digest,
        "source digest mismatch at revision {rev}"
    );
    Ok(source)
}

pub fn object(root: &Path, digest: &str) -> Result<Vec<u8>> {
    ensure!(
        digest.len() == 64 && digest.bytes().all(|b| b.is_ascii_hexdigit()),
        "invalid object name"
    );
    let data = fs::read(root.join("objects").join(digest))?;
    ensure!(hash(&data) == digest, "object digest mismatch");
    Ok(data)
}

pub fn put(root: &Path, data: &[u8]) -> Result<String> {
    let digest = hash(data);
    let path = root.join("objects").join(&digest);
    if !path.exists() {
        write(&path, data)?;
    } else {
        ensure!(fs::read(path)? == data, "corrupt object");
    }
    Ok(digest)
}

// Stream the executable through the platform utility, including in debug builds.
pub(super) fn compiler_digest() -> Result<String> {
    let out = Command::new("/usr/bin/sha256sum")
        .env_clear()
        .stdin(fs::File::open("/proc/self/exe")?)
        .output()?;
    ensure!(out.status.success(), "cannot identify compiler");
    Ok(String::from_utf8(out.stdout)?
        .split_whitespace()
        .next()
        .context("missing compiler digest")?
        .to_owned())
}

pub struct Archive {
    pub root: PathBuf,
    pub db: Connection,
    pub state: State,
    needs_repair: bool,
    _lock: fs::File,
}

impl Archive {
    pub fn open(root: &Path, init: Option<State>) -> Result<Self> {
        fs::create_dir_all(root)?;
        let root = root.canonicalize()?;
        let lock = fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(root.join("publisher.lock"))?;
        lock.try_lock().context("publisher already running")?;
        let fresh = !root.join(DATABASE).exists();
        ensure!(!fresh || init.is_some(), "new runs need --spec FILE");
        fs::create_dir_all(root.join("objects"))?;
        let db = Connection::open(root.join(DATABASE))?;
        db.execute_batch("PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL;")?;
        if fresh {
            if init.as_ref().unwrap().config["project_draft"] != true {
                init_git(&root.join(GIT))?;
            }
            db.execute_batch("BEGIN;
                PRAGMA user_version=1;
                CREATE TABLE experiment(id INTEGER PRIMARY KEY,state TEXT NOT NULL);
                CREATE TABLE events(seq INTEGER PRIMARY KEY,at TEXT,agent TEXT,session_id TEXT,request_id TEXT,method TEXT,status TEXT,revision INTEGER,detail TEXT);
                CREATE TABLE requests(request_id TEXT PRIMARY KEY,session_id TEXT,digest TEXT,status TEXT,result TEXT);
                CREATE TABLE revisions(revision INTEGER PRIMARY KEY,seq INTEGER,oid TEXT UNIQUE,digest TEXT,state TEXT);
                CREATE TABLE sessions(session_id TEXT PRIMARY KEY,agent TEXT,token_hash TEXT,active INTEGER);
                CREATE TABLE assignments(task_id TEXT PRIMARY KEY,item_id TEXT,worker TEXT,seq INTEGER);
                CREATE TABLE attempts(id TEXT PRIMARY KEY,role TEXT,model TEXT,budget TEXT,status TEXT,estimated_usd REAL,billed_usd REAL,usage TEXT);
                CREATE TABLE seals(seq INTEGER PRIMARY KEY,plan_sha256 TEXT,source_sha256 TEXT,result TEXT);")?;
            db.execute(
                "INSERT INTO experiment VALUES(1,?)",
                [serde_json::to_string(init.as_ref().unwrap())?],
            )?;
            db.execute(
                "INSERT INTO revisions VALUES(0,0,NULL,?,?)",
                params![hash(""), serde_json::to_string(init.as_ref().unwrap())?],
            )?;
            db.execute_batch("COMMIT")?;
        } else {
            ensure!(
                db.query_row("pragma user_version", [], |r| r.get::<_, i64>(0))? == 1,
                "unsupported archive"
            );
        }
        let state = state(&db)?;
        if let Some(init) = init {
            ensure!(
                init.spec_sha256 == state.spec_sha256 && init.budget_sha256 == state.budget_sha256,
                "changed run inputs"
            );
        }
        let a = Self {
            root,
            db,
            state,
            needs_repair: false,
            _lock: lock,
        };
        a.repair()?;
        let interrupted = a.db.execute(
            "UPDATE attempts SET status='incomplete' WHERE status IN ('starting','running')",
            [],
        )?;
        if interrupted > 0 {
            a.log("interrupted", &json!({"attempts":interrupted}))?;
        }
        if fresh {
            a.log("init",&json!({"format":1,"spec_sha256":a.state.spec_sha256,"budget_sha256":a.state.budget_sha256,
            "compiler_sha256":compiler_digest()?,"config":a.state.config}))?;
        }
        Ok(a)
    }

    pub fn log(&self, method: &str, data: &Json) -> Result<i64> {
        event(
            &self.db,
            "operator",
            None,
            method,
            "recorded",
            self.state.revision,
            data,
        )
    }

    pub fn repair(&self) -> Result<()> {
        if self.state.config["project_draft"] == true {
            return Ok(());
        }
        let rev = self.state.revision;
        let dir = self.root.join(GIT);
        let source = source(&self.root, &self.db, rev)?;
        if rev > 0 {
            let (oid, digest): (String, String) = self.db.query_row(
                "SELECT oid,digest FROM revisions WHERE revision=?",
                [i64::try_from(rev)?],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )?;
            ensure!(digest == self.state.source_sha256, "bad head digest");
            git(&dir, &["update-ref", BRANCH, &oid], &[])?;
        }
        git(&dir, &["update-ref", "-d", STAGING], &[])?;
        let shared = self.root.join("shared");
        fs::create_dir_all(&shared)?;
        let path = shared.join(rev.to_string());
        if !path.exists() {
            let tmp = tempfile::tempdir_in(&shared)?;
            if rev > 0 {
                for (file, bytes) in [
                    ("app.airr", source),
                    ("plan.json", serde_json::to_string_pretty(&self.state.plan)?),
                ] {
                    let p = tmp.path().join(file);
                    write(&p, bytes)?;
                    fs::set_permissions(p, fs::Permissions::from_mode(0o444))?;
                }
            }
            fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o555))?;
            fs::rename(tmp.path(), &path)?;
        } else if rev > 0 {
            ensure!(
                fs::read_to_string(path.join("app.airr"))? == source,
                "corrupt shared directory"
            );
        }
        link(&shared.join("latest"), Path::new(&rev.to_string()))?;
        Ok(())
    }

    fn stage(&self, source: &str, rev: u64) -> Result<String> {
        let dir = self.root.join(GIT);
        let blob = git(&dir, &["hash-object", "-w", "--stdin"], source.as_bytes())?;
        let tree = git(
            &dir,
            &["mktree"],
            format!("100644 blob {}\tapp.airr\n", blob.trim()).as_bytes(),
        )?;
        let mut args = vec!["commit-tree", tree.trim()];
        let parent: String;
        if rev > 1 {
            parent = self.db.query_row(
                "SELECT oid FROM revisions WHERE revision=?",
                [i64::try_from(rev - 1)?],
                |r| r.get(0),
            )?;
            args.extend(["-p", &parent]);
        }
        let oid = git(&dir, &args, format!("Revision {rev}\n").as_bytes())?
            .trim()
            .to_owned();
        git(&dir, &["update-ref", STAGING, &oid], &[])?;
        Ok(oid)
    }

    pub fn register(&mut self, agent: &str, r: &Request) -> Result<Option<Json>> {
        if self.needs_repair {
            self.repair()?;
            self.needs_repair = false;
        }
        let digest = put(&self.root, &serde_json::to_vec(r)?)?;
        let prior = self
            .db
            .query_row(
                "SELECT session_id,digest,result FROM requests WHERE request_id=?",
                [&r.request_id],
                |row| {
                    Ok((
                        row.get::<_, String>(0)?,
                        row.get::<_, String>(1)?,
                        row.get::<_, Option<String>>(2)?,
                    ))
                },
            )
            .optional()?;
        if let Some((id, d, result)) = prior {
            ensure!(
                id == r.session_id && d == digest,
                "request ID reused with different content or session"
            );
            if let Some(result) = result {
                return Ok(Some(serde_json::from_str(&result)?));
            }
            // A restart can leave an interrupted validation with no publication.
            return Ok(None);
        }
        let tx = self.db.transaction()?;
        tx.execute(
            "INSERT INTO requests VALUES(?,?,?,'submitted',NULL)",
            params![r.request_id, r.session_id, digest],
        )?;
        event(
            &tx,
            agent,
            Some(r),
            &r.method,
            "submitted",
            self.state.revision,
            &json!({"object":digest}),
        )?;
        tx.commit()?;
        Ok(None)
    }

    pub fn finish(
        &mut self,
        agent: &str,
        r: &Request,
        mut next: State,
        mut out: Json,
        publish: bool,
    ) -> Result<Json> {
        let oid = if publish {
            next.revision += 1;
            let source = next.source()?;
            next.source_sha256 = hash(&source);
            Some(self.stage(&source, next.revision)?)
        } else {
            None
        };
        out["version"] = json!(1);
        out["request_id"] = json!(r.request_id);
        out["run_id"] = json!(next.run_id);
        out["revision"] = json!(next.revision);
        out["plan_version"] = json!(next.plan_version);
        if agent == "architect" && matches!(r.method.as_str(), "propose" | "finish" | "status") {
            out["plan_sha256"] = json!(next.plan_sha256);
        }
        let status = field(&out, "status")?.to_owned();
        let tx = self.db.transaction()?;
        let seq = event(&tx, agent, Some(r), &r.method, &status, next.revision, &out)?;
        if status == "published" && r.method == "dispatch" {
            for t in &next.tasks {
                tx.execute(
                    "INSERT INTO assignments VALUES(?,?,?,?)",
                    params![t.task_id, t.item_id, t.worker, seq],
                )?;
            }
        }
        if ((publish && matches!(r.method.as_str(), "submit" | "repair" | "finish"))
            || (status == "published" && r.method == "dispatch"))
            && next.tasks.iter().all(|t| t.report.is_some())
        {
            let seal = event(
                &tx,
                "operator",
                None,
                "seal",
                "sealed",
                next.revision,
                &json!({"source_sha256":next.source_sha256,"plan_sha256":next.plan_sha256}),
            )?;
            next.phase = "sealed".into();
            next.seal_seq = Some(seal);
            out["seal_seq"] = json!(seal);
            out["source_sha256"] = json!(next.source_sha256);
            tx.execute(
                "INSERT INTO seals VALUES(?,?,?,NULL)",
                params![seal, next.plan_sha256, next.source_sha256],
            )?;
        }
        let raw = serde_json::to_string(&next)?;
        if let Some(oid) = oid {
            tx.execute(
                "INSERT INTO revisions VALUES(?,?,?,?,?)",
                params![
                    i64::try_from(next.revision)?,
                    seq,
                    oid,
                    next.source_sha256,
                    raw
                ],
            )?;
        }
        tx.execute("UPDATE experiment SET state=? WHERE id=1", [raw])?;
        tx.execute(
            "UPDATE requests SET status=?,result=? WHERE request_id=?",
            params![status, out.to_string(), r.request_id],
        )?;
        tx.commit()?;
        self.state = next;
        if publish {
            self.needs_repair = true;
            self.repair()?;
            self.needs_repair = false;
        }
        Ok(out)
    }
}

pub fn event(
    db: &Connection,
    agent: &str,
    req: Option<&Request>,
    method: &str,
    status: &str,
    rev: u64,
    data: &Json,
) -> Result<i64> {
    db.execute("INSERT INTO events(at,agent,session_id,request_id,method,status,revision,detail) VALUES(?,?,?,?,?,?,?,?)",
        params![now(),agent,req.map(|r|&r.session_id),req.map(|r|&r.request_id),method,status,i64::try_from(rev)?,data.to_string()])?;
    Ok(db.last_insert_rowid())
}

pub fn backup(root: &Path, dest: &Path) -> Result<()> {
    ensure!(!dest.exists(), "backup destination already exists");
    let tmp = tempfile::tempdir_in(
        dest.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new(".")),
    )?;
    let out = tmp.path();
    database(root)?.backup(rusqlite::MAIN_DB, out.join(DATABASE), None)?;
    let snapshot = database(out)?;
    let s = state(&snapshot)?;
    // The operator's recovery bundle is separate from the published run
    // ref. The verifier and the public history reader only open GIT.
    let drafts = root.join("drafts.git");
    if drafts.is_dir()
        && !drafts.is_symlink()
        && !git(&drafts, &["for-each-ref", "--count=1", "refs/heads/"], &[])?.is_empty()
    {
        let bundle = out.canonicalize()?.join("drafts.bundle");
        git(
            &drafts,
            &[
                "bundle",
                "create",
                bundle.to_str().context("invalid backup path")?,
                "--branches",
            ],
            &[],
        )?;
    }
    let dir = out.join(GIT);
    if s.config["project_draft"] != true {
        init_git(&dir)?;
    }
    if s.revision > 0 {
        let oid: String = snapshot.query_row(
            "SELECT oid FROM revisions WHERE revision=?",
            [i64::try_from(s.revision)?],
            |r| r.get(0),
        )?;
        let repo = root.join(GIT).canonicalize()?;
        git(
            &dir,
            &[
                "fetch",
                "--no-tags",
                "--no-write-fetch-head",
                repo.to_str().context("invalid path")?,
                &format!("{oid}:{BRANCH}"),
            ],
            &[],
        )?;
        for rev in 1..=s.revision {
            source(out, &snapshot, rev)?;
        }
    }
    fs::create_dir(out.join("objects"))?;
    let mut stmt = snapshot.prepare("SELECT DISTINCT digest FROM requests")?;
    for digest in stmt.query_map([], |r| r.get::<_, String>(0))? {
        let key = digest?;
        write(out.join("objects").join(&key), object(root, &key)?)?;
    }
    if harness::managed(&snapshot) {
        harness::backup(root, out, &snapshot)?;
    }
    if root.join("agents").exists() {
        for seat in fs::read_dir(root.join("agents"))? {
            let seat = seat?;
            if !seat.file_type()?.is_dir() {
                continue;
            }
            for attempt in fs::read_dir(seat.path())? {
                let attempt = attempt?;
                let db = attempt.path().join("opencode.db");
                if !attempt.file_type()?.is_dir() || !db.is_file() || db.is_symlink() {
                    continue;
                }
                let path = out
                    .join("agents")
                    .join(seat.file_name())
                    .join(attempt.file_name());
                fs::create_dir_all(&path)?;
                Connection::open_with_flags(db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY)?
                    .backup(rusqlite::MAIN_DB, path.join("opencode.db"), None)?;
            }
        }
    }
    let seq: i64 = snapshot.query_row("SELECT max(seq) FROM events", [], |r| r.get(0))?;
    write(
        out.join("snapshot.json"),
        json!({"seq":seq,"revision":s.revision,"source_sha256":s.source_sha256}).to_string(),
    )?;
    fs::rename(out, dest)?;
    Ok(())
}
