//! Private per-task Git history. Only the publisher can update an owner's
//! source. A helper ref starts at the precise commit it inherited.
use super::*;
use archive::git;

#[derive(Serialize, Deserialize)]
pub struct Version {
    pub version: i64,
    pub oid: String,
    pub session: Option<String>,
    pub message: Option<String>,
    pub base_revision: u64,
    pub body_version: u64,
}

pub fn init(a: &Archive) -> Result<()> {
    let repo = a.root.join("drafts.git");
    if !repo.exists() {
        archive::init_git(&repo)?;
        let bundle = a.root.join("drafts.bundle");
        if bundle.is_file() {
            git(
                &repo,
                &[
                    "fetch",
                    "--no-tags",
                    bundle.to_str().context("backup path")?,
                    "refs/heads/*:refs/heads/*",
                ],
                &[],
            )?;
        }
    }
    let mut q = a.db.prepare(
        "SELECT branch,task,oid FROM worker_drafts WHERE id IN
        (SELECT max(id) FROM worker_drafts GROUP BY branch,task)",
    )?;
    let mut rows = q.query([])?;
    while let Some(r) = rows.next()? {
        let (branch, task, oid): (String, String, String) = (r.get(0)?, r.get(1)?, r.get(2)?);
        set_head(&repo, &branch, &task, &oid)?;
    }
    Ok(())
}

fn set_head(repo: &Path, agent: &str, task: &str, oid: &str) -> Result<()> {
    git(
        repo,
        &["update-ref", &format!("refs/heads/{agent}/{task}"), oid],
        &[],
    )?;
    Ok(())
}

pub fn version(db: &Connection, agent: &str, task: &str, key: &str) -> Result<Version> {
    db.query_row("SELECT id,oid,session,message,base_revision,body_version FROM worker_drafts
        WHERE branch=? AND task=? AND (?3='latest' OR CAST(id AS TEXT)=?3 OR oid=?3) ORDER BY id DESC LIMIT 1",
        params![agent,task,key],|r|Ok(Version{version:r.get(0)?,oid:r.get(1)?,session:r.get(2)?,message:r.get(3)?,base_revision:r.get::<_,i64>(4)? as u64,body_version:r.get::<_,i64>(5)? as u64}))
        .context("unknown draft version on this branch")
}

pub fn content(root: &Path, task: &str, oid: &str) -> Result<String> {
    git(
        &root.join("drafts.git"),
        &["show", &format!("{oid}:{task}.airr")],
        &[],
    )
}

pub fn path(root: &Path, agent: &str, id: &str) -> Result<PathBuf> {
    tree::path(
        &client::workspace(root, agent, 1),
        &format!("drafts/{id}.airr"),
    )
}

// Each observation has its own version and completed OpenCode boundary.
// Unchanged observations reuse the existing Git commit.
pub fn save(
    a: &Archive,
    agent: &str,
    id: &str,
    action: &str,
    target: Option<&Target>,
    request: Option<&str>,
    parent: Option<&str>,
) -> Result<Version> {
    record(
        (&a.root, &a.db, &a.state),
        agent,
        id,
        action,
        target,
        request,
        parent,
    )
}

pub fn record(
    (root, db, state): (&Path, &Connection, &State),
    agent: &str,
    id: &str,
    action: &str,
    target: Option<&Target>,
    request: Option<&str>,
    parent: Option<&str>,
) -> Result<Version> {
    let task = state.task(id)?;
    if let Some(request) = request
        && let Some(n) = db
            .query_row(
                "SELECT id FROM worker_drafts WHERE branch=? AND task=? AND request_id=?",
                params![agent, id, request],
                |r| r.get::<_, i64>(0),
            )
            .optional()?
    {
        return version(db, agent, id, &n.to_string());
    }
    let file = path(root, agent, id)?;
    let pin: Json = read(file.with_extension("json"))?;
    let data = if let Some(t) = target {
        t.draft.clone()
    } else {
        fs::read_to_string(&file)?
    };
    let digest = hash(data.as_bytes());
    let repo = root.join("drafts.git");
    let prev:Option<(String,String)>=db.query_row("SELECT oid,sha256 FROM worker_drafts WHERE branch=? AND task=? ORDER BY id DESC LIMIT 1",
        params![agent,id],|r|Ok((r.get(0)?,r.get(1)?))).optional()?;
    let oid = if let Some(p) = parent {
        p.to_string()
    } else if let Some((oid, old)) = &prev
        && old == &digest
    {
        oid.clone()
    } else {
        let blob = git(&repo, &["hash-object", "-w", "--stdin"], data.as_bytes())?;
        let tree = git(
            &repo,
            &["mktree"],
            format!("100644 blob {}\t{id}.airr\n", blob.trim()).as_bytes(),
        )?;
        let mut args = vec!["commit-tree", tree.trim()];
        if let Some((previous, _)) = &prev {
            args.extend(["-p", previous]);
        }
        git(&repo, &args, action.as_bytes())?.trim().to_owned()
    };
    let (session, message) = if matches!(action, "dispatch" | "fork_base") {
        (None, None)
    } else {
        opencode::boundary(&client::workspace(root, agent, 1))?.unzip()
    };
    let base = target
        .map(|t| t.base_revision)
        .or(pin["base_revision"].as_u64())
        .context("base revision")?;
    let body = target
        .map(|t| t.body_version)
        .or(pin["body_version"].as_u64())
        .context("body version")?;
    let attempt: Option<String> = db
        .query_row(
            "SELECT id FROM jobs WHERE agent=? ORDER BY rowid DESC LIMIT 1",
            [agent],
            |r| r.get(0),
        )
        .optional()?;
    db.execute("INSERT INTO worker_drafts(branch,task,attempt,session,message,base_revision,body_version,oid,sha256,action,request_id)
        VALUES(?,?,?,?,?,?,?,?,?,?,?)",params![agent,id,attempt,session,message,base as i64,body as i64,oid,digest,action,request])?;
    let version = db.last_insert_rowid();
    if prev.as_ref().is_none_or(|p| p.0 != oid) {
        set_head(&repo, agent, id, &oid)?;
        // Project a changed version into the same bounded, content-addressed
        // history that the private viewer already reads from a live mirror.
        let key = archive::put(root, data.as_bytes())?;
        let files = json!({format!("drafts/{id}.airr"):key}).to_string();
        let tx = db.unchecked_transaction()?;
        let seq = archive::event(
            &tx,
            agent,
            None,
            "draft",
            action,
            state.revision,
            &json!({"version":version,"task_id":id,"oid":oid,"sha256":hash(&files)}),
        )?;
        tx.execute(
            "INSERT INTO drafts VALUES(?,?,?,?)",
            params![seq, agent, hash(&files), files],
        )?;
        tx.commit()?;
        if task.worker == agent {
            let dir = root.join("shared/drafts");
            fs::create_dir_all(&dir)?;
            let file = dir.join(format!("{id}.unverified.airr"));
            write(&file, data)?;
            fs::set_permissions(file, fs::Permissions::from_mode(0o444))?;
        }
    }
    Ok(Version {
        version,
        oid,
        session,
        message,
        base_revision: base,
        body_version: body,
    })
}

pub fn dispatch(a: &Archive) -> Result<()> {
    for t in a.state.tasks.iter().filter(|t| t.worker != "architect") {
        if !a.db.query_row(
            "SELECT EXISTS(SELECT 1 FROM worker_drafts WHERE branch=? AND task=?)",
            params![t.worker, t.task_id],
            |r| r.get::<_, bool>(0),
        )? {
            save(a, &t.worker, &t.task_id, "dispatch", None, None, None)?;
        }
    }
    Ok(())
}

pub fn replace(
    a: &Archive,
    agent: &str,
    id: &str,
    before: &str,
    after: &str,
    action: &str,
) -> Result<Json> {
    let file = path(&a.root, agent, id)?;
    let backup = save(a, agent, id, "backup", None, None, None)?;
    ensure!(
        fs::read_to_string(&file)? == before,
        "draft changed during {action}"
    );
    write(file, after)?;
    let saved = save(a, agent, id, action, None, None, None)?;
    Ok(json!({"status":"ok","backup":backup.version,"version":saved.version}))
}

pub fn command(a: &Archive, agent: &str, method: &str, args: &[String]) -> Result<Json> {
    let id = args.first().context("expected a task ID")?;
    let task = a.state.task(id)?;
    if method == "draft" && args.len() == 1 {
        let v = version(&a.db, &task.worker, id, "latest")?;
        return Ok(
            json!({"status":"ok","task_id":id,"worker":task.worker,"verification":"unverified",
            "version":v.version,"source":content(&a.root,id,&v.oid)?}),
        );
    }
    ensure!(
        task.worker == agent || branches::owns(&a.db, agent, id)?,
        "not assigned"
    );
    let lookup = |key: &str| version(&a.db, agent, id, key);
    match (method, args) {
        ("history", [_]) => {
            let mut q=a.db.prepare("SELECT d.id,d.oid,d.action,d.base_revision,d.request_id,r.status
                FROM worker_drafts d LEFT JOIN requests r ON r.request_id=d.request_id WHERE branch=? AND task=? ORDER BY d.id DESC")?;
            let list=q.query_map(params![agent,id],|r| Ok(json!({"version":r.get::<_,i64>(0)?,"commit":r.get::<_,String>(1)?,
                "action":r.get::<_,String>(2)?,"base":r.get::<_,i64>(3)?,"request_id":r.get::<_,Option<String>>(4)?,"status":r.get::<_,Option<String>>(5)?})))?.collect::<rusqlite::Result<Vec<_>>>()?;
            Ok(json!({"status":"ok","history":list}))
        }
        ("diff", [_, left, right]) => {
            let diff = git(
                &a.root.join("drafts.git"),
                &[
                    "diff",
                    "--no-ext-diff",
                    &lookup(left)?.oid,
                    &lookup(right)?.oid,
                    "--",
                    &format!("{id}.airr"),
                ],
                &[],
            )?;
            Ok(json!({"status":"ok","diff":diff}))
        }
        ("restore", [_, key]) => {
            ensure!(task.report.is_none(), "task already published");
            let v = lookup(key)?;
            let before = fs::read_to_string(path(&a.root, agent, id)?)?;
            let mut out = replace(
                a,
                agent,
                id,
                &before,
                &content(&a.root, id, &v.oid)?,
                "restore",
            )?;
            out["restored"] = json!(v.version);
            Ok(out)
        }
        _ => bail!("expected history TASK, draft TASK, diff TASK A B or restore TASK VERSION"),
    }
}
