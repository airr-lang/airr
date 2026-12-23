//! A helper is an ordinary scheduled OpenCode turn, with one private task.
//! Only its parent can adopt a candidate. Only the owner can publish.
use super::*;
use model::field;
use scheduler::Job;

const MAX_DEPTH: u64 = 10;

pub fn init(db: &Connection) -> Result<()> {
    db.execute_batch("CREATE TABLE branches(agent TEXT PRIMARY KEY,parent TEXT,task TEXT,status TEXT,info TEXT,candidate INTEGER,queued_at INTEGER,offered_at INTEGER,result TEXT,joined INTEGER DEFAULT 0);
        CREATE TABLE guidance(agent TEXT PRIMARY KEY,message TEXT);
        CREATE TABLE recovery(task TEXT PRIMARY KEY,blocked INTEGER,evidence TEXT,error TEXT);
        CREATE TABLE waiting(agent TEXT PRIMARY KEY,child TEXT);
        CREATE TABLE worker_drafts(id INTEGER PRIMARY KEY,branch TEXT,task TEXT,attempt TEXT,session TEXT,message TEXT,
          base_revision INTEGER,body_version INTEGER,oid TEXT,sha256 TEXT,action TEXT,request_id TEXT,
          UNIQUE(branch,task,request_id));
        CREATE INDEX draft_history ON worker_drafts(branch,task,id);")?;
    Ok(())
}

pub fn owns(db: &Connection, agent: &str, id: &str) -> Result<bool> {
    Ok(db.query_row(
        "SELECT EXISTS(SELECT 1 FROM branches WHERE agent=? AND task=? AND status='running')",
        params![agent, id],
        |r| r.get(0),
    )?)
}

pub fn children(db: &Connection, agent: &str) -> Result<Vec<Json>> {
    let mut q = db.prepare(
        "SELECT agent,task,status,info,candidate,result,180-(unixepoch()-offered_at) FROM branches WHERE parent=? ORDER BY rowid",
    )?;
    let mut rows = q.query([agent])?;
    let mut out = vec![];
    while let Some(row) = rows.next()? {
        let name: String = row.get(0)?;
        let info: Json = serde_json::from_str(row.get_ref(3)?.as_str()?)?;
        let mut r = json!({"branch":name,"task_id":row.get::<_,String>(1)?,"status":row.get::<_,String>(2)?,
            "prefix":info["prefix"],"goal":info["goal"]});
        if let Some(v) = row.get::<_, Option<i64>>(4)? {
            r["version"] = json!(v);
            r["candidate"] = json!(format!("checkouts/{name}.airr"));
        }
        if let Some(s) = row.get::<_, Option<String>>(5)? {
            let report: Json = serde_json::from_str(&s)?;
            for key in ["summary", "changed", "check", "base"] {
                r[key] = report[key].clone();
            }
        }
        if r["status"] == "confirming" {
            r["expires_in_s"] = json!(row.get::<_, i64>(6)?.max(0));
        }
        out.push(r);
    }
    Ok(out)
}

fn info(db: &Connection, agent: &str) -> Result<Option<Json>> {
    let row: Option<String> = db
        .query_row("SELECT info FROM branches WHERE agent=?", [agent], |r| {
            r.get(0)
        })
        .optional()?;
    Ok(row.map(|s| serde_json::from_str(&s)).transpose()?)
}

fn event(db: &Connection, agent: &str, status: &str, detail: &Json) -> Result<()> {
    let rev: i64 = db.query_row("SELECT max(revision) FROM revisions", [], |r| r.get(0))?;
    archive::event(db, agent, None, "branch", status, rev as u64, detail)?;
    Ok(())
}

fn identity(db: &Connection, agent: &str) -> Result<(u64, String)> {
    if let Some(i) = info(db, agent)? {
        Ok((
            i["depth"].as_u64().context("depth")?,
            field(&i, "prefix")?.into(),
        ))
    } else {
        Ok((0, format!("w{}_", &agent[7..])))
    }
}

pub fn resources(a: &Archive, agent: &str) -> Result<Json> {
    let (depth, prefix) = identity(&a.db, agent)?;
    let run = load(&a.db)?;
    let busy:i64=a.db.query_row("SELECT count(*) FROM attempts WHERE status IN ('starting','running') AND role LIKE 'worker-%'",[],|r|r.get(0))?;
    let reserved: i64 = a.db.query_row(
        "SELECT count(*) FROM branches WHERE status IN ('queued','confirming')",
        [],
        |r| r.get(0),
    )?;
    let usage = meter::summary(&a.db, &run.config)?;
    let mut r = json!({"idle":run.config.workers.saturating_sub((busy+reserved) as usize),"depth":depth,"prefix":prefix,
        "max_fork_depth":MAX_DEPTH,"remaining_seconds":run.config.budget.run_seconds.saturating_sub(run.elapsed_ms/1000),
        "remaining_usd":usage["remaining_usd"],"remaining_tokens":usage["remaining_tokens"]});
    if let Some(msg) = guidance(&a.db, agent)? {
        r["architect_instructions"] = json!(msg);
    }
    let mut offers = vec![];
    let mut q=a.db.prepare("SELECT agent,json_extract(info,'$.goal'),max(0,180-(unixepoch()-offered_at)) FROM branches WHERE parent=? AND status='confirming'")?;
    let mut rows = q.query([agent])?;
    while let Some(r) = rows.next()? {
        let name: String = r.get(0)?;
        offers.push(json!({"branch":name,"goal":r.get::<_,String>(1)?,"expires_in_s":r.get::<_,i64>(2)?,"confirm":["confirm",name],"cancel":["cancel",name]}));
    }
    if !offers.is_empty() {
        r["confirm_forks"] = json!(offers);
    }
    Ok(r)
}

fn fork(
    a: &Archive,
    agent: &str,
    id: &str,
    goal: &str,
    key: &str,
    confirm: Option<&str>,
) -> Result<Json> {
    let db = &a.db;
    let t = a.state.task(id)?;
    ensure!(
        t.report.is_none() && (t.worker == agent || owns(db, agent, id)?),
        "expected an open assigned task"
    );
    ensure!(
        !goal.trim().is_empty() && goal.chars().count() <= 2048,
        "give one short independent goal"
    );
    let (depth, prefix) = identity(db, agent)?;
    ensure!(depth < MAX_DEPTH, "fork depth limit");
    let v = if key == "latest" {
        drafts::save(a, agent, id, "fork", None, None, None)?
    } else {
        drafts::version(db, agent, id, key)?
    };
    ensure!(
        v.session.is_some() && v.message.is_some(),
        "need a completed message"
    );
    let original = archive::revision(db, v.base_revision)?;
    let before = original.task(id)?;
    ensure!(
        original.plan_sha256 == a.state.plan_sha256
            && before.worker == t.worker
            && before.body == t.body
            && before.private_decls == t.private_decls
            && before.body_version == v.body_version,
        "assignment changed"
    );
    // The first Worker can call a tool while the scheduler is still starting
    // other seats. Bind the completed native boundary to this live attempt
    // before stdout catches up. Never overwrite a different session.
    db.execute(
        "UPDATE jobs SET session=? WHERE agent=? AND session IS NULL AND id=(
           SELECT d.attempt FROM worker_drafts d JOIN attempts a ON d.attempt=a.id
           WHERE d.id=? AND d.branch=?2 AND d.session=?1 AND d.message IS NOT NULL
             AND a.role=?2 AND a.status='running')",
        params![v.session, agent, v.version],
    )?;
    ensure!(
        db.query_row(
            "SELECT EXISTS(SELECT 1 FROM jobs j JOIN worker_drafts d ON j.id=d.attempt
            WHERE d.id=? AND j.agent=? AND j.session=d.session AND d.message IS NOT NULL)",
            params![v.version, agent],
            |r| r.get::<_, bool>(0)
        )?,
        "draft has no recorded Worker session"
    );
    if confirm.is_none()
        && let Some(same) = children(db, agent)?.into_iter().find(|c| {
            c["task_id"] == id
                && c["goal"] == goal
                && matches!(
                    c["status"].as_str(),
                    Some("queued" | "running" | "confirming")
                )
        })
    {
        return Ok(json!({"status":"ok","branch":same["branch"],"prefix":same["prefix"]}));
    }
    let name = if let Some(child) = confirm {
        child.to_string()
    } else {
        let n: i64 = db.query_row("SELECT 1001+count(*) FROM branches", [], |r| r.get(0))?;
        format!("worker-{n}")
    };
    let prefix = format!("{prefix}{}_", &name[7..]);
    let seat = client::workspace(&a.root, &name, 1);
    let data = json!({"parent":agent,"owner":t.worker,"task":id,"tasks":[id],"goal":goal,"depth":depth+1,"prefix":prefix,
        "session":v.session,"message":v.message,"base":v.oid,"version":v.version,"body_version":t.body_version,
        "plan_sha256":a.state.plan_sha256});
    client::install(&a.root, db, &a.state, &name, 1)?;
    let file = drafts::path(&a.root, &name, id)?;
    let draft = drafts::content(&a.root, id, &v.oid)?;
    write(&file, &draft)?;
    write(file.with_extension("json"),json!({"base_revision":v.base_revision,"body_version":v.body_version,"sha256":hash(&draft)}).to_string())?;
    link(
        &seat.join("base"),
        &a.root.join("shared").join(v.base_revision.to_string()),
    )?;
    drafts::save(a, &name, id, "fork_base", None, None, Some(&v.oid))?;
    let tx = db.unchecked_transaction()?;
    if confirm.is_some() {
        ensure!(tx.execute("UPDATE branches SET status='queued',info=?,queued_at=NULL,offered_at=NULL WHERE agent=? AND parent=? AND status='confirming'",params![data.to_string(),name,agent])?==1,"offer expired");
    } else {
        tx.execute("INSERT INTO branches(agent,parent,task,status,info,queued_at) VALUES(?,?,?,'queued',?,unixepoch())",
            params![name,agent,id,data.to_string()])?;
    }
    event(
        &tx,
        &name,
        if confirm.is_some() {
            "confirmed"
        } else {
            "queued"
        },
        &data,
    )?;
    tx.commit()?;
    Ok(json!({"status":"ok","branch":name,"prefix":prefix,"version":v.version}))
}

fn cancel(root: &Path, db: &Connection, agent: &str) -> Result<()> {
    for c in children(db, agent)? {
        cancel(root, db, field(&c, "branch")?)?;
    }
    let changed = db.execute(
        "UPDATE branches SET status='cancelled' WHERE agent=? AND status IN ('queued','running','confirming')",[agent])?;
    if changed > 0 {
        db.execute("DELETE FROM waiting WHERE agent=?", [agent])?;
        let id: Option<String> = db
            .query_row(
                "SELECT id FROM attempts WHERE role=? AND status='running'",
                [agent],
                |r| r.get(0),
            )
            .optional()?;
        if let Some(id) = id {
            write(root.join("bin").join(format!("{id}.dispatch")), "cancel")?;
        }
        event(db, agent, "cancelled", &json!({}))?;
    }
    Ok(())
}

pub fn close_task(a: &Archive, id: &str) -> Result<()> {
    if a.state.config["dynamic"] != true {
        return Ok(());
    }
    for c in children(&a.db, &a.state.task(id)?.worker)? {
        if c["task_id"] == id {
            cancel(&a.root, &a.db, field(&c, "branch")?)?;
        }
    }
    Ok(())
}

pub struct Adoption {
    id: String,
    child: String,
    base: String,
    candidate: String,
    current: String,
    prefix: String,
    version: u64,
    names: Vec<String>,
}

impl Adoption {
    pub fn prepare(a: &Archive, agent: &str, args: &[String]) -> Result<Self> {
        let child = args.first().context("expected a child")?;
        let (id,raw,v):(String,String,i64)=a.db.query_row("SELECT task,info,candidate FROM branches WHERE parent=? AND agent=? AND status IN ('candidate','adopted')",
            params![agent,child],|r|Ok((r.get(0)?,r.get(1)?,r.get(2)?))).context("expected your finished child")?;
        let data: Json = serde_json::from_str(&raw)?;
        let t = a.state.task(&id)?;
        ensure!(
            t.report.is_none()
                && data["owner"] == t.worker
                && data["plan_sha256"] == a.state.plan_sha256,
            "assignment changed"
        );
        let v = drafts::version(&a.db, child, &id, &v.to_string())?;
        let base = drafts::content(&a.root, &id, field(&data, "base")?)?;
        let candidate = drafts::content(&a.root, &id, &v.oid)?;
        let current = fs::read_to_string(drafts::path(&a.root, agent, &id)?)?;
        Ok(Self {
            id,
            child: child.clone(),
            base,
            candidate,
            current,
            prefix: field(&data, "prefix")?.into(),
            version: t.body_version,
            names: args[1..].to_vec(),
        })
    }

    pub fn check(&self, s: &State, r: &Request) -> Result<String> {
        let task = s.task(&self.id)?;
        let scope = s.draft_scope()?;
        let branch = task.split(&self.candidate, &scope)?;
        if self.names.is_empty() {
            ensure!(
                self.base == self.current,
                "your draft changed. Select private declarations or merge by hand"
            );
            branch.check_prefix(&task.split(&self.base, &scope)?, &self.prefix)?;
            let reports = model::inspect(
                s,
                std::iter::once((self.id.as_str(), self.candidate.as_str())),
                false,
            )?;
            ensure!(
                reports[0]["status"] == "locally_checked",
                "candidate check failed: {}",
                reports[0]["error"]
            );
            return Ok(self.candidate.clone());
        }
        let (merged, selected) = task.merge_private(
            &scope,
            &self.base,
            &self.candidate,
            &self.current,
            &self.names,
            &self.prefix,
        )?;
        let mut query = r.clone();
        query.targets = vec![Target {
            task_id: self.id.clone(),
            draft: merged.clone(),
            base_revision: s.revision,
            body_version: task.body_version,
            task_version: 1,
            assignment_version: 1,
        }];
        for (name, kind) in selected {
            query.data = json!({"query":kind,"line":1,"column":1,"steps":[name]});
            let report = model::proof_query(s, &query)?;
            ensure!(
                report["status"] == "locally_checked",
                "cannot adopt {name}: {}",
                report["error"]
            );
        }
        Ok(merged)
    }

    pub fn apply(self, a: &Archive, agent: &str, merged: &str) -> Result<Json> {
        let task = a.state.task(&self.id)?;
        ensure!(
            task.report.is_none() && task.body_version == self.version,
            "assignment changed"
        );
        let mut out = drafts::replace(a, agent, &self.id, &self.current, merged, "adopt")?;
        a.db.execute(
            "UPDATE branches SET status='adopted',joined=1 WHERE agent=?",
            [&self.child],
        )?;
        out["checked"] = json!(self.names);
        event(&a.db, &self.child, "adopted", &out)?;
        Ok(out)
    }
}

pub fn control(a: &Archive, agent: &str, method: &str, args: &[String]) -> Result<Json> {
    ensure!(
        a.state.config["dynamic"] == true
            && agent.starts_with("worker-")
            && a.state.phase == "dispatched",
        "expected a forked Worker"
    );
    let db = &a.db;
    match (method, args) {
        ("resources", []) => Ok(json!({"status":"ok"})),
        ("fork", [id, goal]) => fork(a, agent, id, goal, "latest", None),
        ("fork", [id, goal, key]) => fork(a, agent, id, goal, key, None),
        ("children", []) | ("join", []) | ("join", [_]) | ("cancel", [_]) | ("confirm", [_]) => {
            let mut list = children(db, agent)?;
            if let Some(name) = args.first() {
                list.retain(|c| c["branch"] == *name);
                let c = list.first().context("expected your own child ID")?;
                if method == "cancel" {
                    cancel(&a.root, db, name)?;
                    return Ok(json!({"status":"ok","cancelled":name}));
                }
                if method == "confirm" {
                    ensure!(
                        c["status"] == "confirming"
                            && c["expires_in_s"].as_i64().is_some_and(|s| s > 0),
                        "expected a pending offer"
                    );
                    return fork(
                        a,
                        agent,
                        field(c, "task_id")?,
                        field(c, "goal")?,
                        "latest",
                        Some(name),
                    );
                }
            }
            if method == "join" {
                db.execute("UPDATE branches SET joined=1 WHERE parent=? AND (?2 IS NULL OR agent=?2) AND status IN ('candidate','failed')",params![agent,args.first()])?;
            }
            let mut result = json!({"status":"ok","children":list});
            if method == "join"
                && !list.iter().any(|c| c["status"] == "confirming")
                && list
                    .iter()
                    .any(|c| matches!(c["status"].as_str(), Some("queued" | "running")))
            {
                db.execute(
                    "INSERT OR REPLACE INTO waiting VALUES(?,?)",
                    params![agent, args.first()],
                )?;
                result["wait"] = json!(true);
            }
            Ok(result)
        }
        _ => drafts::command(a, agent, method, args),
    }
}

pub fn guidance(db: &Connection, agent: &str) -> Result<Option<String>> {
    Ok(db
        .query_row("SELECT message FROM guidance WHERE agent=?", [agent], |r| {
            r.get(0)
        })
        .optional()?)
}
pub fn waiting(db: &Connection, agent: &str) -> Result<bool> {
    Ok(db.query_row(
        "SELECT EXISTS(SELECT 1 FROM waiting WHERE agent=?)",
        [agent],
        |r| r.get(0),
    )?)
}

pub fn recover(a: &Archive) -> Result<()> {
    drafts::init(a)?;
    a.db.execute(
        "UPDATE branches SET status='queued',queued_at=unixepoch()
        WHERE status IN ('running','confirming') AND agent NOT IN (SELECT agent FROM waiting)",
        [],
    )?;
    let mut stmt =
        a.db.prepare("SELECT agent,task FROM branches WHERE status IN ('queued','running')")?;
    let mut rows = stmt.query([])?;
    while let Some(row) = rows.next()? {
        let agent: String = row.get(0)?;
        let id: String = row.get(1)?;
        client::install(&a.root, &a.db, &a.state, &agent, 1)?;
        let path = drafts::path(&a.root, &agent, &id)?;
        let v = drafts::version(&a.db, &agent, &id, "latest")?;
        if !path.is_file() {
            write(&path, drafts::content(&a.root, &id, &v.oid)?)?;
        }
        if !path.with_extension("json").is_file() {
            write(path.with_extension("json"),json!({"base_revision":v.base_revision,"body_version":v.body_version,"sha256":hash(fs::read(&path)?)}).to_string())?;
        }
    }
    Ok(())
}

// A waiting parent may briefly borrow the offered seat. It remains in
// waiting while confirming so its normal continuation cannot race the child.
pub(super) fn expire(h: &Harness) -> Result<()> {
    let db = &h.db;
    let mut q=db.prepare("SELECT agent,parent FROM branches WHERE status='confirming' AND unixepoch()-offered_at>=180")?;
    let expired = q
        .query_map([], |r| Ok((r.get::<_, String>(0)?, r.get::<_, String>(1)?)))?
        .collect::<rusqlite::Result<Vec<_>>>()?;
    for (child, parent) in expired {
        cancel(&h.root, db, &child)?;
        if waiting(db, &parent)? {
            let active: Option<String> = db
                .query_row(
                    "SELECT id FROM attempts WHERE role=? AND status='running'",
                    [parent],
                    |r| r.get(0),
                )
                .optional()?;
            if let Some(id) = active {
                write(
                    h.root.join("bin").join(format!("{id}.dispatch")),
                    "offer expired",
                )?;
            }
        }
    }
    Ok(())
}

fn choose(db: &Connection, free: usize) -> Result<Option<String>> {
    loop {
        let ready: Option<String> = db
            .query_row(
                "SELECT w.agent FROM waiting w WHERE NOT EXISTS (
               SELECT 1 FROM attempts WHERE role=w.agent AND status IN ('starting','running'))
             AND (EXISTS(SELECT 1 FROM branches WHERE parent=w.agent AND status='confirming')
             OR NOT EXISTS (SELECT 1 FROM branches b WHERE b.parent=w.agent
               AND (w.child IS NULL OR w.child=b.agent) AND b.status IN ('queued','running')))
             ORDER BY w.rowid LIMIT 1",
                [],
                |r| r.get(0),
            )
            .optional()?;
        if ready.is_some() {
            return Ok(ready);
        }
        let reserved: i64 = db.query_row(
            "SELECT count(*) FROM branches WHERE status='confirming'",
            [],
            |r| r.get(0),
        )?;
        if reserved >= free as i64 {
            return Ok(None);
        }
        let child: Option<(String, String, bool)> = db
            .query_row(
                "SELECT agent,parent,coalesce(unixepoch()-queued_at>=30,0) FROM branches
             WHERE status='queued' ORDER BY queued_at IS NOT NULL,rowid LIMIT 1",
                [],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        let Some((name, parent, stale)) = child else {
            return Ok(None);
        };
        if !stale {
            return Ok(Some(name));
        }
        if db.execute(
            "UPDATE branches SET status='confirming',offered_at=unixepoch()
            WHERE agent=? AND status='queued'",
            [&name],
        )? > 0
        {
            event(
                db,
                &name,
                "confirmation_requested",
                &json!({"parent":parent,"timeout_s":180}),
            )?;
        }
    }
}

pub(super) fn next(h: &Harness, free: usize) -> Result<Option<Job>> {
    let db = &h.db;
    let Some(agent) = choose(db, free)? else {
        return Ok(None);
    };
    if waiting(db, &agent)? {
        db.execute(
            "UPDATE branches SET joined=1 WHERE parent=? AND status IN ('candidate','failed')",
            [&agent],
        )?;
    }
    let Some(meta) = info(db, &agent)? else {
        return scheduler::worker_job(&h.run.config, &archive::state(db)?, &agent).map(Some);
    };
    let id = field(&meta, "task")?;
    Ok(Some(Job {
        agent: agent.clone(),
        unit: agent.clone(),
        files: vec![format!("drafts/{id}.airr")],
        assignment: json!({"helper":meta,"tasks":[{"task_id":id,"worker":agent}],"prefix":meta["prefix"]}),
    }))
}

pub(super) fn finish(h: &Harness, job: &Job, success: bool) -> Result<()> {
    let db = &h.db;
    let agent = &job.agent;
    let state = archive::state(db)?;
    let helper = &job.assignment["helper"];
    let mut wait = false;
    for child in children(db, agent)? {
        if !success || child["status"] == "confirming" {
            cancel(&h.root, db, field(&child, "branch")?)?;
        } else if matches!(child["status"].as_str(), Some("queued" | "running")) {
            wait = true;
        }
    }
    let unjoined=db.query_row(
        "SELECT EXISTS(SELECT 1 FROM branches WHERE parent=? AND joined=0 AND status IN ('candidate','failed'))",
        [agent],|r|r.get::<_,bool>(0))?;
    if success
        && (wait || unjoined)
        && state
            .tasks
            .iter()
            .any(|t| t.report.is_none() && (t.worker == *agent || helper["task"] == t.task_id))
    {
        db.execute("INSERT OR IGNORE INTO waiting(agent) VALUES(?)", [agent])?;
    }
    if helper.is_null() {
        if guidance(db, agent)?.is_some()
            && state
                .tasks
                .iter()
                .any(|t| t.worker == *agent && t.report.is_none())
        {
            db.execute("INSERT OR IGNORE INTO waiting(agent) VALUES(?)", [agent])?;
        }
        for t in state
            .tasks
            .iter()
            .filter(|t| t.worker == *agent && t.report.is_none())
        {
            drafts::record(
                (&h.root, db, &state),
                agent,
                &t.task_id,
                "exit",
                None,
                None,
                None,
            )?;
        }
        return Ok(());
    }
    let id = field(helper, "task")?;
    if !owns(db, agent, id)? || waiting(db, agent)? {
        return Ok(());
    }
    let mut result = json!({"parent":helper["parent"],"tasks":[id],"base":helper["base"]});
    let mut candidate = None;
    let outcome = if success {
        let v = drafts::record(
            (&h.root, db, &state),
            agent,
            id,
            "candidate",
            None,
            None,
            None,
        )?;
        let parent = field(helper, "parent")?;
        let dir = h.draft(parent).join("checkouts");
        fs::create_dir_all(&dir)?;
        let text = drafts::content(&h.root, id, &v.oid)?;
        write(dir.join(format!("{agent}.airr")), &text)?;
        let task = state.task(id)?;
        let scope = state.draft_scope()?;
        let base = drafts::content(&h.root, id, field(helper, "base")?)?;
        if let (Ok(current), Ok(old)) = (task.split(&text, &scope), task.split(&base, &scope)) {
            result["changed"] = json!(current.changed_names(&old));
        }
        let summary:Option<String>=db.query_row("SELECT substr(json_extract(detail,'$.event.part.text'),-1200)
            FROM events WHERE agent=? AND method='opencode' AND status='text' ORDER BY seq DESC LIMIT 1",[agent],|r|r.get(0)).optional()?.flatten();
        let check: Option<String> = db
            .query_row(
                "SELECT r.status FROM worker_drafts d JOIN requests r USING(request_id)
            WHERE d.branch=? AND d.task=? AND d.oid=? ORDER BY d.id DESC LIMIT 1",
                params![agent, id, v.oid],
                |r| r.get(0),
            )
            .optional()?;
        result["summary"] = json!(summary);
        result["check"] = json!(check);
        candidate = Some(v.version);
        "candidate"
    } else {
        "failed"
    };
    result["version"] = json!(candidate);
    if db.execute(
        "UPDATE branches SET status=?,candidate=?,result=? WHERE agent=? AND status='running'",
        params![outcome, candidate, result.to_string(), agent],
    )? > 0
    {
        event(db, agent, outcome, &result)?;
    }
    Ok(())
}
