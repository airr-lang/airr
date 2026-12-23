//! OpenCode 2.x standalone adapter. JSON stdout is a progress stream. Native
//! child calls can be missing there, so read usage from the session tree.
use super::*;
use driver::{Capabilities, Driver, End, Notice, Process, Session, Turn};
use std::os::unix::fs::FileExt;

pub struct OpenCode;

// Pass a single typed array to the existing CLI. User text is never parsed
// by a shell or shared through a mutable request file.
const AIRR_TOOL: &str = r#"
import { execFile } from 'node:child_process'
import { join } from 'node:path'
export default {
  id: 'galactic-airr',
  async setup(api) {
    await api.tool.transform(tools => {
      tools.add({
        name: 'airr',
        description: 'Send one AirR command. Pass the JSON array shown in your instructions as args.',
        options: { permission: 'airr' },
        input: { type: 'object', properties: { args: { type: 'array', items: { type: 'string' }, minItems: 1 } },
                 required: ['args'], additionalProperties: false },
        async execute({ args }, { signal }) {
          const exe = join(process.env.AIRR_GALACTIC_RUN, 'bin', 'airr')
          return await new Promise((resolve, reject) => {
            const child = execFile(exe, ['--server=off', 'galactic', 'tool', '--stdin'],
              { cwd: api.location.directory, signal, maxBuffer: 8388608 },
              (error, out, err) => {
                const text = out.trim() || JSON.stringify({status: 'failed', error: err.trim() || error?.message})
                resolve({content: [{ type: 'text', text }]})
              })
            child.stdin.on('error', reject)
            child.stdin.end(JSON.stringify(args))
          })
        }
      })
    })
  }
}
"#;

fn plugin(root: &Path, cfg: &mut Json, name: &str, source: &str) -> Result<tempfile::TempDir> {
    let dir = tempfile::tempdir_in(root.join("bin"))?;
    write(
        dir.path().join("package.json"),
        json!({
            "name":name,"version":"1.0.0","type":"module","exports":{"./server":"./hook.mjs"}
        })
        .to_string(),
    )?;
    write(dir.path().join("hook.mjs"), source)?;
    if cfg["plugins"].is_null() {
        cfg["plugins"] = json!([]);
    }
    cfg["plugins"]
        .as_array_mut()
        .context("expected a plugin list")?
        .push(json!(dir.path()));
    Ok(dir)
}

fn has_tool(config: &Config, job: &scheduler::Job) -> bool {
    job.unit != "recovery" && (config.airr_solo() || config.frozen())
}

// Interrupt only BETWEEN model calls. Killing the process when the publisher
// commits can discard the last token report and leave no native fork boundary.
const PLAN_HOOK: &str = r#"
import { existsSync, writeFileSync } from 'node:fs'
export default {
  id: 'galactic-dispatch',
  async setup(api) {
    await api.session.hook('context', async ({ sessionID }) => {
      if (!existsSync(process.env.AIRR_DISPATCH)) return
      writeFileSync(new URL('ack', import.meta.url), sessionID, { flag: 'wx' })
      await api.session.interrupt({ sessionID })
    })
  }
}
"#;

struct PlanHook {
    dir: tempfile::TempDir,
    dispatch: PathBuf,
    published: Option<Instant>,
}

impl PlanHook {
    fn install(turn: &Turn<'_>, cfg: &mut Json, cmd: &mut Command) -> Result<Option<Self>> {
        if !turn.config.frozen() || (turn.job.unit != "plan" && !turn.config.fork) {
            return Ok(None);
        }
        let bin = turn.root.join("bin");
        let dir = plugin(turn.root, cfg, "galactic-dispatch", PLAN_HOOK)?;
        let dispatch = bin.join(format!("{}.dispatch", turn.id));
        cmd.env("AIRR_DISPATCH", &dispatch);
        Ok(Some(Self {
            dir,
            dispatch,
            published: None,
        }))
    }

    fn acknowledged(&self, session: &str) -> bool {
        self.dispatch.is_file()
            && fs::read_to_string(self.dir.path().join("ack")).is_ok_and(|id| id == session)
    }
}

fn command(dir: &Path) -> Command {
    let mut cmd = Command::new("opencode");
    cmd.current_dir(dir)
        .env("OPENCODE_DISABLE_AUTOUPDATE", "1")
        .env("OPENCODE_DISABLE_MODELS_FETCH", "1")
        .env("NO_COLOR", "1");
    cmd
}

fn settings(turn: &Turn<'_>) -> Result<Json> {
    // The operator supplies provider settings through OpenCode's normal
    // environment. Never persist them or the login credentials in a run.
    let mut config: Json = match std::env::var("OPENCODE_CONFIG_CONTENT") {
        Ok(raw) => serde_json::from_str(&raw).context("invalid OpenCode config")?,
        Err(_) => json!({}),
    };
    ensure!(config.is_object(), "expected OpenCode config object");
    let policy = OpenCode.permissions(turn.config, turn.job, &turn.cwd);
    if turn.config.mode == Mode::Native {
        ensure!(
            config["experimental"].is_null() || config["experimental"].is_object(),
            "expected experimental settings to be an object"
        );
        config["experimental"]["subagent_depth"] = policy["subagent_depth"].clone();
    }
    if let Some(guide) = turn.config.guide() {
        let file = turn.root.join("bin/guide.md");
        if !file.is_file() {
            write(&file, guide)?;
        }
        ensure!(
            fs::read_to_string(&file)? == *guide,
            "changed operator guide"
        );
        if config["instructions"].is_null() {
            config["instructions"] = json!([]);
        }
        config["instructions"]
            .as_array_mut()
            .context("expected instructions list")?
            .push(json!(file));
    }
    config["permissions"] = policy["rules"].clone();
    Ok(config)
}

fn policy(cfg: &Config, job: &scheduler::Job, cwd: &Path) -> Json {
    let allow = |action: &str, resource: &str| json!({"action":action,"resource":resource,"effect":"allow"});
    let mut rules = vec![
        json!({"action":"*","resource":"*","effect":"deny"}),
        allow("read", "*"),
        allow("grep", "*"),
        allow("glob", "*"),
    ];
    let container = cfg.container_shell();
    if container {
        rules.push(allow("shell", "*"));
    } else {
        rules.push(allow("shell", "grep *"));
        rules.push(allow("shell", "rg *"));
    }
    let worker = job.agent != "architect";
    let protect = |rules: &mut Vec<Json>| {
        for path in [".galactic.json", "opencode.db*", "requests/*", "bin/*"] {
            rules.push(json!({"action":"read","resource":path,"effect":"deny"}));
        }
    };
    if job.unit == "recovery" {
        for path in job
            .files
            .iter()
            .map(String::as_str)
            .chain(["recovery.json"])
        {
            rules.push(allow("edit", path));
        }
        protect(&mut rules);
        return json!({"rules":rules,"subagent_depth":0});
    }
    rules.push(allow("edit", "request.json"));
    if !container {
        rules.push(allow("shell", "airr galactic tool"));
    }
    if cfg.mode == Mode::Native {
        rules.push(allow("subagent", "general"));
    }
    if has_tool(cfg, job) {
        rules.push(allow("airr", "*"));
    }
    for name in &job.files {
        rules.push(allow("edit", name));
        if cwd.join(name).is_dir() {
            rules.push(allow("edit", &format!("{name}/*")));
        }
    }
    if cfg.frozen() {
        if !container {
            rules.push(allow("shell", "airr galactic request"));
        }
        if !container && cfg.fork {
            let mut calls = vec![json!(["status"]), json!(["graph"])];
            if worker {
                calls.extend([json!(["resources"]), json!(["children"]), json!(["join"])]);
                for task in job.assignment["tasks"].as_array().into_iter().flatten() {
                    if !task["task_id"]
                        .as_str()
                        .and_then(|id| id.strip_prefix("t-"))
                        .is_some_and(|id| !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()))
                    {
                        continue;
                    }
                    for cmd in ["check", "test", "submit", "history", "read", "draft"] {
                        if cmd != "submit" || job.assignment["helper"].is_null() {
                            calls.push(json!([cmd, task["task_id"]]));
                        }
                    }
                }
            } else {
                calls.extend([
                    json!(["work", "plan.json"]),
                    json!(["propose", "plan.json"]),
                ]);
            }
            for call in calls {
                let cmd = format!("airr galactic request '{call}'");
                rules.push(allow("shell", &cmd));
            }
        }
        if !worker {
            rules.push(allow("edit", "plan.json"));
        } else if cfg.fork {
            rules.push(allow("edit", "scratch/*.airr"));
        }
        protect(&mut rules);
    } else {
        if !container {
            rules.extend(
                project::DRAFT_COMMANDS
                    .iter()
                    .map(|cmd| allow("shell", cmd)),
            );
        }
        rules.push(allow("edit", "blocked.md"));
        if job.unit == "plan" {
            rules.push(allow("edit", "team.json"));
        }
        if !worker && cfg.experiment.is_some() {
            rules.push(allow("edit", "submission.json"));
        }
    }
    json!({"rules":rules, "subagent_depth":u8::from(cfg.mode==Mode::Native)})
}

fn native(path: &Path) -> Result<Connection> {
    Ok(Connection::open_with_flags(
        path,
        rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY,
    )?)
}

// Exclude the current tool call. Its reply belongs only to the parent.
pub(super) fn boundary(seat: &Path) -> Result<Option<(String, String)>> {
    let path = seat.join("opencode.db");
    if !path.is_file() {
        return Ok(None);
    }
    Ok(native(&path)?.query_row(
        "SELECT m.session_id,m.id FROM session_message m
         WHERE m.session_id=(SELECT id FROM session_v2 WHERE directory=? ORDER BY time_created DESC,rowid DESC LIMIT 1)
           AND (m.type='user' OR (m.type='idle' AND json_extract(m.data,'$.outcome')='succeeded')
           OR (m.type='assistant' AND json_extract(m.data,'$.time.completed') IS NOT NULL))
           AND NOT EXISTS(SELECT 1 FROM session_part p WHERE p.session_id=m.session_id AND p.message_id=m.id
           AND p.type='tool' AND json_extract(p.data,'$.state.status') IN ('pending','running'))
         ORDER BY m.seq DESC LIMIT 1",[seat.to_str().context("invalid seat")?],|r|Ok((r.get(0)?,r.get(1)?))).optional()?)
}

// OpenCode uses the stored directory even when the process cwd changed.
// Only touch this run's private session copy, never the user's CLI database.
fn relocate(path: &Path, id: &str, cwd: &Path) -> Result<()> {
    let mut db = Connection::open_with_flags(path, rusqlite::OpenFlags::SQLITE_OPEN_READ_WRITE)?;
    let tx = db.transaction()?;
    let dir = cwd.to_str().context("non UTF-8 session path")?;
    tx.execute(
        "UPDATE project SET worktree=?1 WHERE (id,worktree) IN
        (SELECT project_id,directory FROM session_v2 WHERE id=?2)",
        params![dir, id],
    )?;
    ensure!(
        tx.execute(
            "UPDATE session_v2 SET directory=? WHERE id=?",
            params![dir, id]
        )? == 1,
        "missing native session"
    );
    tx.commit()?;
    Ok(())
}

impl Driver for OpenCode {
    fn permissions(&self, config: &Config, job: &scheduler::Job, cwd: &Path) -> Json {
        policy(config, job, cwd)
    }
    fn capabilities(&self) -> Capabilities {
        Capabilities {
            name: "opencode",
            resume: true,
            fork: true,
            parallel: true,
            native_subagents: true,
            usage: true,
            report_version: 1,
            permissions: true,
            hard_cost_limit: false,
        }
    }
    fn version(&self, root: &Path) -> Result<String> {
        let out = driver::output(command(root).arg("--version"), Duration::from_secs(15))
            .context("cannot start opencode --version")?;
        let text = String::from_utf8(out.stdout)?.trim().to_owned();
        ensure!(
            out.status.success() && text.starts_with("opencode v2."),
            "expected OpenCode 2.x with standalone sessions and tool permissions"
        );
        Ok(text)
    }
    fn start(&self, turn: Turn<'_>) -> Result<Box<dyn Session>> {
        let seat = client::workspace(turn.root, &turn.job.agent, 1);
        let path = seat.join("opencode.db");
        let bin = turn.root.join("bin");
        let paths = std::env::var_os("PATH").unwrap_or_default();
        let mut cmd = command(&turn.cwd);
        let mut config = settings(&turn)?;
        let tool = has_tool(turn.config, turn.job)
            .then(|| plugin(turn.root, &mut config, "galactic-airr", AIRR_TOOL))
            .transpose()?;
        let plan = PlanHook::install(&turn, &mut config, &mut cmd)?;
        cmd.env(
            "PATH",
            std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(&paths)))?,
        )
        .env("OPENCODE_DB", &path)
        .env("OPENCODE_CONFIG_CONTENT", config.to_string())
        .env("AIRR_GALACTIC_RUN", turn.root)
        .env("AIRR_GALACTIC_ATTEMPT", turn.id)
        .args(["--standalone", "run", "--format", "json"]);
        if let Some(model) = &turn.config.model {
            cmd.args(["--model", model]);
        }
        let mut session = turn.session;
        if let Some(s) = &session
            && (!path.exists()
                || !native(&path)?.query_row(
                    "SELECT EXISTS(SELECT 1 FROM session_v2 WHERE id=?)",
                    [s],
                    |r| r.get::<_, bool>(0),
                )?)
        {
            // Backups may be restored with only the portable project history.
            session = None;
        }
        let mut fork = None;
        if let Some(s) = &session {
            relocate(&path, s, &turn.cwd)?;
            cmd.args(["--session", s]);
        } else if let Some(parent) = turn.parent {
            let helper = &turn.job.assignment["helper"];
            let source = helper["parent"].as_str().unwrap_or("architect");
            let from = native(&client::workspace(turn.root, source, 1).join("opencode.db"))?;
            let boundary = if helper.is_object() {
                let message = model::field(helper, "message")?;
                from.backup(rusqlite::MAIN_DB, &path, None)?;
                let db = Connection::open(&path)?;
                db.execute_batch("PRAGMA foreign_keys=ON")?;
                let seq: i64 = db
                    .query_row(
                        "SELECT seq FROM session_message WHERE session_id=? AND id=?",
                        params![parent, message],
                        |r| r.get(0),
                    )
                    .context("missing Worker fork boundary")?;
                db.execute(
                    "DELETE FROM session_message WHERE session_id=? AND seq>?",
                    params![parent, seq],
                )?;
                message.to_owned()
            } else {
                let (boundary, outcome) = last_idle(&from, &parent)?;
                if outcome != "succeeded" {
                    let pinned: Option<String> = archive::database(turn.root)?.query_row(
                        "SELECT json_extract(a.usage,'$.handoff_boundary') FROM attempts a
                     JOIN jobs j ON j.id=a.id WHERE j.session=? AND j.unit='plan'
                     AND a.status='finished' ORDER BY j.rowid DESC LIMIT 1",
                        [&parent],
                        |r| r.get(0),
                    )?;
                    ensure!(
                        outcome == "interrupted" && pinned.as_ref() == Some(&boundary),
                        "missing completed dispatch boundary"
                    );
                }
                from.backup(rusqlite::MAIN_DB, &path, None)?;
                boundary
            };
            relocate(&path, &parent, &turn.cwd)?;
            cmd.args(["--session", &parent, "--fork"]);
            fork = Some((parent, boundary));
        } else {
            cmd.args(["--title", turn.id]);
        }
        let process = Process::spawn(&mut cmd, turn.prompt.as_bytes())?;
        Ok(Box::new(Running {
            process,
            _tool: tool,
            plan,
            handed_off: false,
            path,
            cwd: turn.cwd,
            session,
            fork,
            offset: 0,
            buffer: vec![],
            error: false,
            last_read: Instant::now(),
            seen: BTreeSet::new(),
            seen_parts: BTreeSet::new(),
            started: BTreeSet::new(),
        }))
    }
}

struct Running {
    process: Process,
    _tool: Option<tempfile::TempDir>,
    plan: Option<PlanHook>,
    handed_off: bool,
    path: PathBuf,
    cwd: PathBuf,
    session: Option<String>,
    fork: Option<(String, String)>,
    offset: u64,
    buffer: Vec<u8>,
    error: bool,
    last_read: Instant,
    seen: BTreeSet<(String, String)>,
    seen_parts: BTreeSet<String>,
    started: BTreeSet<String>,
}

fn last_idle(db: &Connection, session: &str) -> Result<(String, String)> {
    db.query_row(
        "SELECT id, json_extract(data,'$.outcome') FROM session_message
         WHERE session_id=? AND type='idle' AND seq=(SELECT max(seq) FROM session_message WHERE session_id=?1)",
        [session], |r| Ok((r.get(0)?,r.get(1)?)),
    ).context("no terminal OpenCode idle boundary")
}

fn tokens(value: &Json) -> Option<meter::Tokens> {
    Some(meter::Tokens {
        input: value["input"].as_u64()?,
        output: value["output"].as_u64()?,
        reasoning: value["reasoning"].as_u64()?,
        cached: value["cache"]["read"].as_u64()?,
        cache_write: value["cache"]["write"].as_u64()?,
    })
}

impl Running {
    fn line(&mut self, item: Json, events: &mut Vec<Notice>) -> Result<()> {
        let kind = model::field(&item, "type")?;
        if let Some(s) = item["sessionID"].as_str() {
            if let Some(prior) = &self.session {
                ensure!(prior == s, "unexpected OpenCode session");
            } else {
                if let Some((parent, boundary)) = &self.fork {
                    let db = native(&self.path)?;
                    let (origin, raw, dir): (String, String, String) = db.query_row(
                        "SELECT fork_session_id,fork_boundary,directory FROM session_v2 WHERE id=?",
                        [s],
                        |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
                    )?;
                    ensure!(
                        Path::new(&dir) == self.cwd
                            && &origin == parent
                            && serde_json::from_str::<Json>(&raw)?
                                == json!({"type":"through","messageID":boundary}),
                        "unexpected fork boundary"
                    );
                }
                self.session = Some(s.to_owned());
            }
            events.push(Notice::Session(s.to_owned()));
        }
        if kind == "error" {
            if item["error"]["type"] == "aborted"
                && let (Some(plan), Some(id)) = (&self.plan, item["sessionID"].as_str())
                && plan.acknowledged(id)
            {
                self.handed_off = true;
                return Ok(());
            }
            self.error = true;
        }
        let part = &item["part"];
        if kind == "reasoning" || part["type"] == "reasoning" {
            return Ok(());
        }
        if let Some(id) = part["id"].as_str()
            && !self
                .seen_parts
                .insert(format!("{kind}:{}:{id}", part["messageID"]))
        {
            return Ok(());
        }
        if kind == "step_start"
            && let Some(message) = part["messageID"].as_str()
        {
            self.started.insert(message.to_owned());
        }
        // Keep only fields used by the local transcript. The public report
        // is built separately from the numeric ledger.
        let mut detail = json!({"sessionID":self.session,"type":kind,"part":{"id":part["id"],
            "messageID":part["messageID"],"tool":part["tool"],"status":part["state"]["status"]}});
        if kind == "text" {
            detail["part"]["text"] = transcript::text(&part["text"]);
        }
        if kind == "tool_use" {
            detail["part"]["state"] = transcript::tool(part, &self.cwd);
        }
        if kind == "error" {
            detail["error"] = item["error"]["name"].clone();
        }
        events.push(Notice::Progress {
            kind: kind.into(),
            detail,
        });
        Ok(())
    }

    fn stream(&mut self, events: &mut Vec<Notice>) -> Result<()> {
        let mut chunk = [0; 16384];
        loop {
            let n = self.process.stdout.read_at(&mut chunk, self.offset)?;
            if n == 0 {
                break;
            }
            self.offset += n as u64;
            self.buffer.extend_from_slice(&chunk[..n]);
            ensure!(self.buffer.len() <= wire::LIMIT, "oversize OpenCode event");
            while let Some(end) = self.buffer.iter().position(|b| *b == b'\n') {
                let raw = self.buffer.drain(..=end).collect::<Vec<_>>();
                if !raw.trim_ascii().is_empty() {
                    self.line(
                        serde_json::from_slice(&raw).context("invalid OpenCode event")?,
                        events,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn observe(&mut self, events: &mut Vec<Notice>, done: bool) -> Result<End> {
        let mut end = End::default();
        let Some(root) = &self.session else {
            return Ok(end);
        };
        let db = native(&self.path)?;
        let mut sessions=db.prepare("WITH RECURSIVE tree(id) AS (
            SELECT id FROM session_v2 WHERE id=? UNION SELECT s.id FROM session_v2 s JOIN tree t ON s.parent_id=t.id)
            SELECT id,parent_id,time_created,time_idle,idle_outcome FROM session_v2 WHERE id IN tree ORDER BY time_created")?;
        let mut rows = sessions.query([root])?;
        // Forked rows have new message IDs but retain the parent's sequence
        // numbers. Debit only rows beyond the pinned idle boundary.
        let mut messages=db.prepare("SELECT id,data FROM session_message WHERE type='assistant'
            AND session_id=?1 AND seq > (SELECT CASE WHEN s.fork_session_id IS NULL THEN -1 ELSE
                (SELECT seq FROM session_message WHERE session_id=s.fork_session_id
                 AND id=json_extract(s.fork_boundary,'$.messageID')) END FROM session_v2 s WHERE s.id=?1)
            ORDER BY seq")?;
        let mut complete = true;
        let mut root_ok = false;
        while let Some(row) = rows.next()? {
            let id: String = row.get(0)?;
            let outcome: Option<String> = row.get(4)?;
            let mut ok = outcome.as_deref() == Some("succeeded");
            if id == *root {
                if done && self.handed_off && outcome.as_deref() == Some("interrupted") {
                    let (boundary, result) = last_idle(&db, root)?;
                    ensure!(result == "interrupted", "unexpected dispatch outcome");
                    end.handoff_boundary = Some(boundary);
                    ok = true;
                }
                root_ok = ok;
            } else {
                end.children.push(
                    json!({"id":id,"parent":row.get::<_,String>(1)?,"start":row.get::<_,i64>(2)?,
                    "end":row.get::<_,Option<i64>>(3)?,"outcome":outcome}),
                );
            }
            complete &= ok;
            let mut rows = messages.query([&id])?;
            let mut any = false;
            while let Some(row) = rows.next()? {
                any = true;
                let mid: String = row.get(0)?;
                let key = (id.clone(), mid.clone());
                if !done && self.seen.contains(&key) {
                    continue;
                }
                let raw: Json = serde_json::from_str(row.get_ref(1)?.as_str()?)?;
                let count = tokens(&raw["tokens"]);
                if count.is_none() && !done {
                    continue;
                }
                if count.is_none() || !raw["error"].is_null() {
                    complete = false;
                }
                if !self.seen.insert(key) {
                    continue;
                }
                events.push(Notice::Step {
                    session: id.clone(),
                    message: mid,
                    tokens: count,
                });
            }
            complete &= any;
        }
        end.success = root_ok && !self.error;
        end.metered = complete
            && root_ok
            && self
                .started
                .iter()
                .all(|mid| self.seen.contains(&(root.clone(), mid.clone())));
        Ok(end)
    }
}

impl Session for Running {
    fn pid(&self) -> u32 {
        self.process.child.id()
    }
    fn cancel(&mut self) {
        self.process.stop();
    }
    fn poll(&mut self, events: &mut Vec<Notice>) -> Result<Option<End>> {
        let status = self.process.child.try_wait()?;
        self.stream(events)?;
        if let Some(plan) = &mut self.plan
            && status.is_none()
            && plan.dispatch.is_file()
        {
            let since = plan.published.get_or_insert_with(Instant::now);
            ensure!(
                since.elapsed() < Duration::from_secs(15),
                "OpenCode dispatch hook timed out"
            );
        }
        if status.is_none()
            && self.last_read.elapsed() < Duration::from_millis(80)
            && !events
                .iter()
                .any(|e| matches!(e,Notice::Progress{kind,..} if kind=="step_finish"))
        {
            return Ok(None);
        }
        self.last_read = Instant::now();
        let mut end = self.observe(events, status.is_some())?;
        let Some(code) = status else { return Ok(None) };
        end.success &= (if end.handoff_boundary.is_some() {
            code.code() == Some(1) && end.metered
        } else {
            code.success()
        }) && self.buffer.trim_ascii().is_empty();
        if !end.success {
            end.reason = Some(format!(
                "OpenCode failed ({code}, session recorded: {})",
                self.session.is_some()
            ));
        }
        Ok(Some(end))
    }
}
