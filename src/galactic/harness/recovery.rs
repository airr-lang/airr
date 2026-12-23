//! The original Architect can advise a blocked Worker or submit a checked
//! repair from a pinned copy. Unchanged evidence never starts an idle loop.
use super::*;
use scheduler::Job;

pub(super) fn next(h: &Harness, idle: bool) -> Result<Option<Job>> {
    let db = &h.db;
    if !idle
        && !db.query_row(
            "SELECT EXISTS(SELECT 1 FROM recovery WHERE blocked=1)",
            [],
            |r| r.get::<_, bool>(0),
        )?
    {
        return Ok(None);
    }
    let state = archive::state(db)?;
    if state.phase != "dispatched" {
        return Ok(None);
    }
    let dir = h.draft("architect");
    let mut files = vec![];
    let mut todo = vec![];
    let mut recipients = BTreeSet::new();
    for task in state
        .tasks
        .iter()
        .filter(|t| t.worker != "architect" && t.report.is_none())
    {
        let id = &task.task_id;
        recipients.insert(task.worker.clone());
        let prior: Option<(bool, Option<String>, Option<String>)> = db
            .query_row(
                "SELECT blocked,evidence,error FROM recovery WHERE task=?",
                [id],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        let (blocked, seen, error) = prior.unwrap_or_default();
        if !idle && !blocked {
            continue;
        }
        let version = drafts::version(db, &task.worker, id, "latest")?;
        // A live warning and the final handoff have different options. Once
        // workers drain, a contract change can safely advance the plan.
        let key =
            hash(json!([idle, state.plan_version, version.oid, task.notes, error]).to_string());
        db.execute(
            "INSERT INTO recovery(task,blocked,evidence) VALUES(?,0,?)
            ON CONFLICT(task) DO UPDATE SET evidence=excluded.evidence,blocked=0",
            params![id, key],
        )?;
        if seen.as_ref() == Some(&key) {
            continue;
        }
        let file = format!("drafts/{id}.airr");
        ensure!(
            !h.run.baseline.contains_key(&file),
            "recovery path conflicts with a project input"
        );
        let path = tree::path(&dir, &file)?;
        let pin = path.with_extension("json");
        if error.is_none()
            || !path.is_file()
            || !pin.is_file()
            || read::<Json>(&pin)?["oid"] != version.oid
        {
            write(&path, drafts::content(&h.root, id, &version.oid)?)?;
        }
        write(
            pin,
            json!({"base_revision":state.revision,"body_version":task.body_version,"oid":version.oid}).to_string(),
        )?;
        let feedback:Option<String>=db.query_row("SELECT substr(coalesce(json_extract(r.result,'$.targets[0].error'),json_extract(r.result,'$.error')),1,1024)
            FROM worker_drafts d JOIN requests r USING(request_id) WHERE d.branch=? AND d.task=?
            AND d.action IN ('check','test','submit','query') ORDER BY d.id DESC LIMIT 1",
            params![task.worker,id],|r|r.get(0)).optional()?.flatten();
        files.push(file);
        todo.push(json!({"task_id":id,"name":task.name,"worker":task.worker,"version":version.version,"feedback":feedback,
            "last_repair":error,"progress":task.notes.last(),"prefix":format!("w{}_",&task.worker[7..])}));
    }
    if todo.is_empty() {
        return Ok(None);
    }
    let assignment = json!({"unresolved":todo,"recipients":recipients,"trigger":if idle{"workers_exited"}else{"blocked"}});
    h.event("architect", "recovery", "starting", &assignment)?;
    Ok(Some(Job {
        agent: "architect".into(),
        unit: "recovery".into(),
        files,
        assignment,
    }))
}

#[derive(Deserialize, Default)]
#[serde(default, deny_unknown_fields)]
struct Decision {
    amend: BTreeMap<String, Vec<String>>,
    repair: Vec<String>,
    retry: BTreeMap<String, String>,
    instruct: BTreeMap<String, String>,
    stop: Option<String>,
}

pub(super) fn finish(h: &Harness, job: &Job, id: &str) -> Result<()> {
    let dir = h.draft("architect");
    let file = dir.join("recovery.json");
    let mut answer: Decision = if file.is_file() {
        let decision = read(&file);
        fs::rename(
            file,
            h.root.join("messages").join(format!("{id}.recovery.json")),
        )?;
        decision.unwrap_or_default()
    } else {
        Decision::default()
    };
    if answer.amend.is_empty()
        && answer.repair.is_empty()
        && answer.retry.is_empty()
        && answer.instruct.is_empty()
    {
        // Older prompts offered "stop". Give the same Architect a chance to
        // turn a diagnosis into action. Identical evidence still ends the loop.
        let reason = answer
            .stop
            .as_deref()
            .unwrap_or("Missing or invalid recovery.json");
        h.event(
            "architect",
            "recovery",
            "needs_action",
            &json!({"reason":reason}),
        )?;
        for task in job.assignment["unresolved"]
            .as_array()
            .context("missing recovery tasks")?
        {
            h.db.execute(
                "UPDATE recovery SET error=? WHERE task=?",
                params!["No action taken. Repair, amend the internal contract, or give the owner a specific next step.",
                    model::field(task, "task_id")?],
            )?;
        }
        return Ok(());
    }
    let mut seen = BTreeSet::new();
    for task in answer.repair.iter().chain(answer.retry.keys()) {
        ensure!(
            job.files.contains(&format!("drafts/{task}.airr")) && seen.insert(task),
            "expected distinct unresolved tasks"
        );
    }
    let seat: wire::Session = read(dir.join(".galactic.json"))?;
    let publish = |task: &str, edits: Option<Vec<String>>| -> Result<bool> {
        let path = tree::path(&dir, &format!("drafts/{task}.airr"))?;
        let pin: Json = read(path.with_extension("json"))?;
        let state = archive::state(&h.db)?;
        let req = Request {
            version: 1,
            request_id: nonce::<12>()?,
            method: if edits.is_some() { "amend" } else { "repair" }.into(),
            session_id: seat.session_id.clone(),
            run_id: state.run_id,
            plan_version: state.plan_version,
            plan_sha256: state.plan_sha256,
            data: edits.map_or_else(|| json!({}), |edits| json!({"edits":edits})),
            targets: vec![Target {
                task_id: task.to_owned(),
                base_revision: pin["base_revision"].as_u64().context("base")?,
                body_version: pin["body_version"].as_u64().context("body")?,
                task_version: 1,
                assignment_version: 1,
                draft: fs::read_to_string(&path)?,
            }],
        };
        let result = wire::call_attempt(&seat, req, Some(id.to_owned()))?;
        if result["status"] == "published" {
            h.db.execute("UPDATE recovery SET error=NULL WHERE task=?", [task])?;
            return Ok(true);
        }
        let error = result["targets"][0]["error"]
            .as_str()
            .or(result["error"].as_str())
            .unwrap_or("check failed");
        h.db.execute(
            "UPDATE recovery SET error=? WHERE task=?",
            params![error.chars().take(1024).collect::<String>(), task],
        )?;
        Ok(false)
    };
    for (task, edits) in answer.amend {
        ensure!(
            job.files.contains(&format!("drafts/{task}.airr")),
            "expected an unresolved task"
        );
        if !publish(&task, Some(edits))? {
            answer.repair.retain(|other| other != &task);
            answer.retry.remove(&task);
            continue;
        }
        // The amendment rebased both copies. Keep the Architect's own body
        // across a failed verification until the Worker actually edits again.
        let state = archive::state(&h.db)?;
        let version = drafts::version(&h.db, &state.task(&task)?.worker, &task, "latest")?;
        let pin = tree::path(&dir, &format!("drafts/{task}.json"))?;
        let mut updated: Json = read(&pin)?;
        updated["oid"] = json!(version.oid);
        write(pin, updated.to_string())?;
        if let Some(message) = answer.retry.get_mut(&task) {
            *message = format!(
                "The contract was amended. Read drafts/{task}.airr, check and submit your saved body. {message}"
            );
        } else if !answer.repair.contains(&task) {
            answer.repair.push(task);
        }
    }
    for task in answer.repair {
        publish(&task, None)?;
    }
    let state = archive::state(&h.db)?;
    let mut messages = BTreeMap::<String, Vec<String>>::new();
    for (task, msg) in answer.retry {
        let t = state.task(&task)?;
        if t.report.is_none() {
            messages
                .entry(t.worker.clone())
                .or_default()
                .push(format!("{task} {msg}"));
        }
    }
    for (agent, msg) in answer.instruct {
        ensure!(
            job.assignment["recipients"]
                .as_array()
                .is_some_and(|v| v.iter().any(|a| a == &agent)),
            "unknown recipient"
        );
        messages.entry(agent).or_default().push(msg);
    }
    for (agent, notes) in messages {
        if !state
            .tasks
            .iter()
            .any(|t| t.worker == agent && t.report.is_none())
        {
            continue;
        }
        h.event(
            "architect",
            "recovery",
            "guided",
            &json!({"agent":agent,"message":notes.join("\n")}),
        )?;
        h.db.execute(
            "INSERT OR REPLACE INTO guidance VALUES(?,?)",
            params![agent, notes.join("\n")],
        )?;
        if !h.db.query_row(
            "SELECT EXISTS(SELECT 1 FROM attempts WHERE role=? AND status='running')",
            [&agent],
            |r| r.get::<_, bool>(0),
        )? {
            h.db.execute("INSERT OR IGNORE INTO waiting(agent) VALUES(?)", [&agent])?;
        }
    }
    Ok(())
}
