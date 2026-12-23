//! Single-author AirR tools. Layout checks allow holes, final verification never does.
use super::*;

// Check a candidate before replacing the draft. Use the same frozen specification
// as final verification, including the entry samples and resource clause.
pub(super) fn preflight(config: &Config, path: &Path, target: Option<&str>) -> Result<Json> {
    let temp = tempfile::tempdir()?;
    let spec = temp.path().join("spec.json");
    let mut args = vec!["plan", "--offline", "--work"];
    if let Some(value) = &config.spec {
        write(&spec, serde_json::to_vec(value)?)?;
        args.extend([
            "--spec",
            spec.to_str().context("invalid specification path")?,
        ]);
    }
    args.push(
        path.file_name()
            .and_then(|s| s.to_str())
            .context("invalid draft path")?,
    );
    let result = project::invoke(
        model::compiler(path.parent().context("missing draft directory")?),
        &args,
        Duration::from_secs(config.budget.turn_seconds.min(15)),
    )?;
    let work = &result["output"];
    if result["status"] != "passed" {
        return Ok(json!({"stage":"preflight","status":"failed","error":work}));
    }
    let tasks = work["tasks"]
        .as_array()
        .context("missing preflight tasks")?;
    if let Some(name) = target
        && !tasks.iter().any(|t| t["name"] == name)
    {
        return Ok(
            json!({"stage":"preflight","status":"failed","error":format!("unknown target {name}")}),
        );
    }
    Ok(
        json!({"stage":"preflight","status":"passed","tasks":tasks.len(),
        "pending":work["pending"]["tasks"],"frozen":config.spec.is_some()}),
    )
}

fn draft(h: &Harness) -> Result<String> {
    let cfg = &h.run.config;
    let file = project::entry(cfg, "airr", &h.run.baseline)?;
    ensure!(
        cfg.airr_solo() && file.ends_with(".airr") && tree::writable(cfg, &file),
        "expected a writable solo AirR draft"
    );
    Ok(file)
}

fn edit(h: &Harness, op: &str, name: &str, edits: &[String]) -> Result<Json> {
    ensure!(
        matches!(op, "check" | "test"),
        "expected edit check|test NAME OLD NEW ..."
    );
    let file = draft(h)?;
    let path = tree::path(&h.draft("architect"), &file)?;
    let before = fs::read_to_string(&path)?;
    let text = client::replacements(&before, edits, false)?;
    let mut staged = tempfile::Builder::new()
        .suffix(".airr")
        .tempfile_in(path.parent().unwrap())?;
    staged.write_all(text.as_bytes())?;
    let mut result = preflight(&h.run.config, staged.path(), Some(name))?;
    if result["status"] != "passed" {
        result["applied"] = json!(false);
        return Ok(result);
    }
    let (backup, files) = h.snapshot_version("architect", "before_edit")?;
    ensure!(
        files.get(&file) == Some(&hash(&before)) && fs::read_to_string(&path)? == before,
        "draft changed during edit"
    );
    staged.persist(&path)?;
    // A failing proof is useful work. Keep its exact input and diagnostic together.
    let mut checked = project::inspect(
        h,
        "architect",
        op,
        vec![file, "--target".into(), name.into()],
    )
    .unwrap_or_else(|e| json!({"status":"failed","error":format!("{e:#}")}));
    checked["applied"] = json!(true);
    checked["edits_applied"] = json!(edits.len() / 2);
    checked["backup"] = json!(backup);
    Ok(checked)
}

// Return a bounded window with check outcomes. Operator history still covers
// the entire project. The model can only roll back its own AirR entry.
fn history(h: &Harness, before: Option<&String>) -> Result<Json> {
    let before = before
        .map(|s| s.parse::<i64>())
        .transpose()?
        .unwrap_or(i64::MAX);
    let mut q = h.db.prepare(
        "SELECT d.seq,e.status,json_extract(r.detail,'$.target'),r.status,
                json_extract(r.detail,'$.output.smoke.status')
         FROM drafts d JOIN events e ON e.seq=d.seq
         LEFT JOIN events r ON r.seq=(SELECT min(x.seq) FROM events x
           WHERE x.seq>d.seq AND x.agent=d.agent AND x.method IN ('check','test','plan','preflight','query')
             AND json_extract(x.detail,'$.draft')=d.seq)
         WHERE d.agent='architect' AND d.seq<? AND e.status!='before_edit'
         ORDER BY d.seq DESC LIMIT 8"
    )?;
    let rows = q
        .query_map([before], |r| {
            Ok(json!({"draft":r.get::<_,i64>(0)?,
        "action":r.get::<_,String>(1)?, "target":r.get::<_,Option<String>>(2)?,
        "status":r.get::<_,Option<String>>(3)?, "smoke":r.get::<_,Option<String>>(4)?}))
        })?
        .collect::<rusqlite::Result<Vec<_>>>()?;
    Ok(json!({"status":"ok","drafts":rows}))
}

fn restore(h: &Harness, seq: i64) -> Result<Json> {
    let file = draft(h)?;
    let files = project::saved(h, seq)?;
    let content = archive::object(
        &h.root,
        files.get(&file).context("no AirR entry in snapshot")?,
    )?;
    let (backup, current) = h.snapshot_version("architect", "before_restore")?;
    let path = tree::path(&h.draft("architect"), &file)?;
    ensure!(
        current.get(&file) == Some(&hash(fs::read(&path)?)),
        "draft changed during restore"
    );
    write(&path, content)?;
    let (version, _) = h.snapshot_version("architect", "restore")?;
    Ok(json!({"status":"ok","restored":seq,"backup":backup,"draft":version}))
}

pub(super) fn command(h: &Harness, agent: &str, cmd: &str, args: &[String]) -> Result<Json> {
    ensure!(
        h.run.config.airr_solo() && agent == "architect" && h.run.candidate.is_none(),
        "expected an active solo AirR draft"
    );
    match (cmd, args) {
        ("history", [] | [_]) => history(h, args.first()),
        ("restore", [seq]) => restore(h, seq.parse()?),
        ("edit", [op, name, edits @ ..]) => edit(h, op, name, edits),
        _ => bail!("expected history [BEFORE], restore DRAFT, or edit check|test NAME OLD NEW ..."),
    }
}

fn reason(error: &str) -> String {
    error
        .lines()
        .next()
        .unwrap_or_default()
        .split_whitespace()
        .filter(|word| !word.contains(".airr:"))
        .collect::<Vec<_>>()
        .join(" ")
}

pub(super) fn diagnose(h: &Harness, agent: &str, r: &mut Json) -> Result<()> {
    let Some(error) = r["output"]["error"].as_str() else {
        return Ok(());
    };
    let file = model::field(r, "file")?;
    let target = model::field(r, "target")?;
    let prev: Option<String> =
        h.db.query_row(
            "SELECT json_extract(detail,'$.output.error') FROM events
         WHERE agent=? AND method IN ('check','test') AND json_extract(detail,'$.file')=?
           AND json_extract(detail,'$.target')=? ORDER BY seq DESC LIMIT 1",
            params![agent, file, target],
            |r| r.get(0),
        )
        .optional()?
        .flatten();
    let repeated = prev.is_some_and(|s| reason(&s) == reason(error));
    let goal = json!(["query", "goal", file, "--target", target, "--brief"]);
    let imports = probes::suggestions(&h.draft(agent), error);
    if !imports.is_empty() {
        r["output"]["imports"] = json!(imports);
    }
    if repeated {
        r["output"]["repeated"] = json!(true);
        r["output"]["next"] = goal;
    }
    Ok(())
}
