//! Compare one fixed-budget history run against the original observations.
//! Neither the plan nor a kernel request reads these diagnostics.
use super::*;

#[derive(Default, serde::Serialize)]
struct Outcomes {
    selected: usize,
    accepted: usize,
    changed_axioms: usize,
    failed_same_budget: usize,
    failed_other_budget: usize,
    failed_unknown_budget: usize,
    untested: usize,
}

impl Outcomes {
    fn record(&mut self, status: usize, changed: bool, same: Option<bool>) {
        self.selected += 1;
        match (status, same) {
            (0, _) => {
                self.accepted += 1;
                self.changed_axioms += usize::from(changed);
            }
            (1, Some(true)) => self.failed_same_budget += 1,
            (1, Some(false)) => self.failed_other_budget += 1,
            (1, None) => self.failed_unknown_budget += 1,
            _ => self.untested += 1,
        }
    }
}

pub(in crate::batches) fn compare(dir: &Path, out: &Path, batches: &[Batch]) -> Result<()> {
    let report: Value = serde_json::from_reader(File::open(dir.join("history.json"))?)?;
    let lock: Value = serde_json::from_reader(File::open(out.join("history.lock"))?)?;
    let rows = fs::read(dir.join("history.ndjson"))?;
    ensure!(
        lock["rows_sha256"] == format!("{:x}", Sha256::digest(&rows)),
        "changed historical results"
    );
    let mut previous = HashMap::new();
    for line in rows.as_slice().lines() {
        let row: Value = serde_json::from_str(&line?)?;
        if row["status"] == "accepted" {
            let name = row["name"].as_str().context("missing historical name")?;
            previous.insert(
                name.to_owned(),
                (row["accepted_batch"].as_u64(), history::axioms(&row)?),
            );
        }
    }
    drop(rows);
    let mut total = Outcomes::default();
    let mut definitions = Outcomes::default();
    let mut libraries = BTreeMap::<_, Outcomes>::new();
    let mut differences = tempfile::NamedTempFile::new_in(out)?;
    let mut writer = std::io::BufWriter::new(differences.as_file_mut());
    let mut stage_counts = BTreeMap::<String, BTreeMap<String, usize>>::new();
    let mut published = BTreeMap::<String, BTreeMap<String, usize>>::new();
    let mut seconds = 0.0;
    for (i, batch) in batches.iter().enumerate() {
        let path = out.join(format!("{i:04}"));
        let budget = json!(batch.budget);
        let mut observe = |name: &str, module: &str, status, row: &Value| -> Result<()> {
            ensure!(
                row.is_null() || row["module"] == module,
                "unexpected module for {name}"
            );
            let (prior, used) = previous.remove(name).context("unknown recheck root")?;
            let old = prior.map(|n| &report["batches"][n as usize]["budget"]);
            // Some early runs did not report all limits. Do not infer
            // equality from a missing budget or a matching depth alone.
            let same = old
                .filter(|b| budget.as_object().unwrap().keys().all(|k| b[k].is_u64()))
                .map(|b| *b == budget);
            let changed = status == 0 && history::axioms(row)? != used;
            if name == "Function.eval" {
                definitions.record(status, changed, same);
            } else {
                total.record(status, changed, same);
                let lib = module.split('.').next().unwrap().to_owned();
                libraries
                    .entry(lib)
                    .or_default()
                    .record(status, changed, same);
            }
            let stages = observations(status, row);
            for (stage, value) in stages.as_object().unwrap() {
                let key = value.as_str().context("missing stage status")?.to_owned();
                *stage_counts
                    .entry(stage.clone())
                    .or_default()
                    .entry(key.clone())
                    .or_default() += 1;
                if batch.label == "published" {
                    *published
                        .entry(stage.clone())
                        .or_default()
                        .entry(key)
                        .or_default() += 1;
                }
            }
            if status != 0 || changed {
                let reason = ["changed_axioms", "failed", "untested"][status];
                let diff = json!({"batch":i, "name":name, "module":module, "reason":reason,
                    "accepted_batch":prior, "same_budget":same, "previous_used":used,
                    "used":row["used"], "error":row["error"], "stages":stages});
                serde_json::to_writer(&mut writer, &diff)?;
                writeln!(writer)?;
            }
            Ok(())
        };
        if path.join("summary.json").try_exists()? {
            let result = summary(&path, batch, true)?;
            seconds += result["seconds"].as_f64().context("missing batch time")?;
            visit_rows(&path, &batch.plan, &result, observe)?;
        } else {
            for (name, module) in batch.plan.entries() {
                observe(name, module, 2, &Value::Null)?;
            }
        }
    }
    ensure!(previous.is_empty(), "incomplete recheck selection");
    writer.flush()?;
    drop(writer);
    differences.persist(out.join("differences.ndjson"))?;
    let summary = json!({"plan":lock,"batch_seconds_sum":seconds,"theorems":total,
                         "definitions":definitions,"libraries":libraries,
                         "stages":stage_counts,"published_stages":published});
    atomic(
        &out.join("comparison.json"),
        &serde_json::to_vec_pretty(&summary)?,
    )?;
    println!(
        "{} historical theorems reaccepted, {} changed axiom sets, {} untested",
        total.accepted, total.changed_axioms, total.untested
    );
    Ok(())
}

// Older batches wrote used axioms only after both source checks. They
// cannot always distinguish which half failed. Preserve that uncertainty.
fn observations(status: usize, row: &Value) -> Value {
    if status != 1 {
        return stages(if status == 0 { "accepted" } else { "untested" }, None);
    }
    if row["stages"].is_object() {
        return row["stages"].clone();
    }
    if !row["used"].is_array() {
        return json!({"original":"unknown", "reload":"unknown",
                      "reference":"untested","revocation":"untested"});
    }
    let error = row["error"].as_str().unwrap_or_default();
    if error.starts_with("AirR:") {
        return stages("failed", Some("reference"));
    }
    if error.starts_with("strict replay:") || error.starts_with("unexpected strict ") {
        return stages("failed", Some("revocation"));
    }
    json!({"original":"passed", "reload":"passed",
           "reference":"unknown","revocation":"unknown"})
}
