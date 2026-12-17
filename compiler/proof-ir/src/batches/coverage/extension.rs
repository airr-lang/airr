//! Append disjoint selections to a frozen run. Only the pinned pair of
//! executables can perform acceptance. No historical judgment is imported.
use super::*;

mod retry;
mod review;
pub(crate) use review::review;
use std::path::PathBuf;

struct Executables<'a> {
    config: &'a Path,
    catalog: &'a Path,
    source: &'a str,
    tool: PathBuf,
    airr: PathBuf,
    workers: usize,
}

impl<'a> Executables<'a> {
    fn parse(
        config: &'a Path,
        catalog: &'a Path,
        mode: &'a [String],
        tools: &[u8],
        workers: Option<usize>,
    ) -> Result<Option<Self>> {
        match mode {
            [flag] if flag == "--coverage" => Ok(None),
            [flag, source, tool, airr] if flag == "--accept" => {
                let tool = Path::new(tool).canonicalize()?;
                let airr = Path::new(airr).canonicalize()?;
                ensure!(
                    tool_lock(&tool, &airr)? == tools,
                    "frozen tools.lock mismatch"
                );
                Ok(Some(Self {
                    config,
                    catalog,
                    source,
                    tool,
                    airr,
                    workers: workers.unwrap_or(1),
                }))
            }
            _ => anyhow::bail!("expected --coverage or --accept SOURCE TOOL AIRR"),
        }
    }

    fn run(
        &self,
        history: &Path,
        check: &Path,
        batches: &[Batch],
        budget: LibraryBudget,
        size: usize,
    ) -> Result<()> {
        if resume(check, batches).0.is_empty() {
            return Ok(());
        }
        let status = Command::new(&self.tool)
            .arg("--batch-library")
            .arg(self.config)
            .arg(self.catalog)
            .arg("--history")
            .arg(history)
            .arg(check)
            .arg(size.to_string())
            .arg("--depth")
            .arg((budget.depth - 1).to_string())
            .args(local_args(budget))
            .arg("--arena-bytes")
            .arg(budget.arena_bytes.to_string())
            .arg("--batch-workers")
            .arg(self.workers.to_string())
            .arg("--accept")
            .arg(self.source)
            .arg(&self.airr)
            .arg("resume")
            .status()?;
        let (missing, rejected) = resume(check, batches);
        ensure!(
            missing.is_empty() && (status.success() || (status.code() == Some(1) && rejected > 0)),
            "incomplete acceptance at {}",
            check.display()
        );
        Ok(())
    }
}

struct Selection {
    report: Value,
    rows: BTreeMap<String, Value>,
}

impl Selection {
    fn open(path: &Path, pins: &Pins) -> Result<Self> {
        let report: Value = serde_json::from_reader(File::open(path.join("history.json"))?)?;
        let bytes = fs::read(path.join("history.ndjson"))?;
        ensure!(
            report["catalog"] == json!(pins.hashes)
                && report["input"] == pins.manifest_header()
                && report["conflicts"] == json!([])
                && report["rows_sha256"] == format!("{:x}", Sha256::digest(&bytes)),
            "changed or conflicting history at {}",
            path.display()
        );
        let mut rows = BTreeMap::new();
        let mut seen = HashSet::new();
        for line in bytes.as_slice().lines() {
            let row: Value = serde_json::from_str(&line?)?;
            let name = row["name"].as_str().context("missing historical name")?;
            ensure!(
                seen.insert(name.to_owned()),
                "duplicate historical root {name}"
            );
            match row["status"].as_str() {
                Some("failed" | "untested") => continue,
                Some("accepted") => (),
                _ => anyhow::bail!("invalid historical root {name}"),
            }
            history::axioms(&row)?;
            rows.insert(name.to_owned(), row);
        }
        let defs = usize::from(rows.contains_key("Function.eval"));
        ensure!(
            report["theorems"]["accepted"] == rows.len() - defs
                && report["definitions"]["accepted"] == defs,
            "incomplete historical selection"
        );
        Ok(Self { report, rows })
    }

    fn subtract(&mut self, previous: &Self) -> Result<()> {
        for (name, old) in &previous.rows {
            let current = self
                .rows
                .remove(name)
                .with_context(|| format!("duplicate or missing previous root {name}"))?;
            ensure!(
                current["module"] == old["module"]
                    && history::axioms(&current)? == history::axioms(old)?,
                "changed module or axioms for {name}"
            );
        }
        Ok(())
    }

    fn write_delta(&self, path: &Path) -> Result<()> {
        let mut counts = BTreeMap::<String, [usize; 2]>::new();
        let mut bytes = vec![];
        for (name, row) in &self.rows {
            ensure!(
                name != "Function.eval",
                "unexpected new published definition"
            );
            let library = row["module"]
                .as_str()
                .context("missing module")?
                .split('.')
                .next()
                .unwrap();
            let entry = counts.entry(library.into()).or_default();
            entry[0] += 1;
            entry[1] += usize::from(history::axioms(row)?.is_empty());
            serde_json::to_writer(&mut bytes, row)?;
            bytes.push(b'\n');
        }
        let mut report = self.report.clone();
        let totals = |candidates: &Value, n, clean| {
            json!({
                "candidates": candidates, "selected": n, "accepted": n, "without_axioms": clean,
                "failed":0, "untested":0, "conflicted":0
            })
        };
        for lib in LIBRARIES {
            let [n, clean] = counts.get(lib).copied().unwrap_or_default();
            report["libraries"][lib] =
                totals(&self.report["libraries"][lib]["candidates"], n, clean);
        }
        report["definitions"] = totals(&self.report["definitions"]["candidates"], 0, 0);
        let clean = counts.values().map(|v| v[1]).sum::<usize>();
        report["theorems"] = totals(
            &self.report["theorems"]["candidates"],
            self.rows.len(),
            clean,
        );
        report["rows_sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
        let temp = tempfile::tempdir_in(path.parent().unwrap())?;
        atomic(&temp.path().join("history.ndjson"), &bytes)?;
        atomic(
            &temp.path().join("history.json"),
            &serde_json::to_vec_pretty(&report)?,
        )?;
        fs::rename(temp.path(), path)?;
        Ok(())
    }
}

struct Frozen<'a> {
    pins: &'a Pins,
    published: &'a Groups,
    candidates: &'a Groups,
    tools: Vec<u8>,
    budget: LibraryBudget,
    size: usize,
}

impl Frozen<'_> {
    // Regenerate the plan separately so inspecting a damaged baseline
    // cannot repair it or change a running acceptance job.
    fn plan(&self, history: &Path, run: &Path, fresh: bool) -> Result<Vec<Batch>> {
        let tmp = tempfile::tempdir()?;
        if fresh {
            pin_limits(run, self.budget)?;
        }
        let batches = recheck(
            history,
            tmp.path(),
            self.pins,
            self.published,
            self.candidates,
            self.budget,
            self.size,
        )?;
        batch_list(tmp.path(), &batches)?;
        let check = |file: &str| -> Result<()> {
            let expected = fs::read(tmp.path().join(file))?;
            if fresh {
                let dest = run.join(file);
                fs::create_dir_all(dest.parent().unwrap())?;
                plan_file(&dest, &expected)?;
            } else {
                ensure!(
                    fs::read(run.join(file))? == expected,
                    "changed frozen plan at {file}"
                );
            }
            Ok(())
        };
        check("history.lock")?;
        check("batches.tsv")?;
        for i in 0..batches.len() {
            check(&format!("{i:04}/roots.json"))?;
        }
        if fresh {
            plan_file(&run.join("tools.lock"), &self.tools)?;
        } else {
            ensure!(
                fs::read(run.join("tools.lock"))? == self.tools,
                "changed tools.lock"
            );
        }
        Ok(batches)
    }
}

// A frozen plan is disjoint from every increment. Count only results of
// the pinned run, never the older observations used to schedule it.
#[derive(Default, serde::Serialize)]
struct Totals {
    candidates: usize,
    selected: usize,
    accepted: usize,
    failed: usize,
    untested: usize,
    without_axioms: usize,
}

impl Totals {
    fn record(&mut self, status: usize, clean: bool) {
        self.selected += 1;
        self.without_axioms += usize::from(clean);
        match status {
            0 => self.accepted += 1,
            1 => self.failed += 1,
            _ => self.untested += 1,
        }
    }
}

#[derive(Default, serde::Serialize)]
struct Combined {
    theorems: Totals,
    definitions: Totals,
    libraries: BTreeMap<String, Totals>,
}

impl Combined {
    fn new(candidates: &Groups, published: &Groups) -> Self {
        let mut result = Self::default();
        for (module, names) in candidates {
            let library = module.split('.').next().unwrap();
            result
                .libraries
                .entry(library.into())
                .or_default()
                .candidates += names.len();
            result.theorems.candidates += names.len();
        }
        result.definitions.candidates = usize::from(
            published
                .values()
                .flatten()
                .any(|name| name == "Function.eval"),
        );
        result
    }

    fn record(&mut self, name: &str, module: &str, status: usize, clean: bool) -> Result<()> {
        if name == "Function.eval" {
            self.definitions.record(status, clean);
        } else {
            self.theorems.record(status, clean);
            let library = module.split('.').next().unwrap();
            self.libraries
                .get_mut(library)
                .context("unknown library")?
                .record(status, clean);
        }
        Ok(())
    }

    fn batch(&mut self, path: &Path, batch: &Batch) -> Result<()> {
        let mut count = |name: &str, module: &str, status, row: &Value| -> Result<()> {
            ensure!(
                row.is_null() || row["module"] == module,
                "unexpected module for {name}"
            );
            self.record(
                name,
                module,
                status,
                status == 0 && history::axioms(row)?.is_empty(),
            )
        };
        if path.join("summary.json").try_exists()? {
            visit_rows(path, &batch.plan, &summary(path, batch, true)?, count)?;
        } else {
            for (name, module) in batch.plan.entries() {
                count(name, module, 2, &Value::Null)?;
            }
        }
        Ok(())
    }
}

pub(crate) fn extend(
    config: &Path,
    catalog: &Path,
    latest: &Path,
    base: &Path,
    run: &Path,
    out: &Path,
    size: usize,
    opts: &[String],
) -> Result<()> {
    let (options, mode) = plan_options(opts, true)?;
    ensure!(
        (1000..=2000).contains(&size)
            && options.previous.is_none()
            && options.retry_results.is_none()
            && options.after_batches.is_empty(),
        "expected frozen size and limits"
    );
    let budget = LibraryBudget {
        depth: options.trial_depth.unwrap() + 1,
        ..options.limits
    };
    let (pins, published, candidates) = locked_groups(config, catalog)?;
    let frozen = Frozen {
        pins: &pins,
        published: &published,
        candidates: &candidates,
        tools: fs::read(run.join("tools.lock"))?,
        budget,
        size,
    };
    let accept = Executables::parse(config, catalog, mode, &frozen.tools, options.workers)?;
    let mut remaining = Selection::open(latest, &pins)?;
    let original = Selection::open(base, &pins)?;
    let batches = frozen.plan(base, run, false)?;
    remaining.subtract(&original)?;
    drop(original);
    fs::create_dir_all(out)?;
    plan_file(&out.join("base.lock"), &fs::read(run.join("history.lock"))?)?;
    plan_file(&out.join("tools.lock"), &frozen.tools)?;
    let mut combined = Combined::new(&candidates, &published);
    for (i, batch) in batches.iter().enumerate() {
        combined.batch(&run.join(format!("{i:04}")), batch)?;
    }
    drop(batches);
    let mut parts = fs::read_dir(out)?
        .map(|e| Ok(e?.file_name().to_string_lossy().into_owned()))
        .collect::<Result<Vec<String>>>()?;
    parts.retain(|name| name.starts_with("delta-"));
    parts.sort_unstable();
    let mut failed = 0;
    for i in 0..=parts.len() {
        let id = format!("delta-{i:06}");
        let delta = out.join(&id);
        let fresh = i == parts.len();
        if fresh {
            if remaining.rows.is_empty() {
                break;
            }
            println!("{} new roots in {id}", remaining.rows.len());
            remaining.write_delta(&delta)?;
        } else {
            ensure!(parts[i] == id, "missing or unexpected increment {id}");
            remaining.subtract(&Selection::open(&delta, &pins)?)?;
        }
        failed += retry::increment(&frozen, accept.as_ref(), &delta, &mut combined)?;
    }
    let mut summary = json!(combined);
    summary["budget"] = json!(budget);
    summary["delta_failed_or_untested"] = json!(failed);
    let total = combined.theorems;
    atomic(
        &out.join("combined.json"),
        &serde_json::to_vec_pretty(&summary)?,
    )?;
    println!(
        "{} selected theorems, {}/{} passed, {} failed, {} untested",
        total.selected, total.accepted, total.candidates, total.failed, total.untested
    );
    ensure!(
        accept.is_none() || failed == 0,
        "{failed} increment roots failed or untested"
    );
    Ok(())
}

// A lock may be inspected to validate a read-only report. Only explicit
// CLI limits are ever passed to a new acceptance process.
fn read_budget(value: &Value) -> Result<LibraryBudget> {
    let number = |key: &str| {
        value[key]
            .as_u64()
            .context("missing budget limit")
            .map(|v| v as usize)
    };
    let b = LibraryBudget {
        depth: number("depth")?,
        local_frames: number("local_frames")?,
        local_terms: number("local_terms")?,
        expansion: number("expansion")?,
        arena_bytes: number("arena_bytes")?,
        ..Default::default()
    };
    b.validate()?;
    ensure!(json!(b) == *value, "unsupported historical limits");
    Ok(b)
}

pub(in crate::batches) fn fixed_batches(
    config: &Path,
    catalog: &Path,
    base: &Path,
    run: &Path,
) -> Result<Vec<Batch>> {
    let (pins, published, candidates) = locked_groups(config, catalog)?;
    let lock: Value = serde_json::from_reader(File::open(run.join("history.lock"))?)?;
    let size = lock["size"].as_u64().context("missing batch size")? as usize;
    ensure!(
        (1000..=2000).contains(&size),
        "invalid historical batch size"
    );
    let frozen = Frozen {
        pins: &pins,
        published: &published,
        candidates: &candidates,
        tools: fs::read(run.join("tools.lock"))?,
        budget: read_budget(&lock["budget"])?,
        size,
    };
    frozen.plan(base, run, false)
}
