//! Candidate lists grant no kernel authority. Surveys only determine the
//! order and size of experiments. Recheck the locked input for every batch.
use super::{LibraryBudget, RootManifest, survey::Outcome};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::Command;

mod accept;
pub(super) use accept::{assemble_unified, verify_unified};
mod coverage;
pub(super) use coverage::{extend, history, review, save};
const DEV_ARENA: usize = 20 << 30;
const LIBRARIES: [&str; 3] = ["Init", "Std", "Mathlib"];
const ORIGINS: &str = "origins.ndjson";

struct Pins {
    source: Value,
    hashes: HashMap<String, String>,
}

impl Pins {
    fn open(config: &Path) -> Result<Self> {
        let source: Value = serde_json::from_reader(File::open(config.join("source.lock"))?)?;
        let hashes: HashMap<String, String> =
            serde_json::from_reader(File::open(config.join("candidates.lock"))?)?;
        ensure!(
            source["version"] == 1
                && source["source_sha256"]
                    .as_str()
                    .is_some_and(|s| Some(s) == hashes.get("source_sha256").map(String::as_str)),
            "candidate catalog targets a different export"
        );
        Ok(Self { source, hashes })
    }

    fn verify(&self, file: &str, data: &[u8]) -> Result<()> {
        ensure!(
            self.hashes.get(file) == Some(&format!("{:x}", Sha256::digest(data))),
            "candidate digest mismatch for {file}"
        );
        Ok(())
    }
}

/// Run under the pinned Lake environment. All three views must use the
/// same umbrella module: generated names can have several defining modules.
pub(super) fn extract(config: &Path, project: &Path, out: &Path) -> Result<()> {
    let pins = Pins::open(config)?;
    let command = |tool: &str, args: &[&str]| -> Result<Vec<u8>> {
        let result = Command::new(tool)
            .current_dir(project)
            .args(args)
            .output()?;
        ensure!(
            result.status.success(),
            "{tool} {args:?}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        Ok(result.stdout)
    };
    for (field, args) in [
        ("mathlib_revision", ["rev-parse", "HEAD"]),
        (
            "lake_manifest_git_blob",
            ["hash-object", "lake-manifest.json"],
        ),
    ] {
        ensure!(
            pins.source[field] == String::from_utf8(command("git", &args)?)?.trim(),
            "wrong {field}"
        );
    }
    ensure!(
        pins.source["toolchain"]["lean"]["githash"]
            == String::from_utf8(command("lean", &["--githash"])?)?.trim(),
        "wrong Lean toolchain"
    );
    let mut lean = tempfile::Builder::new().suffix(".lean").tempfile()?;
    lean.write_all(include_bytes!("../Origins.lean"))?;
    let script = lean.path().to_str().context("invalid Lean script path")?;
    let mut files = vec![];
    for lib in LIBRARIES {
        let bytes = command(
            "lean",
            &["--run", script, "--public", "Mathlib", lib, "--theorems"],
        )?;
        let name = format!("{lib}-candidates.json");
        pins.verify(&name, &bytes)?;
        files.push((name, bytes));
    }
    let bytes = command("lean", &["--run", script, "Mathlib", "--all"])?;
    let mut rows = bytes.split_inclusive(|c| *c == b'\n').collect::<Vec<_>>();
    rows.sort_unstable();
    let origins = rows.concat();
    pins.verify(ORIGINS, &origins)?;
    fs::create_dir_all(out)?;
    fs::write(out.join(ORIGINS), origins)?;
    for (name, data) in files {
        fs::write(out.join(name), data)?;
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Group {
    module: String,
    names: Vec<Vec<String>>,
}

type Groups = BTreeMap<String, Vec<String>>;

// A retry is a separate plan. This file may nominate work, never supply
// a budget, an axiom set or a successful check to the new run.
fn retry_roots(reader: impl BufRead) -> Result<HashMap<String, String>> {
    #[derive(Deserialize)]
    struct Row {
        name: String,
        module: String,
        status: String,
    }
    let mut seen = HashSet::new();
    let mut roots = HashMap::new();
    for line in reader.lines() {
        let row: Row = serde_json::from_str(&line?)?;
        ensure!(
            seen.insert(row.name.clone()),
            "duplicate result for {}",
            row.name
        );
        match row.status.as_str() {
            "accepted" => (),
            "failed" | "untested" => {
                roots.insert(row.name, row.module);
            }
            _ => anyhow::bail!("unknown status for {}", row.name),
        }
    }
    ensure!(!roots.is_empty(), "no failed or untested roots to retry");
    Ok(roots)
}

fn groups(dir: &Path, pins: Option<&Pins>) -> Result<Groups> {
    let mut seen = HashSet::new();
    let mut result = Groups::new();
    for lib in LIBRARIES {
        let file = if pins.is_some() {
            format!("{lib}-candidates.json")
        } else {
            format!("{lib}.json")
        };
        let data = fs::read(dir.join(&file))?;
        if let Some(lock) = pins {
            lock.verify(&file, &data)?;
        }
        for row in serde_json::from_slice::<Vec<Group>>(&data)? {
            let module = row.module;
            ensure!(
                module.split('.').next() == Some(lib) && !row.names.is_empty(),
                "invalid {lib} module {module}"
            );
            let mut names = vec![];
            for parts in row.names {
                ensure!(
                    !parts.is_empty()
                        && parts[0] != "_private"
                        && parts.iter().all(|p| !p.is_empty()
                            && !p.contains('.')
                            && p.parse::<u64>().is_err()),
                    "unsupported root {parts:?}"
                );
                let name = parts.join(".");
                ensure!(seen.insert(name.clone()), "duplicate public name {name}");
                names.push(name);
            }
            names.sort_unstable();
            ensure!(
                result.insert(module.clone(), names).is_none(),
                "duplicate module {module}"
            );
        }
    }
    Ok(result)
}

#[derive(PartialEq, Eq)]
enum Status {
    Clean,
    Compatible,
    Failed,
    Untested,
}

struct Observations {
    depth: usize,
    rows: HashMap<String, (u64, Status)>,
}

impl Observations {
    fn same_roots(&self, other: &Self) -> bool {
        self.rows.len() == other.rows.len()
            && self
                .rows
                .iter()
                .all(|(name, (id, _))| other.rows.get(name).is_some_and(|(other, _)| other == id))
    }
}

fn observations(file: &str) -> Result<Observations> {
    let mut lines = BufReader::new(File::open(file)?).lines();
    let mut rows = HashMap::new();
    let mut last = 0;
    let (mut compatible, mut depth) = (false, 0);
    let mut count = None;
    let mut observed = 0;
    while let Some(line) = lines.next().transpose()? {
        if let Some(s) = line.strip_prefix("policy ") {
            compatible = serde_json::from_str::<Value>(s)?["name"] == "Lean Compatible";
        } else if let Some(s) = line.strip_prefix("budget ") {
            depth = serde_json::from_str::<Value>(s)?["depth"]
                .as_u64()
                .context("missing depth")? as usize;
        } else if let Some(s) = line.strip_prefix("pending import ") {
            count = s
                .split(" declarations, ")
                .nth(1)
                .and_then(|s| s.split_once(' '))
                .and_then(|(n, _)| n.parse::<usize>().ok());
        } else if let Some(s) = line.strip_prefix("outcome ") {
            let (at, name, issue): Outcome = serde_json::from_str(s)?;
            let used = lines.next().context("missing axiom report")??;
            let axioms = super::survey::parse_used(&used, at, issue.is_none())?;
            ensure!(at > last, "unordered outcome at {at}");
            last = at;
            observed += 1;
            let status = match axioms {
                Some(a) if a.is_empty() => Status::Clean,
                Some(_) => Status::Compatible,
                None if issue.unwrap().2 == "untested" => Status::Untested,
                None => Status::Failed,
            };
            // Only v1 string paths can be candidates. Display names alone
            // cannot disambiguate quoted segments and numeric components.
            if !name.contains(['«', '»']) && !name.starts_with("_private.") {
                ensure!(
                    rows.insert(name.clone(), (at, status)).is_none(),
                    "ambiguous survey name {name}"
                );
            }
        }
    }
    ensure!(
        compatible
            && (1..=LibraryBudget::MAX_DEPTH).contains(&depth)
            && last > 0
            && count == Some(observed),
        "expected complete Lean Compatible --outcomes in {file}"
    );
    Ok(Observations { depth, rows })
}

// A focused --compat run has neither export line numbers nor a 31-level
// control. Keep it separate from full surveys and never infer a clean phase.
fn trials(reader: impl BufRead, depth: usize) -> Result<HashMap<String, Status>> {
    let mut rows = HashMap::new();
    for row in super::survey::trial_rows(reader, &mut vec![]) {
        let row = row?;
        let status = if row.untested {
            Status::Untested
        } else if row.error.is_none() {
            ensure!(
                row.depth <= depth,
                "trial exceeds requested depth for {}",
                row.root
            );
            Status::Compatible
        } else {
            Status::Failed
        };
        rows.insert(row.root, status);
    }
    ensure!(!rows.is_empty(), "empty trial report");
    Ok(rows)
}

fn split(groups: Groups, size: usize) -> Vec<Groups> {
    let mut batches = vec![];
    let mut current = Groups::new();
    let mut count = 0;
    for (module, names) in groups {
        if count > 0 && count + names.len() > size {
            batches.push(std::mem::take(&mut current));
            count = 0;
        }
        count += names.len();
        current.insert(module, names);
    }
    if count > 0 {
        batches.push(current);
    }
    batches
}

struct Batch {
    plan: RootManifest,
    label: &'static str,
    budget: LibraryBudget,
}

impl Pins {
    fn manifest_header(&self) -> Value {
        json!({
            "version":1,"toolchain":self.source["toolchain"], "source_sha256":self.source["source_sha256"],
            "origins_sha256":self.hashes[ORIGINS]
        })
    }

    fn batch(
        &self,
        groups: Groups,
        label: &'static str,
        budget: LibraryBudget,
        dir: &Path,
    ) -> Result<Batch> {
        let mut roots = vec![];
        for (module, names) in groups {
            for name in names {
                roots.push(json!({"name":name.split('.').collect::<Vec<_>>(), "module":module, "public":true}));
            }
        }
        let mut document = self.manifest_header();
        document["roots"] = Value::Array(roots);
        let bytes = serde_json::to_vec_pretty(&document)?;
        let plan = RootManifest::parse(&bytes)?;
        fs::create_dir_all(dir)?;
        let manifest = dir.join("roots.json");
        plan_file(&manifest, &bytes)?;
        Ok(Batch {
            plan,
            label,
            budget,
        })
    }
}

fn locked_groups(config: &Path, catalog: &Path) -> Result<(Pins, Groups, Groups)> {
    let pins = Pins::open(config)?;
    pins.verify(ORIGINS, &fs::read(catalog.join(ORIGINS))?)?;
    let published = groups(&config.join("public"), None)?;
    let candidates = groups(catalog, Some(&pins))?;
    for (module, names) in &published {
        for name in names {
            if name != "Function.eval" {
                ensure!(
                    candidates
                        .get(module)
                        .is_some_and(|v| v.binary_search(name).is_ok()),
                    "published theorem missing from public view: {module} {name}"
                );
            }
        }
    }
    Ok((pins, published, candidates))
}

fn plan(
    config: &Path,
    catalog: &Path,
    low: &str,
    high: &str,
    out: &Path,
    size: usize,
    options: &PlanOptions<'_>,
) -> Result<Vec<Batch>> {
    // Replaying the exhausted suffix at the original batch size can
    // exhaust the next ledger in turn. Keep whole modules and the same
    // verification limits, but allow a smaller target for retries.
    let min_size = if options.retry_results.is_some() {
        1
    } else {
        1000
    };
    ensure!(
        (min_size..=2000).contains(&size),
        "expected batch size between {min_size} and 2000"
    );
    let (pins, published, candidates) = locked_groups(config, catalog)?;
    if low == "--history" {
        ensure!(
            options.previous.is_none()
                && options.after_batches.is_empty()
                && options.retry_results.is_none(),
            "history recheck uses the complete historical selection"
        );
        let budget = LibraryBudget {
            depth: options.trial_depth.context("missing history depth")? + 1,
            ..options.limits
        };
        let batches = coverage::recheck(
            Path::new(high),
            out,
            &pins,
            &published,
            &candidates,
            budget,
            size,
        )?;
        batch_list(out, &batches)?;
        println!("history batches: {}", batches.len());
        return Ok(batches);
    }
    let previous = options.previous.map(observations).transpose()?;
    let accepted = coverage::prior_roots(&options.after_batches, &pins, &candidates)?;
    let (depth, shallow, selected) = if let Some(depth) = options.trial_depth {
        (
            depth,
            None,
            trials(BufReader::new(File::open(high)?), depth)?,
        )
    } else {
        let shallow = observations(low)?;
        let deep = observations(high)?;
        ensure!(
            shallow.depth == 31 && (31..LibraryBudget::MAX_DEPTH).contains(&deep.depth),
            "expected 31 and a depth leaving one alias level"
        );
        ensure!(shallow.same_roots(&deep), "survey inputs do not match");
        if let Some(old) = &previous {
            ensure!(old.same_roots(&deep), "previous survey inputs do not match");
        }
        let selected = deep
            .rows
            .into_iter()
            .map(|(name, (_, status))| (name, status))
            .collect();
        (deep.depth, Some(shallow), selected)
    };
    let mut retry = options
        .retry_results
        .map(|path| retry_roots(BufReader::new(File::open(path)?)))
        .transpose()?;
    let mut phases = [Groups::new(), Groups::new(), Groups::new(), Groups::new()];
    fs::create_dir_all(out)?;
    let mut table = Vec::new();
    writeln!(
        table,
        "module\tvisible\tchecked{depth}\tpublished_theorems\tnew_clean31\tnew_other{depth}\tfailed{depth}\tuntested{depth}\tmissing\tpreviously_checked"
    )?;
    for (module, names) in candidates {
        let mut counts = [0usize; 9];
        let base = if module.starts_with("Mathlib.") { 2 } else { 0 };
        for name in names {
            counts[0] += 1;
            let old = published
                .get(&module)
                .is_some_and(|v| v.binary_search(&name).is_ok());
            counts[2] += usize::from(old);
            match selected.get(&name) {
                None => counts[7] += 1,
                Some(Status::Untested) => counts[6] += 1,
                Some(Status::Failed) => counts[5] += 1,
                Some(_) => {
                    counts[1] += 1;
                    if !old {
                        if let Some(old) = &previous {
                            let (_, status) = old
                                .rows
                                .get(&name)
                                .with_context(|| format!("previous survey missing {name}"))?;
                            if matches!(status, Status::Clean | Status::Compatible) {
                                counts[8] += 1;
                                continue;
                            }
                        }
                        if accepted.contains(&name) {
                            counts[8] += 1;
                            continue;
                        }
                        if let Some(selected) = &mut retry {
                            let Some(source) = selected.remove(&name) else {
                                continue;
                            };
                            ensure!(source == module, "retry module mismatch for {name}");
                        }
                        let clean = shallow
                            .as_ref()
                            .is_some_and(|s| s.rows[&name].1 == Status::Clean);
                        let phase = usize::from(!clean);
                        counts[3 + phase] += 1;
                        phases[base + phase]
                            .entry(module.clone())
                            .or_default()
                            .push(name);
                    }
                }
            }
        }
        writeln!(
            table,
            "{module}\t{}",
            counts.map(|n| n.to_string()).join("\t")
        )?;
    }
    let budget = |depth| LibraryBudget {
        depth,
        ..options.limits
    };
    let mut batches = vec![];
    if let Some(remaining) = retry {
        ensure!(
            remaining.is_empty(),
            "{} retry roots outside new candidates",
            remaining.len()
        );
    } else if options.trial_depth.is_none() {
        batches.push(pins.batch(published, "published", budget(48), &out.join("0000"))?);
    }
    for (phase, (label, depth)) in phases.into_iter().zip([
        ("base-clean", 32),
        ("base-other", depth + 1),
        ("mathlib-clean", 32),
        ("mathlib-other", depth + 1),
    ]) {
        for batch in split(phase, size) {
            batches.push(pins.batch(
                batch,
                label,
                budget(depth),
                &out.join(format!("{:04}", batches.len())),
            )?);
        }
    }
    batch_list(out, &batches)?;
    plan_file(&out.join("modules.tsv"), &table)?;
    if options.trial_depth.is_some() {
        println!("targeted batches: {}", batches.len());
    } else if options.retry_results.is_some() {
        println!("retry batches: {}", batches.len());
    } else {
        println!("{} batches including published entries", batches.len());
    }
    Ok(batches)
}

fn batch_list(out: &Path, batches: &[Batch]) -> Result<()> {
    let mut list = Vec::new();
    writeln!(list, "batch\tgroup\tdepth\troots")?;
    for (i, batch) in batches.iter().enumerate() {
        writeln!(
            list,
            "{i:04}\t{}\t{}\t{}",
            batch.label,
            batch.budget.depth,
            batch.plan.entries().count()
        )?;
    }
    plan_file(&out.join("batches.tsv"), &list)
}

fn tool_lock(tool: &Path, airr: &Path) -> Result<Vec<u8>> {
    let digest = |file: &Path| -> Result<String> {
        let mut h = Sha256::new();
        std::io::copy(&mut File::open(file)?, &mut h)?;
        Ok(format!("{:x}", h.finalize()))
    };
    let tools = json!({"airr":digest(airr)?,"airr-proof-ir":digest(tool)?});
    Ok(serde_json::to_vec(&tools)?)
}

fn pin_tools(out: &Path, airr: &Path) -> Result<()> {
    plan_file(
        &out.join("tools.lock"),
        &tool_lock(&std::env::current_exe()?, airr)?,
    )
}

// An existing run is immutable. A typo in the size or a different
// --after report must not replace a completed batch or its results.
fn plan_file(path: &Path, bytes: &[u8]) -> Result<()> {
    if path.try_exists()? {
        ensure!(
            fs::read(path)? == bytes,
            "plan mismatch at {}, use a different output directory",
            path.display()
        );
    } else {
        let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
        tmp.write_all(bytes)?;
        tmp.persist_noclobber(path)?;
    }
    Ok(())
}

fn atomic(path: &Path, data: &[u8]) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    tmp.write_all(data)?;
    tmp.persist(path)?;
    Ok(())
}

// The summary is the completion marker. An interrupted or failed attempt
// must not inherit the previous attempt's acceptance counts.
fn invalidate(dir: &Path) -> Result<()> {
    let summary = dir.join("summary.json");
    if summary.try_exists()? {
        fs::remove_file(summary)?;
    }
    Ok(())
}

// Survey logs and manifests can select work, never raise the caller's limits.
#[derive(Default)]
struct PlanOptions<'a> {
    previous: Option<&'a str>,
    after_batches: Vec<&'a Path>,
    retry_results: Option<&'a str>,
    trial_depth: Option<usize>,
    workers: Option<usize>,
    limits: LibraryBudget,
}

fn plan_options(mut opts: &[String], focused: bool) -> Result<(PlanOptions<'_>, &[String])> {
    let mut options = PlanOptions::default();
    options.limits.arena_bytes = DEV_ARENA;
    let mut seen = HashSet::new();
    while let Some(flag) = opts.first() {
        if matches!(flag.as_str(), "--accept" | "--coverage") {
            break;
        }
        ensure!(
            flag == "--after-batch" || seen.insert(flag),
            "duplicate {flag}"
        );
        let value = opts
            .get(1)
            .with_context(|| format!("missing {flag} value"))?;
        match flag.as_str() {
            "--after" => options.previous = Some(value),
            "--after-batch" => options.after_batches.push(Path::new(value)),
            "--retry-results" => options.retry_results = Some(value),
            "--batch-workers" => {
                let workers = value.parse::<usize>()?;
                ensure!(workers > 0, "expected positive --batch-workers");
                options.workers = Some(workers);
            }
            "--arena-bytes" => {
                let bytes = value.parse::<usize>()?;
                ensure!((1..=DEV_ARENA).contains(&bytes), "invalid batch arena size");
                options.limits.arena_bytes = bytes;
            }
            "--depth" if focused => {
                let depth = value.parse::<usize>()?;
                ensure!(
                    (1..LibraryBudget::MAX_DEPTH).contains(&depth),
                    "trial depth must be positive and leave one level for aliases"
                );
                options.trial_depth = Some(depth);
            }
            "--depth" => anyhow::bail!("batch depth comes from the survey"),
            _ => options.limits.set_local(flag, value)?,
        }
        opts = &opts[2..];
    }
    ensure!(
        !focused || options.trial_depth.is_some(),
        "--trials or --history requires --depth"
    );
    ensure!(
        options.workers.is_none() || opts.first().is_some_and(|s| s == "--accept"),
        "--batch-workers requires --accept"
    );
    Ok((options, opts))
}

fn local_args(b: LibraryBudget) -> [String; 6] {
    [
        "--local-frames".into(),
        b.local_frames.to_string(),
        "--local-terms".into(),
        b.local_terms.to_string(),
        "--expansion".into(),
        b.expansion.to_string(),
    ]
}

// Old plans predate explicit limits. Only reopen them with the defaults.
fn pin_limits(out: &Path, limits: LibraryBudget) -> Result<()> {
    let path = out.join("limits.json");
    // Preserve the on-disk encoding of the original 20 GiB plans.
    let mut args = local_args(limits).to_vec();
    if limits.arena_bytes != DEV_ARENA {
        args.extend(["--arena-bytes".into(), limits.arena_bytes.to_string()]);
    }
    if !path.try_exists()? && out.join("batches.tsv").try_exists()? {
        ensure!(
            args == local_args(Default::default()),
            "plan uses default limits, use a different output directory"
        );
        return Ok(());
    }
    fs::create_dir_all(out)?;
    plan_file(&path, &serde_json::to_vec(&args)?)
}

fn scan(source: &str, depth: usize, out: &Path, limits: LibraryBudget) -> Result<()> {
    let run = |gaps: Option<&Path>| -> Result<tempfile::NamedTempFile> {
        let log = tempfile::NamedTempFile::new_in(out)?;
        let mut cmd = Command::new(std::env::current_exe()?);
        cmd.args([
            "--survey",
            source,
            "--library",
            "--lean-compatible",
            "--outcomes",
            "--depth",
            &depth.to_string(),
            "--arena-bytes",
            &limits.arena_bytes.to_string(),
        ]);
        cmd.args(local_args(limits));
        if let Some(previous) = gaps {
            cmd.args(["--batch-roots", "1000", "--fill-gaps"])
                .arg(previous);
        } else {
            cmd.arg("--blockers");
            if depth > 48 {
                cmd.args(["--batch-roots", if depth > 64 { "9000" } else { "67000" }]);
            }
        }
        let status = cmd.stdout(log.reopen()?).status()?;
        ensure!(status.success(), "depth {depth} survey failed");
        Ok(log)
    };
    println!("scanning depth {depth}");
    let mut log = run(None)?;
    let summary = BufReader::new(log.reopen()?)
        .lines()
        .find_map(|line| match line {
            Ok(s) if s.starts_with("kernel ") => Some(Ok(s)),
            Err(e) => Some(Err(e)),
            _ => None,
        })
        .context("missing survey summary")??;
    if !summary.ends_with(", 0 untested") {
        let original = out.join(format!("{depth}-incomplete.log"));
        log.persist(&original)?;
        println!("filling depth {depth} survey gaps in independent batches");
        log = run(Some(&original))?;
    }
    log.persist(out.join(format!("{depth}.log")))?;
    Ok(())
}

pub(super) fn run(
    config: &Path,
    catalog: &Path,
    low: &str,
    high: &str,
    out: &Path,
    size: usize,
    opts: &[String],
) -> Result<()> {
    let (options, opts) = plan_options(opts, matches!(low, "--trials" | "--history"))?;
    let low_path;
    let high_path;
    let (low, high) = if low == "--scan" {
        let [flag, source, _, ..] = opts else {
            anyhow::bail!("--scan requires --accept SOURCE AIRR");
        };
        let depth = high.parse::<usize>()?;
        ensure!(
            flag == "--accept"
                && (31..LibraryBudget::MAX_DEPTH).contains(&depth)
                && (1000..=2000).contains(&size),
            "expected --accept, depth 31..{} and size 1000..2000",
            LibraryBudget::MAX_DEPTH - 1
        );
        let pins = Pins::open(config)?;
        let mut digest = Sha256::new();
        std::io::copy(&mut File::open(source)?, &mut digest)?;
        ensure!(
            pins.source["source_sha256"] == format!("{:x}", digest.finalize()),
            "source digest mismatch"
        );
        pin_limits(out, options.limits)?;
        scan(source, 31, out, options.limits)?;
        if depth != 31 {
            scan(source, depth, out, options.limits)?;
        }
        low_path = out.join("31.log");
        high_path = out.join(format!("{depth}.log"));
        (
            low_path.to_str().context("invalid output path")?,
            high_path.to_str().context("invalid output path")?,
        )
    } else {
        pin_limits(out, options.limits)?;
        (low, high)
    };
    let batches = plan(config, catalog, low, high, out, size, &options)?;
    match opts {
        [] => Ok(()),
        [flag, args @ ..] if flag == "--coverage" => {
            coverage::report(out, &batches, args)?;
            if low == "--history" && args.is_empty() {
                coverage::compare(Path::new(high), out, &batches)?;
            }
            Ok(())
        }
        [flag, source, airr, rest @ ..] if flag == "--accept" && rest.len() <= 1 => {
            if batches.is_empty() && rest.is_empty() {
                return coverage::report(out, &batches, &[]);
            }
            let airr = Path::new(airr).canonicalize()?;
            ensure!(airr.is_file(), "expected an AirR executable");
            let resume = matches!(rest, [flag] if flag == "resume");
            ensure!(!resume || low == "--history", "resume requires --history");
            if low == "--history" {
                if !out.join("tools.lock").try_exists()? {
                    for i in 0..batches.len() {
                        ensure!(
                            !out.join(format!("{i:04}/summary.json")).try_exists()?,
                            "missing tools.lock for completed history batches"
                        );
                    }
                }
                pin_tools(out, &airr)?;
            }
            let mut prior_failures = 0;
            let ids = if resume {
                let (missing, failed) = coverage::resume(out, &batches);
                prior_failures = failed;
                println!(
                    "{} incomplete batches, {failed} prior failures or untested roots",
                    missing.len()
                );
                missing
            } else if matches!(rest, [flag] if flag == "pending") {
                let pending = coverage::pending(out, &batches);
                println!(
                    "{} batches pending, prior results are for scheduling only",
                    pending.len()
                );
                pending
            } else if let [ids] = rest {
                ids.split(',')
                    .map(str::parse)
                    .collect::<std::result::Result<Vec<usize>, _>>()?
            } else {
                (0..batches.len()).collect()
            };
            if ids.is_empty() {
                coverage::report(out, &batches, &[])?;
                ensure!(
                    prior_failures == 0,
                    "{prior_failures} roots failed or untested"
                );
                return Ok(());
            }
            ensure!(
                ids.iter().all(|i| *i < batches.len())
                    && ids.iter().collect::<HashSet<_>>().len() == ids.len(),
                "duplicate or unknown batch"
            );
            for i in &ids {
                invalidate(&out.join(format!("{i:04}")))?;
            }
            let start = std::time::Instant::now();
            let plans = ids.iter().map(|&i| &batches[i].plan).collect::<Vec<_>>();
            RootManifest::with_session(&plans, source.as_ref(), &catalog.join(ORIGINS), |session| {
                println!("loaded source and graph in {:?}", start.elapsed());
                let workers = crate::parallel::Acceptance::new(
                    options.workers.unwrap_or(1).min(ids.len()),
                    options.limits.arena_bytes,
                );
                println!(
                    "accepting with {} batch workers, up to {} replay workers per batch",
                    workers.batches, workers.replays
                );
                let failed =
                    prior_failures + accept::run(&batches, &ids, session, out, &airr, workers);
                coverage::report(out, &batches, &[])?;
                ensure!(failed == 0, "{failed} roots failed or untested");
                Ok(())
            })
        }
        _ => anyhow::bail!("expected --coverage or --accept SOURCE AIRR [BATCHES]"),
    }
}
