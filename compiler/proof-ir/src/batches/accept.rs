//! Offline replay of review packages. Nothing here modifies the public lists.
use super::*;
mod unified;
use crate::parallel::Acceptance;
use crate::selection::Totals;
use airr_proof_ir::{
    AxiomPolicy, Bundle, BundleSession, Expr, Kind, LibraryBudget, LoadLimits, Node, Pending,
};
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
pub(crate) use unified::{assemble_unified, verify_unified};

struct Job<'a> {
    name: &'a str,
    index: PathBuf,
    expected: &'a Node,
    used: Vec<String>,
    at_depth_limit: bool,
}

impl Job<'_> {
    fn joint(&self) -> bool {
        self.name != "Function.eval" && !self.at_depth_limit
    }
}

fn symbol(name: &str) -> Result<String> {
    let mut parts = vec![];
    for s in name.split('.') {
        ensure!(
            !s.is_empty()
                && s.chars()
                    .all(|c| c.is_alphanumeric() || matches!(c, '_' | '\'' | '?' | '!')),
            "unsupported AirR segment {s:?}"
        );
        parts.push(
            if matches!(s, "true" | "false") || s.contains(['\'', '?', '!']) {
                format!("{s:?}")
            } else {
                s.to_owned()
            },
        );
    }
    Ok(parts.join("::"))
}

fn reports(stderr: &[u8]) -> Result<HashMap<String, Value>> {
    let mut reports = HashMap::new();
    for row in std::str::from_utf8(stderr)?
        .lines()
        .filter_map(|s| s.strip_prefix("axioms "))
    {
        let report: Value = serde_json::from_str(row)?;
        let name = report["root"]
            .as_str()
            .context("missing reported root")?
            .to_owned();
        ensure!(
            reports.insert(name, report).is_none(),
            "duplicate axiom report"
        );
    }
    Ok(reports)
}

// A diagnostic can change the next group of jobs, never their verdicts.
#[derive(Debug)]
struct Exhausted {
    at: usize,
    resource: String,
}

impl std::fmt::Display for Exhausted {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} exhausted at entry {}", self.resource, self.at)
    }
}

fn work_limit(resource: &str) -> bool {
    resource.starts_with("library ")
        || matches!(
            resource,
            "declaration frames" | "declaration terms" | "expansion"
        )
}

fn exhaustion(entries: &[String], rows: &HashMap<String, Value>) -> Option<Exhausted> {
    entries.iter().enumerate().find_map(|(at, name)| {
        let row = rows.get(name)?;
        let limit = &row["limit"];
        let resource = limit["resource"].as_str()?;
        (row["status"] == "rejected"
            && work_limit(resource)
            && limit["used"].as_u64()? > limit["limit"].as_u64()?)
        .then(|| Exhausted {
            at,
            resource: resource.into(),
        })
    })
}

#[derive(Debug)]
enum Failure {
    Reload,
    Revoke,
}

impl std::fmt::Display for Failure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Reload => "package recheck",
            Self::Revoke => "strict replay",
        })
    }
}

fn replay(
    jobs: &[&Job<'_>],
    airr: &Path,
    budget: LibraryBudget,
    pinned: Option<&Path>,
) -> Result<()> {
    let dir = tempfile::tempdir()?;
    let first = &jobs[0].index;
    let library = if jobs.iter().all(|job| job.index == *first) {
        first.as_path()
    } else {
        first.parent().context("missing proof package")?
    };
    let mut source = format!("library(mathlib, path = {library:?})\n");
    let definition = jobs[0].name == "Function.eval";
    let mut entries = vec![];
    if definition {
        ensure!(jobs.len() == 1, "definition requires its own application");
        source.push_str("use mathlib::Function\nproof fn eval_nat(n: Nat, f: fn(Nat) -> Nat)\n    ensures Function::eval(n, f) == f(n)\n{\n    Function::eval_apply(n, f)\n}\n");
        entries.push("eval_nat".to_string());
    } else {
        for (i, job) in jobs.iter().enumerate() {
            let alias = format!("cited{i}");
            source.push_str(&format!("use mathlib::{} as {alias}\n", symbol(job.name)?));
            entries.push(alias);
        }
    }
    fs::write(dir.path().join("use.airr"), source)?;
    let depth = budget.depth.to_string();
    let mut cmd = Command::new(airr);
    cmd.current_dir(dir.path()).env("PATH", "").args([
        "build",
        "use.airr",
        "--offline",
        "--emit=proof-ir",
        "--entry",
        &entries.join(","),
        "--proof-axioms=lean-compatible",
        // Keep offline acceptance reproducible across hosts.
        "--proof-memory=2GiB",
        "--proof-report",
        "-o",
        "out.ndjson",
    ]);
    if !definition {
        cmd.args(["--proof-library", "--depth", &depth])
            .args(local_args(budget));
    }
    let output = cmd.output()?;
    if !output.status.success() {
        let error = anyhow::anyhow!("AirR: {}", String::from_utf8_lossy(&output.stderr));
        if let Ok(rows) = reports(&output.stderr)
            && let Some(stop) = exhaustion(&entries, &rows)
        {
            return Err(error.context(stop));
        }
        return Err(error);
    }
    let emitted = reports(&output.stderr)?;
    let env = Pending::open(dir.path().join("out.ndjson"))?;
    let graph = env.graph();
    let mut fresh = pinned
        .is_none()
        .then(|| env.library_with_policy(budget, AxiomPolicy::LeanCompatible));
    for (at, (entry, job)) in entries.iter().zip(jobs).enumerate() {
        let report = emitted.get(entry).context("missing AirR report")?;
        ensure!(
            report["status"] == "checked" && report["used"] == json!(job.used),
            "AirR report mismatch for {entry}"
        );
        let root = env.find(job.name).context("alias omitted original")?;
        if !definition {
            let alias = env.find(entry).context("missing alias")?;
            ensure!(
                matches!(alias.kind,Kind::Theorem{value,..} if matches!(env.expr(value),Expr::Const(id,_) if *id==root.name)),
                "wrong alias target"
            );
        }
        ensure!(
            job.expected
                .same_content(graph.find(job.name).context("missing dependency")?),
            "alias changed original"
        );
        let Some(fresh) = fresh.as_mut() else {
            // The frozen executable below must recheck the complete group.
            continue;
        };
        let checked = fresh.check_named(entry, true).map_err(|error| {
            if let Some(limit) = fresh.exhausted().or_else(|| fresh.last_limit())
                && work_limit(limit.resource)
                && limit.used > limit.limit
            {
                error.context(Exhausted {
                    at,
                    resource: limit.resource.into(),
                })
            } else {
                error
            }
        })?;
        ensure!(
            checked.axiom_report().used.as_ref() == Some(&job.used),
            "alias changed axiom set"
        );
    }
    drop(fresh);
    drop(graph);
    drop(env);
    let current = std::env::current_exe()?;
    if let Some(tool) = pinned {
        let checked = Command::new(tool)
            .current_dir(dir.path())
            .env("PATH", "")
            .args([
                "--check",
                "out.ndjson",
                "--proof-library",
                "--depth",
                &depth,
                "--proof-axioms=lean-compatible",
                "--proof-report",
            ])
            .args(local_args(budget))
            .args(&entries)
            .output()?;
        let rows = reports(&checked.stderr)?;
        if !checked.status.success() {
            let error = anyhow::anyhow!(
                "frozen alias verification failed: {}",
                String::from_utf8_lossy(&checked.stderr)
            );
            return Err(match exhaustion(&entries, &rows) {
                Some(stop) => error.context(stop),
                None => error,
            });
        }
        ensure!(rows.len() == entries.len(), "unexpected frozen alias count");
        for (entry, job) in entries.iter().zip(jobs) {
            let row = rows.get(entry).context("missing frozen alias")?;
            ensure!(
                row["status"] == "checked" && row["used"] == json!(job.used),
                "changed frozen alias {entry}"
            );
        }
    }
    revoke(
        jobs,
        &entries,
        dir.path(),
        budget,
        pinned.unwrap_or(&current),
    )
    .context(Failure::Revoke)
}

fn revoke(
    jobs: &[&Job<'_>],
    entries: &[String],
    dir: &Path,
    budget: LibraryBudget,
    tool: &Path,
) -> Result<()> {
    let depth = budget.depth.to_string();
    // A strict rejection only counts for an observed axiom. Neither a
    // crash nor exhaustion of a checker's ledger is an expected rejection.
    let strict = Command::new(tool)
        .current_dir(dir)
        .env("PATH", "")
        .args([
            "--check",
            "out.ndjson",
            "--proof-library",
            "--depth",
            &depth,
            "--proof-axioms=airr-strict",
            "--proof-report",
        ])
        .args(local_args(budget))
        .args(entries)
        .output()?;
    let expected = i32::from(jobs.iter().any(|j| !j.used.is_empty()));
    let revoked = reports(&strict.stderr)?;
    if let Some(stop) = exhaustion(entries, &revoked) {
        return Err(
            anyhow::anyhow!("strict replay: {}", String::from_utf8_lossy(&strict.stderr))
                .context(stop),
        );
    }
    ensure!(
        strict.status.code() == Some(expected) && revoked.len() == jobs.len(),
        "unexpected strict exit or report count"
    );
    for (entry, job) in entries.iter().zip(jobs) {
        let row = revoked.get(entry).context("missing strict report")?;
        let ok = if job.used.is_empty() {
            row["status"] == "checked" && row["used"] == json!([])
        } else {
            row["status"] == "rejected"
                && row["limit"].is_null()
                && job.used.iter().any(|s| row["blocker"] == *s)
                && String::from_utf8_lossy(&strict.stderr)
                    .lines()
                    .any(|s| s.contains(&format!(": {entry}: ")) && s.contains("axiom forbidden"))
        };
        ensure!(ok, "unexpected strict result for {entry}: {row}");
    }
    Ok(())
}

// No output of a failed joint attempt is accepted. Recheck the prefix
// independently, and give the exhausted root and untouched suffix a fresh
// ledger. If the first job hits the limit, check singletons until the
// first success. Then group the untouched tail again.
fn isolate<T>(
    group: &[T],
    attempt: &mut impl FnMut(&[T]) -> Result<()>,
    record: &mut impl FnMut(&[T], &anyhow::Error, Option<&Exhausted>),
    finish: &mut impl FnMut(&T, Result<()>),
) {
    let Err(error) = attempt(group) else {
        for job in group {
            finish(job, Ok(()));
        }
        return;
    };
    if group.len() == 1 {
        finish(&group[0], Err(error));
        return;
    }
    let stop = error
        .downcast_ref::<Exhausted>()
        .filter(|s| s.at < group.len());
    record(group, &error, stop);
    let cut = stop.map_or(group.len() / 2, |s| s.at);
    if cut == 0 {
        for (i, job) in group.iter().enumerate() {
            let result = attempt(std::slice::from_ref(job));
            let passed = result.is_ok();
            finish(job, result);
            if passed && i + 1 < group.len() {
                isolate(&group[i + 1..], attempt, record, finish);
                break;
            }
        }
        return;
    }
    let (left, right) = group.split_at(cut);
    isolate(left, attempt, record, finish);
    isolate(right, attempt, record, finish);
}

// Each output directory belongs to just one worker. The scheduler has
// already rejected duplicate IDs and invalidated old completion markers.
pub(super) fn run(
    batches: &[Batch],
    ids: &[usize],
    session: &BundleSession<'_>,
    out: &Path,
    airr: &Path,
    workers: Acceptance,
) -> usize {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut results = Vec::new();
        loop {
            let pos = next.fetch_add(1, Ordering::Relaxed);
            let Some(&i) = ids.get(pos) else { break };
            let dir = out.join(format!("{i:04}"));
            results.push((pos, check(&batches[i], session, &dir, airr, &workers)));
        }
        results
    };
    let mut results = std::thread::scope(|scope| {
        let threads = (1..workers.batches)
            .map(|_| scope.spawn(work))
            .collect::<Vec<_>>();
        let mut results = work();
        for handle in threads {
            results.extend(handle.join().unwrap());
        }
        results
    });
    results.sort_unstable_by_key(|r| r.0);
    results
        .into_iter()
        .map(|(pos, result)| {
            result.unwrap_or_else(|err| {
                let i = ids[pos];
                eprintln!("batch {i}: {err:#}");
                batches[i].plan.entries().count()
            })
        })
        .sum()
}

fn check(
    batch: &Batch,
    session: &BundleSession<'_>,
    dir: &Path,
    airr: &Path,
    parallel: &Acceptance,
) -> Result<usize> {
    let start = Instant::now();
    let package = dir.join("mathlib");
    let packing = parallel.reserve(0);
    let (stats, oversized) =
        session.bundle_for_review_with_workers(&package, 1 << 20, &batch.plan, parallel.replays)?;
    drop(packing);
    let packed = start.elapsed();
    println!(
        "{} bundled {} roots in {:.2}s",
        dir.display(),
        stats.roots,
        packed.as_secs_f64()
    );
    let package = package.canonicalize()?;
    let manifest: toml::Table = toml::from_str(&fs::read_to_string(package.join("AirR.toml"))?)?;
    let modules = manifest
        .get("proof")
        .and_then(|v| v.get("modules"))
        .and_then(|v| v.as_table())
        .context("no proof modules")?;
    let mut groups = BTreeMap::<_, Vec<String>>::new();
    let mut prepared = HashMap::new();
    for (name, module) in batch.plan.entries() {
        if let Some(why) = oversized.get(name) {
            prepared.insert(
                name.to_owned(),
                (PathBuf::new(), Err(anyhow::anyhow!("{name}: {why}"))),
            );
            continue;
        }
        groups.entry(module).or_default().push(name.into());
    }
    let budget = batch.budget;
    let checking = parallel.reserve(budget.arena_bytes.saturating_mul(2));
    let raw = session.source();
    let graph = session.graph();
    let mut library = raw.library_with_policy(budget, AxiomPolicy::LeanCompatible);
    let mut totals = Totals::default();
    let mut indexes = vec![];
    let mut paths = BTreeMap::new();
    for (module, names) in groups {
        let file = modules
            .get(module)
            .and_then(|v| v.as_str())
            .context("missing proof index")?;
        ensure!(
            file.strip_suffix(".airpi")
                .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())),
            "invalid proof index"
        );
        let path = package.join(file);
        let index = Bundle::open(&path)?;
        batch.plan.check_index(&index, &names)?;
        ensure!(
            index.roots().count() == names.len(),
            "unexpected exports in {module}"
        );
        for name in names {
            paths.insert(name, path.clone());
        }
        indexes.push(index);
    }
    // The plan groups roots by module. Preserve this order when the
    // largest shared fragment is the same. Sorting by declaration name
    // scatters related modules across independent decoder batches.
    let index = (!indexes.is_empty())
        .then(|| Bundle::join_modules(indexes))
        .transpose()?;
    if let Some(index) = &index {
        let names = batch
            .plan
            .entries()
            .filter(|(n, _)| !oversized.contains_key(*n))
            .map(|(n, _)| n.to_owned())
            .collect::<Vec<_>>();
        for chunk in index.batches(&names, LoadLimits::default()) {
            let env = session.reload(index, &chunk)?;
            let mut reread =
                env.library_with_policy(totals.remaining(budget), AxiomPolicy::LeanCompatible);
            for name in chunk {
                let mut verify = || -> Result<(Vec<String>, bool)> {
                    if let Some(limit) = library
                        .exhausted()
                        .or(totals.exhausted)
                        .or_else(|| reread.exhausted())
                    {
                        anyhow::bail!("untested: {limit:?}");
                    }
                    let before = library
                        .check_named(&name, name != "Function.eval")?
                        .axiom_report();
                    let after = reread
                        .check_named(&name, name != "Function.eval")
                        .context(Failure::Reload)?
                        .axiom_report();
                    if before.used != after.used || before.direct != after.direct {
                        return Err(anyhow::anyhow!("changed axiom set").context(Failure::Reload));
                    }
                    // The alias adds one link. Schedule a real independent
                    // check at the boundary, even when both depths agree.
                    let at_limit = name != "Function.eval"
                        && library.last_depth().max(reread.last_depth()) >= budget.depth;
                    Ok((before.used.context("missing used axioms")?, at_limit))
                };
                let result = verify();
                let path = paths.remove(&name).context("missing module for root")?;
                prepared.insert(name, (path, result));
            }
            totals.exhausted = totals.exhausted.or_else(|| reread.exhausted());
            totals.record(reread.usage());
        }
    }
    let raw_usage = library.usage();
    drop(library);
    drop(checking);
    let checked = start.elapsed();
    let jobs = batch
        .plan
        .entries()
        .map(|(name, _)| {
            let (index, result) = prepared.remove(name).context("missing result")?;
            result.map(|(used, at_depth_limit)| Job {
                name,
                index,
                expected: graph.find(name).unwrap(),
                used,
                at_depth_limit,
            })
        })
        .collect::<Vec<_>>();
    println!(
        "{} checked original and package in {:.2}s",
        dir.display(),
        start.elapsed().as_secs_f64()
    );
    let mut results = vec![];
    let mut pending = vec![];
    for (i, result) in jobs.iter().enumerate() {
        match result {
            Ok(job) => pending.push((i, job)),
            Err(e) => results.push((i, Err(anyhow::anyhow!("{e:#}")))),
        }
    }
    // Adjacent modules in this locked package often share most of their
    // prerequisites. Each alias still gets its own check and axiom report.
    let mut groups = Vec::new();
    let mut load_splits = 0;
    let depth_singletons = pending.iter().filter(|(_, job)| job.at_depth_limit).count();
    for mut group in pending
        .chunk_by(|(_, a), (_, b)| a.joint() && b.joint())
        .flat_map(|group| group.chunks(64))
    {
        let index = index.as_ref().context("missing reference index")?;
        while !group.is_empty() {
            let count =
                index.loadable_prefix(group.iter().map(|(_, job)| job.name), LoadLimits::default());
            ensure!(count > 0, "unloadable reference {}", group[0].1.name);
            let (head, tail) = group.split_at(count);
            groups.push(head);
            load_splits += usize::from(!tail.is_empty());
            group = tail;
        }
    }
    drop(index);
    let next = AtomicUsize::new(0);
    let workers = parallel.replays.min(groups.len());
    let mut splits = vec![];
    let attempts = std::thread::scope(|scope| {
        let run = || {
            let mut rows = vec![];
            let mut splits = vec![];
            let mut attempts = 0usize;
            while let Some(group) = groups.get(next.fetch_add(1, Ordering::Relaxed)) {
                isolate(
                    group,
                    &mut |part| {
                        let _replay = parallel.reserve(budget.arena_bytes);
                        attempts += 1;
                        let jobs = part.iter().map(|(_, j)| *j).collect::<Vec<_>>();
                        replay(&jobs, airr, budget, None)
                    },
                    &mut |part, error, stop| {
                        let row = json!({
                            "first":part[0].1.name, "last":part.last().unwrap().1.name,
                            "count":part.len(), "error":format!("{error:#}"),
                            "resource":stop.map(|s| &s.resource),
                            "exhausted_at":stop.map(|s| part[s.at].1.name)
                        });
                        splits.push((part[0].0, row));
                    },
                    &mut |(i, _), result| rows.push((*i, result)),
                );
            }
            (rows, splits, attempts)
        };
        let handles = (0..workers).map(|_| scope.spawn(run)).collect::<Vec<_>>();
        let mut attempts = 0;
        for handle in handles {
            let (rows, errors, count) = handle.join().unwrap();
            results.extend(rows);
            splits.extend(errors);
            attempts += count;
        }
        attempts
    });
    splits.sort_by_key(|s| s.0);
    let splits = splits.into_iter().map(|(_, row)| row).collect::<Vec<_>>();
    ensure!(results.len() == jobs.len(), "missing reference result");
    results.sort_unstable_by_key(|(i, _)| *i);
    let replayed = start.elapsed();
    let mut file = File::create(dir.join("results.ndjson"))?;
    let mut failed = 0;
    let mut untested = 0;
    for ((name, module), (i, result)) in batch.plan.entries().zip(results) {
        let failed_stage = if result.is_ok() {
            None
        } else if oversized.contains_key(name) {
            Some("load")
        } else if let Err(e) = &jobs[i] {
            Some(if e.is::<Failure>() {
                "reload"
            } else {
                "original"
            })
        } else if result.as_ref().is_err_and(|e| e.is::<Failure>()) {
            Some("revocation")
        } else {
            Some("reference")
        };
        let error = result.err().map(|e| format!("{e:#}"));
        let status = match &error {
            Some(e) if e.starts_with("untested:") => {
                untested += 1;
                "untested"
            }
            Some(_) => {
                failed += 1;
                "failed"
            }
            None => "accepted",
        };
        let used = jobs[i].as_ref().ok().map(|j| &j.used);
        writeln!(
            file,
            "{}",
            json!({"module":module,"name":name,"status":status,"used":used,"error":error,
                   "stages":super::coverage::stages(status, failed_stage)})
        )?;
    }
    let passed = jobs.len() - failed - untested;
    let elapsed = start.elapsed().as_secs_f64();
    let summary = json!({
        "group":batch.label,"roots":jobs.len(),"accepted":passed,"failed":failed,"untested":untested,
        "pack_seconds":packed.as_secs_f64(),"seconds":elapsed,"per_second":passed as f64/elapsed,
        "check_seconds":(checked-packed).as_secs_f64(),"replay_seconds":(replayed-checked).as_secs_f64(),
        "batch_workers":parallel.batches, "shared_worker_bytes":parallel.allowance,
        "oversized":oversized, "replay_load_splits":load_splits, "replay_depth_singletons":depth_singletons,
        "replay_attempts":attempts, "replay_retries":attempts-groups.len(),
        "chunks":stats.chunks,"bytes":stats.bytes,"reused":stats.reused_bytes,
        "budget":budget,"original_usage":raw_usage,"package_usage":totals,"replay_workers":workers,"replay_groups":groups.len(),"splits":splits
    });
    file.flush()?;
    atomic(&dir.join("summary.json"), &serde_json::to_vec(&summary)?)?;
    println!(
        "{} {passed}/{} accepted, {failed} failed, {untested} untested in {elapsed:.2}s",
        dir.display(),
        jobs.len()
    );
    Ok(failed + untested)
}
