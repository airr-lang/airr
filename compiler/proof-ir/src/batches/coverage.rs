//! Diagnostic and scheduling only. Neither package creation nor proof
//! checking may use these counts to skip a selected root.
use super::*;
mod baseline;
pub(crate) use baseline::save;
mod comparison;
mod extension;
mod history;
pub(super) use comparison::compare;
pub(super) use extension::fixed_batches;
pub(crate) use extension::{extend, review};
pub(crate) use history::history;
pub(super) use history::recheck;

#[derive(Default)]
struct Counts {
    by_module: BTreeMap<String, [usize; 6]>,
    by_library: BTreeMap<String, [usize; 6]>,
}

impl Counts {
    fn record(&mut self, module: &str, published: bool, result: usize) {
        let library = module.split('.').next().unwrap();
        for row in [
            self.by_module.entry(module.into()).or_default(),
            self.by_library.entry(library.into()).or_default(),
        ] {
            row[0] += 1;
            row[1] += usize::from(published);
            row[2] += usize::from(published && result == 0);
            row[3 + result] += 1;
        }
    }

    fn batch(&mut self, dir: &Path, batch: &Batch, retries: &[&Path]) -> Result<()> {
        let published = batch.label == "published";
        if !dir.join("summary.json").try_exists()? {
            ensure!(
                retries.is_empty(),
                "cannot merge a retry without the original results"
            );
            for (_, module) in batch.plan.entries() {
                self.record(module, published, 2);
            }
            return Ok(());
        }
        let mut statuses = results(dir, batch, !retries.is_empty())?;
        if !retries.is_empty() {
            ensure!(!published, "cannot merge a retry into the published batch");
            let input = manifest_header(dir)?;
            let mut failed = batch
                .plan
                .entries()
                .zip(&mut statuses)
                .filter(|(_, status)| **status != 0)
                .map(|((name, module), status)| (name, (module, status)))
                .collect::<HashMap<_, _>>();
            for &retry in retries {
                ensure!(manifest_header(retry)? == input, "retry input mismatch");
                let subset = Batch {
                    plan: RootManifest::open(retry.join("roots.json"))?,
                    label: batch.label,
                    budget: batch.budget,
                };
                for ((name, module), status) in
                    subset.plan.entries().zip(results(retry, &subset, true)?)
                {
                    let (original, slot) = failed
                        .remove(name)
                        .with_context(|| format!("unexpected or duplicate retry for {name}"))?;
                    ensure!(module == original, "retry module mismatch for {name}");
                    // A skipped retry cannot erase a recorded refusal.
                    *slot = (*slot).min(status);
                }
            }
        }
        for ((_, module), status) in batch.plan.entries().zip(statuses) {
            self.record(module, published, status);
        }
        Ok(())
    }
}

pub(super) fn manifest_header(dir: &Path) -> Result<Value> {
    let mut manifest: Value = serde_json::from_slice(&fs::read(dir.join("roots.json"))?)?;
    manifest
        .as_object_mut()
        .context("missing manifest")?
        .remove("roots");
    Ok(manifest)
}

// Prior plans may have used other limits. Only use their names to omit
// work from a new plan. Never include a prior verdict in its coverage.
pub(super) fn prior_roots(
    dirs: &[&Path],
    pins: &Pins,
    candidates: &Groups,
) -> Result<HashSet<String>> {
    let mut accepted = HashSet::new();
    for &dir in dirs {
        ensure!(
            manifest_header(dir)? == pins.manifest_header(),
            "prior batch input mismatch at {}",
            dir.display()
        );
        let plan = RootManifest::open(dir.join("roots.json"))?;
        let summary = serde_json::from_slice(&fs::read(dir.join("summary.json"))?)?;
        for ((name, module), status) in plan.entries().zip(rows(dir, &plan, &summary)?) {
            if status != 0 || name == "Function.eval" {
                continue;
            }
            ensure!(
                candidates
                    .get(module)
                    .is_some_and(|v| v.binary_search_by(|s| s.as_str().cmp(name)).is_ok()),
                "prior batch module mismatch for {name}"
            );
            accepted.insert(name.to_owned());
        }
    }
    Ok(accepted)
}

pub(super) fn summary(dir: &Path, batch: &Batch, exact: bool) -> Result<Value> {
    let marker = dir.join("summary.json");
    let summary: Value = serde_json::from_slice(&fs::read(marker)?)?;
    if exact {
        ensure!(
            summary["budget"] == json!(batch.budget),
            "missing or different batch budget"
        );
    }
    ensure!(
        summary["group"] == batch.label && same_limits(summary.get("budget"), batch.budget),
        "stale or inconsistent summary"
    );
    Ok(summary)
}

fn results(dir: &Path, batch: &Batch, exact: bool) -> Result<Vec<usize>> {
    rows(dir, &batch.plan, &summary(dir, batch, exact)?)
}

fn rows(dir: &Path, plan: &RootManifest, summary: &Value) -> Result<Vec<usize>> {
    visit_rows(dir, plan, summary, |name, module, _, row| {
        ensure!(
            row["module"] == module,
            "unexpected result at {module} {name}"
        );
        Ok(())
    })
}

pub(super) fn visit_rows(
    dir: &Path,
    plan: &RootManifest,
    summary: &Value,
    visit: impl FnMut(&str, &str, usize, &Value) -> Result<()>,
) -> Result<Vec<usize>> {
    visit_reader(
        BufReader::new(File::open(dir.join("results.ndjson"))?),
        plan,
        summary,
        visit,
    )
}

fn visit_reader(
    input: impl BufRead,
    plan: &RootManifest,
    summary: &Value,
    mut visit: impl FnMut(&str, &str, usize, &Value) -> Result<()>,
) -> Result<Vec<usize>> {
    let mut statuses = Vec::new();
    let mut lines = input.lines();
    let mut totals = [0usize; 3];
    for (name, module) in plan.entries() {
        let line = lines.next().context("missing result")??;
        let row: Value = serde_json::from_str(&line)?;
        ensure!(row["name"] == name, "unexpected result at {module} {name}");
        let status = match row["status"].as_str() {
            Some("accepted") if row["used"].is_array() && row["error"].is_null() => 0,
            Some("failed") => 1,
            Some("untested") => 2,
            _ => anyhow::bail!("invalid result at {module} {name}"),
        };
        visit(name, module, status, &row)?;
        statuses.push(status);
        totals[status] += 1;
    }
    ensure!(
        lines.next().is_none()
            && summary["roots"] == totals.iter().sum::<usize>()
            && ["accepted", "failed", "untested"]
                .iter()
                .zip(totals)
                .all(|(&key, n)| summary[key] == n),
        "stale or inconsistent summary"
    );
    Ok(statuses)
}

fn same_limits(recorded: Option<&Value>, expected: LibraryBudget) -> bool {
    let defaults = LibraryBudget::default();
    let Some(budget) = recorded else {
        return expected.arena_bytes == DEV_ARENA && local_args(expected) == local_args(defaults);
    };
    budget
        .get("arena_bytes")
        .map_or(expected.arena_bytes == DEV_ARENA, |bytes| {
            *bytes == expected.arena_bytes
        })
        && budget["depth"] == expected.depth
        && budget["local_frames"] == expected.local_frames
        && budget["local_terms"] == expected.local_terms
        && budget
            .get("expansion")
            .map_or(expected.expansion == defaults.expansion, |n| {
                *n == expected.expansion
            })
}



/// Retry the whole batch when any result is incomplete, inconsistent or
/// rejected. This selector never supplies a proof to the checker.
pub(super) fn pending(out: &Path, batches: &[Batch]) -> Vec<usize> {
    batches
        .iter()
        .enumerate()
        .filter_map(|(i, batch)| {
            let mut counts = Counts::default();
            let result = counts.batch(&out.join(format!("{i:04}")), batch, &[]);
            (result.is_err() || counts.by_library.values().any(|row| row[4] + row[5] != 0))
                .then_some(i)
        })
        .collect()
}

// A pinned history run may contain many expected refusals. Resume the
// interrupted run without spending the same budgets again. Keep each
// completed refusal or skipped root in the command's final exit status.
pub(super) fn resume(out: &Path, batches: &[Batch]) -> (Vec<usize>, usize) {
    let mut missing = vec![];
    let mut failed = 0;
    for (i, batch) in batches.iter().enumerate() {
        match results(&out.join(format!("{i:04}")), batch, true) {
            Ok(rows) => failed += rows.iter().filter(|&&s| s != 0).count(),
            Err(_) => missing.push(i),
        }
    }
    (missing, failed)
}

pub(super) fn report(out: &Path, batches: &[Batch], args: &[String]) -> Result<()> {
    let mut retries = vec![vec![]; batches.len()];
    for group in args.chunks(3) {
        let [flag, index, dir] = group else {
            anyhow::bail!("expected --merge-retry BATCH RETRY_BATCH_DIR");
        };
        ensure!(flag == "--merge-retry", "unexpected coverage option {flag}");
        let selected = retries
            .get_mut(index.parse::<usize>()?)
            .context("unknown original batch")?;
        selected.push(Path::new(dir));
    }
    let mut counts = Counts::default();
    for (i, batch) in batches.iter().enumerate() {
        let dir = out.join(format!("{i:04}"));
        counts
            .batch(&dir, batch, &retries[i])
            .with_context(|| format!("batch {i}"))?;
    }
    let mut table = Vec::new();
    writeln!(
        table,
        "module\tselected\tpublished\tpublished_accepted\taccepted\tfailed\tuntested"
    )?;
    for (module, row) in counts.by_module {
        writeln!(table, "{module}\t{}", row.map(|n| n.to_string()).join("\t"))?;
    }
    let file = if args.is_empty() {
        "coverage.tsv"
    } else {
        "coverage-combined.tsv"
    };
    atomic(&out.join(file), &table)?;
    for (lib, [selected, published, old, passed, failed, untested]) in counts.by_library {
        println!(
            "{lib}: {passed}/{selected} accepted ({old}/{published} published), {failed} failed, {untested} untested"
        );
    }
    Ok(())
}

// Status of the final independent checks. A failed joint attempt does
// not contribute successful stages to any single root.
pub(super) fn stages(status: &str, failure: Option<&str>) -> Value {
    let mut current = match status {
        "accepted" => "passed",
        "failed" if failure != Some("load") => "passed",
        _ => "untested",
    };
    let mut result = json!({});
    for stage in ["original", "reload", "reference", "revocation"] {
        if status == "failed" && failure == Some(stage) {
            result[stage] = json!("failed");
            current = "untested";
        } else {
            result[stage] = json!(current);
        }
    }
    result
}
