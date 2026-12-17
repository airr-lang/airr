//! Preserve every attempt and only split an exhausted increment. Each
//! smaller selection is accepted by the same frozen --history executable.
use super::*;

pub(super) fn increment(
    frozen: &Frozen<'_>,
    accept: Option<&Executables<'_>>,
    delta: &Path,
    combined: &mut Combined,
) -> Result<usize> {
    let selection = Selection::open(delta, frozen.pins)?;
    let mut results = HashMap::new();
    attempt(frozen, accept, delta, &selection, &mut results)?;
    let mut failed = 0;
    for (name, row) in selection.rows {
        let (status, clean) = results.remove(&name).context("missing increment result")?;
        combined.record(
            &name,
            row["module"].as_str().context("missing module")?,
            status,
            clean,
        )?;
        failed += usize::from(status != 0);
    }
    ensure!(results.is_empty(), "unexpected increment result");
    Ok(failed)
}

fn attempt(
    frozen: &Frozen<'_>,
    accept: Option<&Executables<'_>>,
    path: &Path,
    selection: &Selection,
    results: &mut HashMap<String, (usize, bool)>,
) -> Result<()> {
    let check = path.join("recheck");
    let fresh = !check.join("tools.lock").try_exists()?;
    if fresh && check.try_exists()? {
        for dir in fs::read_dir(&check)? {
            ensure!(
                !dir?.path().join("summary.json").try_exists()?,
                "missing tools.lock"
            );
        }
    }
    let batches = frozen.plan(path, &check, fresh)?;
    if let Some(exe) = accept {
        exe.run(path, &check, &batches, frozen.budget, frozen.size)?;
    }
    compare(path, &check, &batches)?;
    for (i, batch) in batches.iter().enumerate() {
        let dir = check.join(format!("{i:04}"));
        if !dir.join("summary.json").try_exists()? {
            for (name, _) in batch.plan.entries() {
                results.entry(name.into()).or_insert((2, false));
            }
            continue;
        }
        let mut pending = Vec::new();
        let statuses = visit_rows(
            &dir,
            &batch.plan,
            &summary(&dir, batch, true)?,
            |name, module, status, row| {
                ensure!(row["module"] == module, "unexpected module for {name}");
                let clean = status == 0 && history::axioms(row)?.is_empty();
                let slot = results.entry(name.into()).or_insert((2, false));
                ensure!(slot.0 != 0, "retry of accepted root {name}");
                // An untested suffix cannot erase a recorded refusal.
                if status <= slot.0 {
                    *slot = (status, clean);
                }
                if status == 2 || (status == 1 && row["used"].is_null() && review::cumulative(row))
                {
                    pending.push(name.to_owned());
                }
                Ok(())
            },
        )?;
        if statuses.len() < 2 || pending.is_empty() {
            continue;
        }
        // Split even within a large module. The child plans keep the
        // original size limit and are strictly smaller than their parent.
        let width = statuses.len().div_ceil(2).min(250);
        for (j, names) in pending.chunks(width).enumerate() {
            let child = path.join(format!("retry-{i:04}-{j:04}"));
            let subset = Selection {
                report: selection.report.clone(),
                rows: names
                    .iter()
                    .map(|name| (name.clone(), selection.rows[name].clone()))
                    .collect(),
            };
            if child.try_exists()? {
                let prior = Selection::open(&child, frozen.pins)?;
                ensure!(prior.rows == subset.rows, "changed retry selection");
            } else {
                subset.write_delta(&child)?;
            }
            attempt(frozen, accept, &child, &subset, results)?;
        }
    }
    Ok(())
}
