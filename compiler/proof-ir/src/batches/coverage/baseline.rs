//! Preserve completed observations separately from mutable working
//! directories. A baseline contains diagnostics, never proof authority.
use super::*;

pub(crate) fn save(
    config: &Path,
    catalog: &Path,
    history: &Path,
    run: &Path,
    out: &Path,
) -> Result<()> {
    let batches = fixed_batches(config, catalog, history, run)?;
    fs::create_dir_all(out)?;
    ensure!(
        run.canonicalize()? != out.canonicalize()?,
        "expected separate baseline directory"
    );
    let mut files = BTreeMap::new();
    let preserve = |files: &mut BTreeMap<String, String>, name: &str| -> Result<()> {
        let bytes = fs::read(run.join(name))?;
        let path = out.join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        plan_file(&path, &bytes)?;
        files.insert(name.to_owned(), format!("{:x}", Sha256::digest(&bytes)));
        Ok(())
    };
    for key in ["history.lock", "tools.lock", "batches.tsv", "limits.json"] {
        preserve(&mut files, key)?;
    }
    let mut completed = 0;
    for (i, batch) in batches.iter().enumerate() {
        let name = format!("{i:04}");
        preserve(&mut files, &format!("{name}/roots.json"))?;
        let source = run.join(&name);
        let target = out.join(&name);
        if !source.join("summary.json").try_exists()? {
            ensure!(
                !target.join("summary.json").try_exists()?,
                "missing previously completed batch {name}"
            );
            continue;
        }
        // Validate the exact bytes that are about to be committed. A
        // partial write must not leave a completion marker in the copy.
        let bytes = fs::read(source.join("summary.json"))?;
        let result = summary(&source, batch, true)?;
        ensure!(
            result == serde_json::from_slice::<Value>(&bytes)?,
            "unstable batch {name}"
        );
        let data = fs::read(source.join("results.ndjson"))?;
        visit_reader(
            data.as_slice(),
            &batch.plan,
            &result,
            |root, module, status, row| {
                ensure!(row["module"] == module, "changed result module for {root}");
                if status == 0 {
                    history::axioms(row)?;
                }
                Ok(())
            },
        )?;
        ensure!(
            bytes == fs::read(source.join("summary.json"))?,
            "unstable batch {name}"
        );
        plan_file(&target.join("results.ndjson"), &data)?;
        plan_file(&target.join("summary.json"), &bytes)?;
        files.insert(
            format!("{name}/results.ndjson"),
            format!("{:x}", Sha256::digest(&data)),
        );
        files.insert(
            format!("{name}/summary.json"),
            format!("{:x}", Sha256::digest(&bytes)),
        );
        completed += 1;
    }
    println!("preserved {completed}/{} completed batches", batches.len());
    ensure!(completed == batches.len(), "incomplete baseline");
    let lock = serde_json::to_vec_pretty(&files)?;
    if out.join("baseline.lock").try_exists()? {
        return plan_file(&out.join("baseline.lock"), &lock);
    }
    compare(history, out, &batches)?;
    plan_file(&out.join("baseline.lock"), &lock)
}
