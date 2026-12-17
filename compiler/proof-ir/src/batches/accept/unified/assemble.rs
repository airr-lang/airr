//! Assemble whole, already accepted module indexes and their content-
//! addressed parts. The separate verifier still checks every export.
use super::*;
use std::fmt::Write as _;

// Store one predecessor for each reachable count. Reverse traversal
// prevents using a module twice, even if several have the same size.
fn choose(counts: &[usize], wanted: usize) -> Option<Vec<usize>> {
    if counts.iter().sum::<usize>() < wanted {
        return None;
    }
    let mut last = vec![None; wanted + 1];
    let mut high = 0;
    for (i, &n) in counts.iter().enumerate() {
        for target in (n..=wanted.min(high + n)).rev() {
            if last[target].is_none() && (target == n || last[target - n].is_some()) {
                last[target] = Some(i);
            }
        }
        high = (high + n).min(wanted);
        if last[wanted].is_some() {
            break;
        }
    }
    let mut remain = wanted;
    let mut chosen = vec![];
    while remain > 0 {
        let i = last[remain]?;
        chosen.push(i);
        remain -= counts[i];
    }
    chosen.reverse();
    Some(chosen)
}

fn accepted_index(
    base: &Path,
    module: &str,
    rows: &[Expected],
    plan: &RootManifest,
) -> Result<Bundle> {
    let source = base.join("mathlib");
    let path = modules(&source)?
        .remove(module)
        .context("missing accepted module")?;
    let file = source.join(&path);
    let index = Bundle::open(&file)?;
    let names = rows.iter().map(|r| r.name.clone()).collect::<Vec<_>>();
    plan.check_index(&index, &names)?;
    ensure!(
        index.roots().count() == names.len(),
        "extra exports in {module}"
    );
    Ok(index)
}

pub(crate) fn assemble_unified(
    config: &Path,
    catalog: &Path,
    base: &Path,
    run: &Path,
    out: &Path,
    quotas: [usize; 3],
) -> Result<()> {
    ensure!(quotas.iter().any(|&n| n > 0), "empty unified plan");
    let batches = coverage::fixed_batches(config, catalog, base, run)?;
    let mut eligible = BTreeMap::<String, Vec<Expected>>::new();
    for (i, batch) in batches.iter().enumerate() {
        let dir = run.join(format!("{i:04}"));
        // Published entries share source modules with later selections.
        // Never merge two independent indexes by just renaming a file.
        if batch.label == "published" || !dir.join("summary.json").try_exists()? {
            continue;
        }
        let mut incomplete = HashSet::new();
        coverage::visit_rows(
            &dir,
            &batch.plan,
            &coverage::summary(&dir, batch, true)?,
            |name, module, status, result| {
                ensure!(result["module"] == module, "changed module for {name}");
                if status != 0 {
                    incomplete.insert(module.to_owned());
                } else {
                    let rows = eligible.entry(module.into()).or_default();
                    ensure!(
                        rows.first().is_none_or(|r| r.batch == i),
                        "multiple indexes for {module}"
                    );
                    rows.push(Expected {
                        name: name.into(),
                        module: module.into(),
                        batch: i,
                        used: serde_json::from_value(result["used"].clone())?,
                    });
                }
                Ok(())
            },
        )?;
        for m in incomplete {
            eligible.remove(&m);
        }
    }
    fs::create_dir_all(out)?;
    for key in ["history.lock", "tools.lock"] {
        plan_file(&out.join(key), &fs::read(run.join(key))?)?;
    }
    plan_file(&out.join("counts.json"), &serde_json::to_vec(&quotas)?)?;
    let package = out.join("mathlib");
    fs::create_dir_all(package.join("airp-parts"))?;
    let mut manifest = String::from("[package]\nname = \"mathlib\"\n[proof.modules]\n");
    let mut indexes = vec![];
    let mut modules = vec![];
    let mut rows = vec![];
    let mut roots = vec![];
    let mut pending = Vec::new();
    for (library, wanted) in LIBRARIES.into_iter().zip(quotas) {
        if wanted == 0 {
            continue;
        }
        let pinned = out.join(format!("{library}.json"));
        let selected: Vec<String> = if pinned.try_exists()? {
            serde_json::from_reader(File::open(&pinned)?)?
        } else {
            let mut candidates = eligible
                .iter()
                .filter(|(m, _)| m.split('.').next() == Some(library))
                .collect::<Vec<_>>();
            candidates.sort_by_key(|(_, items)| items[0].batch);
            let sizes = candidates.iter().map(|(_, v)| v.len()).collect::<Vec<_>>();
            let Some(chosen) = choose(&sizes, wanted) else {
                pending.push(format!(
                    "{library} ({} eligible, {wanted} requested)",
                    sizes.iter().sum::<usize>()
                ));
                continue;
            };
            let list = chosen
                .into_iter()
                .map(|i| candidates[i].0.clone())
                .collect::<Vec<_>>();
            plan_file(&pinned, &serde_json::to_vec(&list)?)?;
            list
        };
        let start = roots.len();
        for module in &selected {
            ensure!(
                module.split('.').next() == Some(library),
                "changed unified library"
            );
            let entries = eligible
                .remove(module)
                .context("missing or duplicate accepted module")?;
            let i = entries[0].batch;
            indexes.push(accepted_index(
                &run.join(format!("{i:04}")),
                module,
                &entries,
                &batches[i].plan,
            )?);
            modules.push(module.clone());
            for entry in entries {
                roots.push(json!({"name":entry.name.split('.').collect::<Vec<_>>(), "module":module, "public":true}));
                serde_json::to_writer(&mut rows, &entry)?;
                rows.push(b'\n');
            }
        }
        ensure!(roots.len() - start == wanted, "changed {library} count");
        println!(
            "staged {wanted} {library} theorems from {} modules",
            selected.len()
        );
    }
    if !indexes.is_empty() {
        let files = Bundle::repartition_modules(&indexes, &package, plan_file)?;
        for (module, file) in modules.iter().zip(files) {
            writeln!(&mut manifest, "{module:?} = {file:?}")?;
        }
    }
    ensure!(
        pending.is_empty(),
        "awaiting complete modules: {}",
        pending.join(", ")
    );
    let mut document = Pins::open(config)?.manifest_header();
    document["roots"] = Value::Array(roots);
    let bytes = serde_json::to_vec_pretty(&document)?;
    RootManifest::parse(&bytes)?;
    plan_file(&out.join("roots.json"), &bytes)?;
    plan_file(&out.join("expected.ndjson"), &rows)?;
    plan_file(&out.join("selection.lock"), &selection_lock(out)?)?;
    plan_file(&package.join("AirR.toml"), manifest.as_bytes())?;
    Ok(())
}
