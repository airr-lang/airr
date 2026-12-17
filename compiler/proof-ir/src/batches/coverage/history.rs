//! Historical observations from completed batches. The checker and the
//! pending selector never read either of these diagnostic files.
use super::*;
use airr_proof_ir::AxiomPolicy;

#[derive(Default, serde::Serialize)]
struct Totals {
    candidates: usize,
    selected: usize,
    accepted: usize,
    without_axioms: usize,
    failed: usize,
    untested: usize,
    conflicted: usize,
}

struct Entry<'a> {
    module: &'a str,
    attempts: usize,
    failed: bool,
    conflict: bool,
    accepted: Option<(usize, Vec<String>)>,
}

impl Totals {
    fn count(&mut self, entry: &Entry<'_>) -> &'static str {
        self.candidates += 1;
        if entry.attempts == 0 {
            return "unselected";
        }
        self.selected += 1;
        if entry.conflict {
            self.conflicted += 1;
            "conflict"
        } else if let Some((_, used)) = &entry.accepted {
            self.accepted += 1;
            self.without_axioms += usize::from(used.is_empty());
            "accepted"
        } else if entry.failed {
            self.failed += 1;
            "failed"
        } else {
            self.untested += 1;
            "untested"
        }
    }
}

pub(super) fn axioms(row: &Value) -> Result<Vec<String>> {
    let mut used: Vec<String> = serde_json::from_value(row["used"].clone())?;
    used.sort_unstable();
    ensure!(
        used.iter()
            .all(|n| AxiomPolicy::LeanCompatible.allowed().contains(&n.as_str()))
            && used.windows(2).all(|p| p[0] != p[1]),
        "unknown or duplicate axiom for {}",
        row["name"]
    );
    Ok(used)
}

pub(crate) fn history(config: &Path, catalog: &Path, out: &Path, dirs: &[String]) -> Result<()> {
    ensure!(
        !dirs.is_empty(),
        "expected at least one completed batch directory"
    );
    let (pins, published, candidates) = locked_groups(config, catalog)?;
    let mut entries = BTreeMap::new();
    // The published definition is outside the pinned theorem denominator.
    // v1 manifests already reject private roots.
    for (module, names) in candidates.iter().chain(&published) {
        for name in names {
            entries.entry(name.as_str()).or_insert(Entry {
                module,
                attempts: 0,
                failed: false,
                conflict: false,
                accepted: None,
            });
        }
    }
    let mut conflicts = Vec::new();
    let mut batches = Vec::new();
    let header = pins.manifest_header();
    for (index, dir) in dirs.iter().map(Path::new).enumerate() {
        ensure!(
            manifest_header(dir)? == header,
            "batch input mismatch at {}",
            dir.display()
        );
        let plan = RootManifest::open(dir.join("roots.json"))?;
        let summary: Value = serde_json::from_slice(&fs::read(dir.join("summary.json"))?)?;
        visit_rows(dir, &plan, &summary, |name, module, status, row| {
            let entry = entries
                .get_mut(name)
                .with_context(|| format!("unknown public root {name}"))?;
            entry.attempts += 1;
            entry.failed |= status == 1;
            if entry.module != module || row["module"] != module {
                entry.conflict = true;
                conflicts.push(
                    json!({"name": name, "batch": index, "expected_module": entry.module,
                                       "manifest_module": module, "result_module": row["module"]}),
                );
            }
            if status == 0 {
                let used = axioms(row)?;
                if let Some((prior, expected)) = &entry.accepted {
                    if *expected != used {
                        entry.conflict = true;
                        conflicts.push(json!({"name": name, "batch": index, "used": used,
                                               "prior_batch": prior, "prior_used": expected}));
                    }
                } else {
                    entry.accepted = Some((index, used));
                }
            }
            Ok(())
        })
        .with_context(|| format!("batch {}", dir.display()))?;
        batches.push(json!({"path":dir, "budget":summary["budget"], "seconds":summary["seconds"]}));
    }
    let mut total = Totals::default();
    let mut definitions = Totals::default();
    let mut libraries = BTreeMap::<_, Totals>::new();
    let mut rows = Vec::new();
    for (name, entry) in entries {
        let module = entry.module;
        let status = if name == "Function.eval" {
            definitions.count(&entry)
        } else {
            let library = module.split('.').next().unwrap();
            libraries.entry(library).or_default().count(&entry);
            total.count(&entry)
        };
        if entry.attempts > 0 {
            let accepted = entry.accepted.filter(|_| !entry.conflict);
            serde_json::to_writer(
                &mut rows,
                &json!({
                    "module":module, "name":name, "status":status, "attempts":entry.attempts,
                    "accepted_batch":accepted.as_ref().map(|(i, _)| i),
                    "used":accepted.map(|(_, used)| used)
                }),
            )?;
            rows.push(b'\n');
        }
    }
    let report = json!({
        "input": header, "catalog": pins.hashes, "batches":batches,
        "rows_sha256":format!("{:x}", Sha256::digest(&rows)),
        "theorems": total, "libraries":libraries, "definitions":definitions, "conflicts":conflicts
    });
    fs::create_dir_all(out)?;
    atomic(&out.join("history.ndjson"), &rows)?;
    atomic(
        &out.join("history.json"),
        &serde_json::to_vec_pretty(&report)?,
    )?;
    println!(
        "historical public theorems {}/{} accepted, {} without axioms",
        total.accepted, total.candidates, total.without_axioms
    );
    ensure!(
        conflicts.is_empty(),
        "{} conflicts in history.json",
        conflicts.len()
    );
    Ok(())
}

// Select names only. Hashes detect a mixed report or a changed selection
// on resume. The report never supplies a policy, ledger or checked proof.
pub(in crate::batches) fn recheck(
    dir: &Path,
    out: &Path,
    pins: &Pins,
    published: &Groups,
    candidates: &Groups,
    budget: LibraryBudget,
    size: usize,
) -> Result<Vec<Batch>> {
    let report: Value = serde_json::from_reader(File::open(dir.join("history.json"))?)?;
    ensure!(
        report["input"] == pins.manifest_header() && report["catalog"] == json!(pins.hashes),
        "history input or catalog mismatch"
    );
    ensure!(report["conflicts"] == json!([]), "conflicting history");
    let rows = fs::read(dir.join("history.ndjson"))?;
    let digest = format!("{:x}", Sha256::digest(&rows));
    ensure!(
        report["rows_sha256"] == digest,
        "history rows digest mismatch"
    );
    #[derive(Deserialize)]
    struct Row {
        name: String,
        module: String,
        status: String,
    }
    let mut selected = [Groups::new(), Groups::new(), Groups::new()];
    let mut seen = HashSet::new();
    let mut counts = [0usize; 2];
    for line in rows.as_slice().lines() {
        let Row {
            name,
            module,
            status,
        } = serde_json::from_str(&line?)?;
        ensure!(
            seen.insert(name.clone()),
            "duplicate historical root {name}"
        );
        match status.as_str() {
            "accepted" => (),
            "failed" | "untested" => continue,
            _ => anyhow::bail!("invalid historical status for {name}"),
        }
        let contains = |table: &Groups| {
            table
                .get(&module)
                .is_some_and(|v| v.binary_search(&name).is_ok())
        };
        let group = if contains(published) {
            0
        } else {
            ensure!(
                contains(candidates),
                "unknown historical root {module} {name}"
            );
            if module.starts_with("Mathlib.") { 2 } else { 1 }
        };
        counts[usize::from(name == "Function.eval")] += 1;
        selected[group].entry(module).or_default().push(name);
    }
    ensure!(
        report["theorems"]["accepted"] == counts[0]
            && report["definitions"]["accepted"] == counts[1],
        "incomplete historical selection"
    );
    let lock = json!({"rows_sha256":digest,"input":report["input"],"catalog":report["catalog"],
                      "budget":budget,"size":size,"policy":"lean-compatible"});
    plan_file(&out.join("history.lock"), &serde_json::to_vec(&lock)?)?;
    let mut batches = vec![];
    for (mut groups, label) in
        selected
            .into_iter()
            .zip(["published", "base-history", "mathlib-history"])
    {
        for names in groups.values_mut() {
            names.sort_unstable();
        }
        for groups in split(groups, size) {
            let path = out.join(format!("{:04}", batches.len()));
            batches.push(pins.batch(groups, label, budget, &path)?);
        }
    }
    Ok(batches)
}
