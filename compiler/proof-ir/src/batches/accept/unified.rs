//! Compare selected public entries in independent packages and one merged
//! package. Both alias checks and revocation use the original executables.
use super::*;
mod assemble;
pub(crate) use assemble::assemble_unified;

#[derive(Default)]
struct Footprint {
    indexes: HashMap<PathBuf, u64>,
    chunks: HashMap<PathBuf, u64>,
}

impl Footprint {
    fn record(&mut self, index: &Path, parts: Vec<PathBuf>) -> Result<()> {
        self.indexes.insert(index.into(), index.metadata()?.len());
        for path in parts {
            if !self.chunks.contains_key(&path) {
                let size = path.metadata()?.len();
                self.chunks.insert(path, size);
            }
        }
        Ok(())
    }

    fn report(&self) -> Value {
        let indexes = self.indexes.values().sum::<u64>();
        let chunks = self.chunks.values().sum::<u64>();
        let distinct = self
            .chunks
            .iter()
            .map(|(p, n)| (p.file_name().unwrap(), *n))
            .collect::<HashMap<_, _>>()
            .values()
            .sum::<u64>();
        json!({"index_bytes":indexes,"chunk_bytes":chunks,"bytes":indexes+chunks,
            "duplicate_chunk_bytes":chunks-distinct, "indexes":self.indexes.len(),
            "chunks":self.chunks.len()})
    }
}

fn modules(package: &Path) -> Result<BTreeMap<String, String>> {
    let manifest: toml::Table = toml::from_str(&fs::read_to_string(package.join("AirR.toml"))?)?;
    let table = manifest
        .get("proof")
        .and_then(|v| v.get("modules"))
        .and_then(|v| v.as_table())
        .context("missing proof modules")?;
    table
        .iter()
        .map(|(module, path)| {
            let path = path.as_str().context("missing proof index")?;
            ensure!(
                path.strip_suffix(".airpi")
                    .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())),
                "invalid proof index filename"
            );
            Ok((module.clone(), path.to_owned()))
        })
        .collect()
}

// The independent indexes may export additional roots. The unified
// indexes must expose exactly the selected public names in each module.
fn read(
    package: &Path,
    plan: &RootManifest,
    groups: &Groups,
    exact: bool,
    size: &mut Footprint,
    nodes: &mut HashMap<String, (Node, PathBuf)>,
) -> Result<()> {
    let paths = modules(package)?;
    ensure!(
        !exact || paths.keys().eq(groups.keys()),
        "unexpected unified modules"
    );
    for (module, names) in groups {
        let path = package.join(paths.get(module).context("missing proof module")?);
        let index = Bundle::open(&path)?;
        plan.check_index(&index, names)?;
        ensure!(
            !exact || index.roots().count() == names.len(),
            "unexpected exports in {module}"
        );
        size.record(&path, index.parts(names)?)?;
        for chunk in index.batches(names, LoadLimits::default()) {
            let env = index.load(&chunk)?;
            let mut graph = env.graph();
            for name in chunk {
                let id = env.find(&name).context("missing declaration")?.name;
                let node = graph.nodes.swap_remove(&id).context("missing graph node")?;
                if exact {
                    let old = nodes
                        .get_mut(&name)
                        .context("missing independent declaration")?;
                    ensure!(
                        old.0.same_content(&node),
                        "changed unified declaration {name}"
                    );
                    old.1 = path.clone();
                } else {
                    ensure!(
                        nodes.insert(name, (node, path.clone())).is_none(),
                        "duplicate baseline root"
                    );
                }
            }
        }
    }
    Ok(())
}

#[derive(Deserialize, serde::Serialize)]
struct Expected {
    name: String,
    module: String,
    batch: usize,
    used: Vec<String>,
}

fn selection_lock(dir: &Path) -> Result<Vec<u8>> {
    let mut hashes = BTreeMap::new();
    for key in [
        "history.lock",
        "tools.lock",
        "roots.json",
        "expected.ndjson",
    ] {
        hashes.insert(
            key,
            format!("{:x}", Sha256::digest(fs::read(dir.join(key))?)),
        );
    }
    Ok(serde_json::to_vec(&hashes)?)
}

pub(crate) fn verify_unified(run: &Path, dir: &Path, opts: &[String]) -> Result<()> {
    let (options, mode) = plan_options(opts, true)?;
    let [flag, tool, airr] = mode else {
        anyhow::bail!("expected --accept TOOL AIRR")
    };
    ensure!(
        flag == "--accept"
            && options.previous.is_none()
            && options.retry_results.is_none()
            && options.after_batches.is_empty(),
        "expected frozen selection"
    );
    let tool = Path::new(tool).canonicalize()?;
    let airr = Path::new(airr).canonicalize()?;
    let budget = LibraryBudget {
        depth: options.trial_depth.unwrap() + 1,
        ..options.limits
    };
    let tools = tool_lock(&tool, &airr)?;
    let lock = fs::read(run.join("history.lock"))?;
    let plan_lock: Value = serde_json::from_slice(&lock)?;
    ensure!(
        tools == fs::read(run.join("tools.lock"))?
            && tools == fs::read(dir.join("tools.lock"))?
            && lock == fs::read(dir.join("history.lock"))?
            && plan_lock["budget"] == json!(budget)
            && plan_lock["policy"] == "lean-compatible"
            && coverage::manifest_header(dir)? == plan_lock["input"],
        "changed unified input, budget or tools"
    );
    ensure!(
        fs::read(dir.join("selection.lock"))? == selection_lock(dir)?,
        "changed unified selection"
    );
    let marker = dir.join("verified.json");
    if marker.try_exists()? {
        fs::remove_file(marker)?;
    }
    let plan = RootManifest::open(dir.join("roots.json"))?;
    let rows = BufReader::new(File::open(dir.join("expected.ndjson"))?)
        .lines()
        .map(|line| Ok(serde_json::from_str::<Expected>(&line?)?))
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        !rows.is_empty()
            && plan
                .entries()
                .eq(rows.iter().map(|r| (r.name.as_str(), r.module.as_str()))),
        "unified selection mismatch"
    );
    let mut groups = Groups::new();
    let mut batches = BTreeMap::<usize, Groups>::new();
    let mut expected = HashMap::new();
    for row in &rows {
        ensure!(
            row.name != "Function.eval" && expected.insert(row.name.as_str(), row).is_none(),
            "unexpected definition or duplicate root"
        );
        groups
            .entry(row.module.clone())
            .or_default()
            .push(row.name.clone());
        batches
            .entry(row.batch)
            .or_default()
            .entry(row.module.clone())
            .or_default()
            .push(row.name.clone());
    }
    let mut independent = Footprint::default();
    let mut unified = Footprint::default();
    let mut nodes = HashMap::new();
    for (&i, selection) in &batches {
        let base = run.join(format!("{i:04}"));
        let summary: Value = serde_json::from_reader(File::open(base.join("summary.json"))?)?;
        ensure!(
            summary["budget"] == json!(budget)
                && coverage::manifest_header(&base)? == plan_lock["input"],
            "changed independent batch {i}"
        );
        let prior = RootManifest::open(base.join("roots.json"))?;
        coverage::visit_rows(&base, &prior, &summary, |name, module, status, result| {
            if let Some(row) = expected.get(name) {
                ensure!(
                    row.batch == i
                        && row.module == module
                        && result["module"] == module
                        && status == 0
                        && result["used"] == json!(row.used),
                    "missing independent acceptance for {name}"
                );
                expected.remove(name);
            }
            Ok(())
        })?;
        read(
            &base.join("mathlib"),
            &plan,
            selection,
            false,
            &mut independent,
            &mut nodes,
        )?;
    }
    ensure!(expected.is_empty(), "incomplete independent selection");
    let original_first = nodes[&rows[0].name].1.canonicalize()?;
    let package = dir.join("mathlib").canonicalize()?;
    read(&package, &plan, &groups, true, &mut unified, &mut nodes)?;
    let jobs = rows
        .iter()
        .map(|row| {
            let (node, index) = &nodes[&row.name];
            Job {
                name: &row.name,
                index: index.clone(),
                expected: node,
                used: row.used.clone(),
                at_depth_limit: false,
            }
        })
        .collect::<Vec<_>>();
    let first = &jobs[0];
    let time_single = |job: &Job<'_>| -> Result<Value> {
        let mut size = Footprint::default();
        size.record(
            &job.index,
            Bundle::open(&job.index)?.parts(&[job.name.to_owned()])?,
        )?;
        let start = Instant::now();
        replay(&[job], &airr, budget, Some(&tool))?;
        Ok(json!({"name":job.name,"seconds":start.elapsed().as_secs_f64(),"load":size.report()}))
    };
    let baseline = time_single(&Job {
        index: original_first,
        used: first.used.clone(),
        ..*first
    })?;
    let single = time_single(first)?;

    // Mix two neighbouring batches at a time. Sending dozens of unrelated
    // dependency graphs to every worker can exceed the decode limit before
    // the kernel is reached. Split only where the complete prefix fits.
    let mut windows = vec![];
    let mut by_batch = BTreeMap::<usize, Vec<&Job<'_>>>::new();
    for (row, job) in rows.iter().zip(&jobs) {
        by_batch.entry(row.batch).or_default().push(job);
    }
    let mut splits = 0;
    for pair in by_batch.into_values().collect::<Vec<_>>().chunks(2) {
        let indexes = pair
            .iter()
            .flatten()
            .map(|j| &j.index)
            .collect::<std::collections::BTreeSet<_>>();
        let index = Bundle::join_modules(
            indexes
                .into_iter()
                .map(Bundle::open)
                .collect::<Result<Vec<_>>>()?,
        )?;
        let left = &pair[0];
        let right = pair.get(1).map_or(&[][..], |v| v.as_slice());
        let mut mixed = Vec::with_capacity(left.len() + right.len());
        // Retain original root order within each half, including short tails.
        for i in 0..left.len().max(right.len()) {
            if let Some(job) = left.get(i) {
                mixed.push(*job);
            }
            if let Some(job) = right.get(i) {
                mixed.push(*job);
            }
        }
        let mut rest = mixed.as_slice();
        while !rest.is_empty() {
            let count = index.loadable_prefix(
                rest.iter().take(64).map(|job| job.name),
                LoadLimits::default(),
            );
            ensure!(count > 0, "unloadable unified root {}", rest[0].name);
            splits += usize::from(count < 64.min(rest.len()));
            let (group, tail) = rest.split_at(count);
            windows.push(group.to_vec());
            rest = tail;
        }
    }
    let width = windows.len();
    let rows_by_name = rows
        .iter()
        .map(|r| (r.name.as_str(), r.batch))
        .collect::<HashMap<_, _>>();
    let passed = AtomicUsize::new(0);
    let cross = AtomicUsize::new(0);
    let mixed = AtomicUsize::new(0);
    let permits = Acceptance::new(
        options.workers.unwrap_or(1).min(8).min(width),
        budget.arena_bytes,
    );
    let next = AtomicUsize::new(0);
    let start = Instant::now();
    let check = || -> Result<()> {
        while let Some(group) = windows.get(next.fetch_add(1, Ordering::Relaxed)) {
            let _slot = permits.reserve(budget.arena_bytes);
            split_exhausted(
                group,
                &mut |part| {
                    replay(part, &airr, budget, Some(&tool))
                        .with_context(|| format!("group starting at {}", part[0].name))
                },
                &mut |part| {
                    passed.fetch_add(1, Ordering::Relaxed);
                    if part.iter().any(|job| job.index != part[0].index) {
                        cross.fetch_add(1, Ordering::Relaxed);
                    }
                    if part
                        .iter()
                        .any(|job| rows_by_name[job.name] != rows_by_name[part[0].name])
                    {
                        mixed.fetch_add(1, Ordering::Relaxed);
                    }
                },
            )?;
        }
        Ok(())
    };
    std::thread::scope(|scope| -> Result<()> {
        let threads = (1..permits.batches)
            .map(|_| scope.spawn(check))
            .collect::<Vec<_>>();
        check()?;
        for thread in threads {
            thread.join().unwrap()?;
        }
        Ok(())
    })?;
    let passed = passed.into_inner();
    let cross = cross.into_inner();
    let mixed = mixed.into_inner();
    ensure!(
        groups.len() == 1 || cross > 0,
        "no cross-module references fit"
    );
    ensure!(
        batches.len() == 1 || mixed > 0,
        "no cross-batch references fit"
    );
    let report = json!({"checked":jobs.len(),"batches":batches.len(),"modules":groups.len(),
        "groups":passed,"budget_splits":passed-width,"cross_module":cross,"cross_batch":mixed,"seconds":start.elapsed().as_secs_f64(),
        "single":single, "independent_single":baseline,"load_splits":splits,
        "independent":independent.report(),"unified":unified.report(),"budget":budget});
    atomic(
        &dir.join("verified.json"),
        &serde_json::to_vec_pretty(&report)?,
    )?;
    println!("{report}");
    Ok(())
}

// A joint replay can exhaust a cumulative ledger even when both source
// batches passed independently. Discard its entire output and recheck
// both halves, including the prefix. Never split a bad declaration,
// changed proof, missing report or failed revocation without a limit.
fn split_exhausted<T>(
    group: &[T],
    attempt: &mut impl FnMut(&[T]) -> Result<()>,
    passed: &mut impl FnMut(&[T]),
) -> Result<()> {
    let Err(err) = attempt(group) else {
        passed(group);
        return Ok(());
    };
    let Some(stop) = err.downcast_ref::<Exhausted>().filter(|limit| {
        limit.resource.starts_with("library ") && limit.at > 0 && limit.at < group.len()
    }) else {
        return Err(err);
    };
    let (left, right) = group.split_at(stop.at);
    split_exhausted(left, attempt, passed)?;
    split_exhausted(right, attempt, passed)
}
