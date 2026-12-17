//! Replay an entire original batch before attributing a regression to a
//! version change. Historical reports cannot supply executable arguments.
use super::*;

struct Case {
    name: String,
    current: usize,
    cumulative: bool,
    other: &'static str,
}

pub(super) fn cumulative(row: &Value) -> bool {
    let message = row["error"].as_str().unwrap_or_default();
    ["terms", "frames", "instances", "visits", "arena bytes"]
        .iter()
        .any(|k| message.contains(&format!("library {k} limit exceeded")))
}

fn evidence(
    path: &Path,
    original: &Path,
    frozen: &Frozen<'_>,
    limits: &Value,
) -> Result<HashMap<String, Value>> {
    let lock: Value = serde_json::from_reader(File::open(path.join("history.lock"))?)?;
    ensure!(
        fs::read(path.join("tools.lock"))? == frozen.tools
            && lock["input"] == frozen.pins.manifest_header()
            && lock["catalog"] == json!(frozen.pins.hashes)
            && lock["budget"] == *limits
            && lock["policy"] == "lean-compatible",
        "changed review tools, policy, budget or inputs"
    );
    let dir = path.join("0000");
    ensure!(
        fs::read(dir.join("roots.json"))? == fs::read(original.join("roots.json"))?
            && fs::read_to_string(path.join("batches.tsv"))?
                .lines()
                .count()
                == 2,
        "review must reproduce the original batch and root order"
    );
    let plan = RootManifest::open(dir.join("roots.json"))?;
    let result: Value = serde_json::from_reader(File::open(dir.join("summary.json"))?)?;
    ensure!(result["budget"] == *limits, "changed review budget");
    let mut rows = HashMap::new();
    visit_rows(&dir, &plan, &result, |name, module, _, row| {
        ensure!(row["module"] == module, "changed review module for {name}");
        rows.insert(name.to_owned(), row.clone());
        Ok(())
    })?;
    Ok(rows)
}

fn classify(
    case: &Case,
    same: bool,
    observed: Option<&Value>,
    prior: &Value,
) -> Result<&'static str> {
    if case.cumulative {
        return Ok("cumulative_limit");
    }
    let Some(row) = observed else {
        return Ok("needs_replay");
    };
    if let Some(issue) = replay_issue(row, prior)? {
        return Ok(issue);
    }
    Ok(if same {
        "batch_context"
    } else {
        "different_budget"
    })
}

// A replay can expose failures outside the requested set, including
// roots that the running history has not reached. Keep these separate
// from counts of the original cases and from other-budget judgments.
fn replay_issue(row: &Value, prior: &Value) -> Result<Option<&'static str>> {
    Ok(Some(match row["status"].as_str() {
        Some("accepted") if history::axioms(row)? != history::axioms(prior)? => "changed_axioms",
        Some("accepted") => return Ok(None),
        Some("failed") if cumulative(row) => "cumulative_limit",
        Some("failed") if row["error"].as_str().is_some_and(|s| !s.is_empty()) => "regression",
        _ => "unconfirmed",
    }))
}

pub(crate) fn review(
    config: &Path,
    catalog: &Path,
    base: &Path,
    run: &Path,
    out: &Path,
    mut opts: &[String],
) -> Result<()> {
    let paired = if let [flag, other, rest @ ..] = opts
        && flag == "--paired"
    {
        opts = rest;
        Some(Path::new(other))
    } else {
        None
    };
    let mut supplied = BTreeMap::new();
    while let [flag, index, path, rest @ ..] = opts {
        if flag != "--evidence" {
            break;
        }
        ensure!(
            supplied
                .insert(index.parse::<usize>()?, Path::new(path))
                .is_none(),
            "duplicate review evidence"
        );
        opts = rest;
    }
    let (pins, published, candidates) = locked_groups(config, catalog)?;
    let selection = Selection::open(base, &pins)?;
    let lock: Value = serde_json::from_reader(File::open(run.join("history.lock"))?)?;
    let size = lock["size"].as_u64().context("missing size")? as usize;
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
    let replay = if matches!(opts,[flag] if flag=="--coverage") {
        None
    } else {
        let (options, mode) = plan_options(opts, true)?;
        ensure!(
            options.previous.is_none()
                && options.retry_results.is_none()
                && options.after_batches.is_empty(),
            "expected original batch limits"
        );
        let budget = LibraryBudget {
            depth: options.trial_depth.unwrap() + 1,
            ..options.limits
        };
        Some((
            Executables::parse(config, catalog, mode, &frozen.tools, options.workers)?
                .context("expected --accept")?,
            budget,
        ))
    };
    // Regenerate both plans, including all manifests, from one history.
    // The alternate run can explain a failure under different limits. It
    // cannot settle an original same-budget failure or fill unknown limits.
    let mut alternate = HashMap::new();
    let mut other_budget = Value::Null;
    if let Some(path) = paired {
        let other: Value = serde_json::from_reader(File::open(path.join("history.lock"))?)?;
        other_budget = other["budget"].clone();
        ensure!(
            other_budget != lock["budget"],
            "paired run must use a different budget"
        );
        let target = Frozen {
            budget: read_budget(&other_budget)?,
            tools: frozen.tools.clone(),
            ..frozen
        };
        for (i, batch) in target.plan(base, path, false)?.iter().enumerate() {
            let dir = path.join(format!("{i:04}"));
            if dir.join("summary.json").try_exists()? {
                visit_rows(
                    &dir,
                    &batch.plan,
                    &summary(&dir, batch, true)?,
                    |name, module, status, row| {
                        ensure!(row["module"] == module, "changed paired module for {name}");
                        let value = match status {
                            0 if history::axioms(row)?
                                != history::axioms(&selection.rows[name])? =>
                            {
                                "changed_axioms"
                            }
                            0 => "passed",
                            1 => "failed",
                            _ => "untested",
                        };
                        alternate.insert(name.to_owned(), value);
                        Ok(())
                    },
                )?;
            }
        }
    }
    let mut cases = BTreeMap::<usize, Vec<Case>>::new();
    for (i, batch) in frozen.plan(base, run, false)?.iter().enumerate() {
        let dir = run.join(format!("{i:04}"));
        if !dir.join("summary.json").try_exists()? {
            continue;
        }
        visit_rows(
            &dir,
            &batch.plan,
            &summary(&dir, batch, true)?,
            |name, module, status, row| {
                ensure!(row["module"] == module, "changed recheck module for {name}");
                if status == 1 {
                    let prior = selection.rows[name]["accepted_batch"]
                        .as_u64()
                        .context("missing prior batch")? as usize;
                    cases.entry(prior).or_default().push(Case {
                        name: name.into(),
                        current: i,
                        cumulative: cumulative(row),
                        other: alternate.remove(name).unwrap_or("untested"),
                    });
                }
                Ok(())
            },
        )?;
    }
    ensure!(
        supplied.keys().all(|i| cases.contains_key(i)),
        "unexpected review evidence"
    );
    fs::create_dir_all(out)?;
    plan_file(&out.join("base.lock"), &fs::read(run.join("history.lock"))?)?;
    plan_file(&out.join("tools.lock"), &frozen.tools)?;
    let mut totals = BTreeMap::<&str, usize>::new();
    let mut by_batch = BTreeMap::new();
    let mut paired_counts = BTreeMap::<&str, usize>::new();
    let mut rows = tempfile::NamedTempFile::new_in(out)?;
    let mut writer = std::io::BufWriter::new(rows.as_file_mut());
    for (index, group) in cases {
        let batch = &selection.report["batches"][index];
        let prior = &batch["budget"];
        let known = lock["budget"]
            .as_object()
            .unwrap()
            .keys()
            .all(|key| prior[key].is_u64());
        let root = out.join(format!("{index:06}"));
        let check = root.join("recheck");
        let source = batch["path"]
            .as_str()
            .context("missing original batch path")?;
        let original = Path::new(source);
        let explicit = supplied.get(&index).copied();
        let same = prior == &lock["budget"];
        let selected = replay.as_ref().filter(|(_, b)| {
            json!(b) == *prior
                && group
                    .iter()
                    .any(|case| !case.cumulative && (same || case.other != "passed"))
        });
        let mut counters = BTreeMap::<&str, usize>::new();
        let mut observed = None;
        let mut additional = BTreeMap::new();
        let mut reason = "needs_replay";
        if !known {
            ensure!(explicit.is_none(), "cannot match missing original limits");
            reason = "unknown_budget";
        } else if explicit.is_some()
            || selected.is_some()
            || check.join("0000/summary.json").try_exists()?
        {
            let old: Value = serde_json::from_reader(File::open(original.join("summary.json"))?)?;
            let plan = RootManifest::open(original.join("roots.json"))?;
            ensure!(
                old["budget"] == *prior && manifest_header(original)? == pins.manifest_header(),
                "changed original batch {index}"
            );
            let mut required = group
                .iter()
                .map(|c| c.name.as_str())
                .collect::<HashSet<_>>();
            let mut others = BTreeMap::new();
            visit_rows(original, &plan, &old, |name, module, status, row| {
                if required.remove(name) {
                    let before = &selection.rows[name];
                    ensure!(
                        status == 0
                            && row["module"] == module
                            && before["module"] == module
                            && history::axioms(row)? == history::axioms(before)?,
                        "changed original result for {name}"
                    );
                } else if status == 0 {
                    ensure!(
                        row["module"] == module,
                        "changed original module for {name}"
                    );
                    others.insert(name.to_owned(), row.clone());
                }
                Ok(())
            })?;
            ensure!(
                required.is_empty(),
                "missing original result in batch {index}"
            );
            if explicit.is_none()
                && let Some((exe, budget)) = selected
            {
                if old["roots"] == old["accepted"] {
                    let path = root.join("history");
                    history(config, catalog, &path, &[source.into()])?;
                    let target = Frozen {
                        budget: *budget,
                        size: 2000,
                        tools: frozen.tools.clone(),
                        ..frozen
                    };
                    let fresh = !check.join("tools.lock").try_exists()?;
                    ensure!(
                        !fresh || !check.join("0000/summary.json").try_exists()?,
                        "missing review tools.lock"
                    );
                    let batches = target.plan(&path, &check, fresh)?;
                    ensure!(
                        batches.len() == 1
                            && fs::read(check.join("0000/roots.json"))?
                                == fs::read(original.join("roots.json"))?,
                        "changed review root order"
                    );
                    exe.run(&path, &check, &batches, *budget, 2000)?;
                } else {
                    reason = "incomplete_original";
                }
            }
            if explicit.is_some() || check.join("0000/summary.json").try_exists()? {
                let replay = evidence(explicit.unwrap_or(&check), original, &frozen, prior)?;
                for (name, previous) in others {
                    let result = &replay[&name];
                    if let Some(issue) = replay_issue(result, &previous)? {
                        additional.insert(name, json!({
                            "verdict":issue, "module":previous["module"], "previous_used":previous["used"],
                            "used":result["used"], "error":result["error"]
                        }));
                    }
                }
                observed = Some(replay);
            }
        }
        for case in group {
            let result = observed.as_ref().map(|m| &m[&case.name]);
            let verdict = if case.cumulative || result.is_some() {
                classify(&case, same, result, &selection.rows[&case.name])?
            } else if known && !same && case.other == "passed" {
                "paired_budget"
            } else {
                reason
            };
            *paired_counts.entry(case.other).or_default() += 1;
            *totals.entry(verdict).or_default() += 1;
            *counters.entry(verdict).or_default() += 1;
            serde_json::to_writer(
                &mut writer,
                &json!({"name":case.name,"batch":case.current,"accepted_batch":index,
                "verdict":verdict,"paired":case.other,"replay_error":result.map(|row|&row["error"])}),
            )?;
            writeln!(writer)?;
        }
        by_batch.insert(
            index,
            json!({"counts":counters,"path":source,"budget":prior,"additional_replay_issues":additional}),
        );
    }
    writer.flush()?;
    drop(writer);
    rows.persist(out.join("review.ndjson"))?;
    let summary = json!({"counts":totals,"batches":by_batch,"plan":lock, "paired_budget":other_budget, "paired_counts":paired_counts});
    atomic(
        &out.join("review.json"),
        &serde_json::to_vec_pretty(&summary)?,
    )?;
    println!("{}", summary["counts"]);
    Ok(())
}
