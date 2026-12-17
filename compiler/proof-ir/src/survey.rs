//! Count the first failed call per theorem. Keys are environment-local
//! declaration IDs, never substrings of diagnostic messages.
use airr_proof_ir::{Kind, LibraryBudget, Limit, NameId, Pending, Profile};
use anyhow::{Context, Result, bail, ensure};
use std::{
    cmp::Reverse,
    collections::{BTreeMap, HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader},
    sync::atomic::{AtomicUsize, Ordering},
    thread,
    time::Instant,
};

type Key = (NameId, &'static str);

// Dependencies scheduled before admission do not consume the local
// call stack. Mark where the measured suffix starts in the full path.
fn depth_start(len: usize, limit: Option<Limit>) -> Option<usize> {
    let l = limit.filter(|l| l.resource == "depth")?;
    len.checked_sub(l.used)
}
struct Blocker {
    count: usize,
    index: usize,
    path: Vec<NameId>,
    cached_tail: Vec<NameId>,
    cause: String,
    limit: Option<Limit>,
    limits: BTreeMap<String, usize>,
}

fn classify(cause: &str) -> &'static str {
    if cause.contains("axiom forbidden") {
        "axiom policy"
    } else if cause.contains("limit exceeded") {
        "resource limit"
    } else if cause == "missing target dependency"
        || cause.starts_with("missing quotient primitive")
        || cause.starts_with("missing Nat")
    {
        "missing dependency"
    } else if cause.contains("unsupported") {
        "unsupported"
    } else if cause.contains("family")
        || cause.contains("field")
        || cause.contains("recursor")
        || cause.contains("constructor")
        || cause.contains("computation rule")
    {
        "schema mismatch"
    } else {
        "other rejection"
    }
}

#[derive(Default)]
struct Survey {
    blockers: HashMap<Key, Blocker>,
    first: BTreeMap<&'static str, (usize, String)>,
    outcomes: Vec<(usize, Option<Key>)>,
    uses: HashMap<usize, Vec<String>>,
    combinations: BTreeMap<Vec<String>, usize>,
    untested: Vec<usize>,
}

impl Survey {
    fn rejection(
        &mut self,
        index: usize,
        path: &[NameId],
        e: anyhow::Error,
        limit: Option<Limit>,
    ) -> Key {
        let cause = e.root_cause().to_string();
        let reason = classify(&cause);
        let key = (*path.last().unwrap(), reason);
        self.first
            .entry(reason)
            .or_insert_with(|| (index, format!("{e:#}")));
        self.record(key, 1, index, path, &cause, limit);
        if reason == "resource limit" {
            let b = self.blockers.get_mut(&key).unwrap();
            *b.limits.entry(cause).or_default() += 1;
        }
        key
    }

    fn record(
        &mut self,
        key: Key,
        n: usize,
        index: usize,
        path: &[NameId],
        cause: &str,
        limit: Option<Limit>,
    ) {
        let entry = self.blockers.entry(key).or_insert_with(|| Blocker {
            count: 0,
            index,
            path: path.to_vec(),
            cached_tail: vec![],
            cause: cause.into(),
            limit,
            limits: BTreeMap::new(),
        });
        entry.count += n;
        if (path.len(), index) < (entry.path.len(), entry.index) {
            entry.index = index;
            entry.path.clear();
            entry.path.extend_from_slice(path);
            entry.cause = cause.into();
            entry.limit = limit;
        }
    }

    fn merge(&mut self, other: Self) {
        for (key, b) in other.blockers {
            self.record(key, b.count, b.index, &b.path, &b.cause, b.limit);
            let merged = self.blockers.get_mut(&key).unwrap();
            if merged.index == b.index {
                merged.cached_tail = b.cached_tail;
            }
            for (cause, n) in b.limits {
                *merged.limits.entry(cause).or_default() += n;
            }
        }
        for (kind, example) in other.first {
            if self.first.get(kind).is_none_or(|x| example.0 < x.0) {
                self.first.insert(kind, example);
            }
        }
        self.outcomes.extend(other.outcomes);
        self.uses.extend(other.uses);
        self.untested.extend(other.untested);
        for (used, count) in other.combinations {
            *self.combinations.entry(used).or_default() += count;
        }
    }
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(super) struct Resources {
    fill_gaps: bool,
    elapsed_ms: u64,
    peak_rss_kib: Option<u64>,
}

pub(super) fn run(path: &str, options: &[String]) -> Result<()> {
    let start = Instant::now();
    scan(path, options)?;
    report_resources(start, options.iter().any(|s| s == "--fill-gaps"))
}

pub(super) fn resources(start: Instant, fill_gaps: bool) -> Resources {
    // Include input loading and writing observations. VmHWM measures the
    // entire process, including all workers and the immutable environment.
    Resources {
        fill_gaps,
        elapsed_ms: start.elapsed().as_millis() as u64,
        peak_rss_kib: std::fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|s| {
                s.lines().find_map(|line| {
                    line.strip_prefix("VmHWM:")?
                        .split_whitespace()
                        .next()?
                        .parse()
                        .ok()
                })
            }),
    }
}

fn report_resources(start: Instant, fill_gaps: bool) -> Result<()> {
    println!(
        "survey-resources {}",
        serde_json::to_string(&resources(start, fill_gaps))?
    );
    Ok(())
}

#[derive(Default)]
struct DiagnosticBatches {
    roots: Option<usize>,
    workers: Option<usize>,
}

impl DiagnosticBatches {
    fn set(&mut self, flag: &str, value: Option<&String>) -> Result<()> {
        let n = value
            .with_context(|| format!("missing {flag} value"))?
            .parse::<usize>()?;
        match flag {
            "--batch-workers" => {
                ensure!(self.workers.is_none(), "duplicate --batch-workers");
                ensure!((1..=8).contains(&n), "expected 1 to 8 batch workers");
                self.workers = Some(n);
            }
            "--batch-roots" => {
                ensure!(self.roots.is_none(), "duplicate --batch-roots");
                ensure!(n > 0, "expected positive --batch-roots");
                self.roots = Some(n);
            }
            _ => bail!("unknown diagnostic option {flag}"),
        }
        Ok(())
    }

    fn validate(&self) -> Result<()> {
        ensure!(
            self.workers.is_none() || self.roots.is_some(),
            "--batch-workers requires --batch-roots"
        );
        Ok(())
    }
}

fn scan(path: &str, options: &[String]) -> Result<()> {
    let (mut list, mut all, mut outcomes) = (false, false, false);
    let shared = options.iter().any(|s| s == "--library");
    let mut compatible = false;
    let mut batches = DiagnosticBatches::default();
    let mut gaps = None;
    let mut budget = LibraryBudget::default();
    let mut options = options.iter();
    while let Some(opt) = options.next() {
        match opt.as_str() {
            "--list-checked" => list = true,
            "--blockers" => all = true,
            "--outcomes" => outcomes = true,
            "--library" => (),
            "--lean-compatible" if shared => compatible = true,
            "--fill-gaps" if shared => {
                ensure!(gaps.is_none(), "duplicate --fill-gaps");
                gaps = Some(options.next().context("missing prior survey")?);
            }
            "--batch-workers" | "--batch-roots" if shared => {
                batches.set(opt, options.next())?;
            }
            _ if shared => budget_option(&mut budget, opt, options.next())?,
            _ => bail!("unknown survey option {opt}"),
        }
    }
    batches.validate()?;
    let DiagnosticBatches {
        roots: batch_roots,
        workers: batch_workers,
    } = batches;
    ensure!(
        gaps.is_none()
            || (outcomes && batch_roots.is_some() && batch_workers.is_none() && !list && !all),
        "--fill-gaps requires --outcomes and --batch-roots, without --batch-workers, --list-checked or --blockers"
    );
    let start = Instant::now();
    let env = Pending::open(path)?;
    let elapsed = start.elapsed();
    let stats = env.statistics();
    let roots = env
        .declarations()
        .filter(|d| matches!(d.kind, Kind::Theorem { .. }))
        .map(|d| d.name)
        .collect::<Vec<_>>();
    println!(
        "pending import {elapsed:?}, {} declarations, {} theorems, {} expressions, max depth {}",
        stats.declarations,
        roots.len(),
        stats.expressions,
        stats.max_depth
    );
    let next = AtomicUsize::new(0);
    let start = Instant::now();
    let mut workers = if shared {
        1
    } else {
        thread::available_parallelism()?.get().min(8)
    };
    let mut total = Survey::default();
    let policy = if compatible {
        "Lean Compatible"
    } else {
        "AirR Strict"
    };
    let allowed: &[&str] = if compatible {
        &["propext", "Classical.choice", "Quot.sound"]
    } else {
        &[]
    };
    if shared {
        ensure!(
            !compatible || !list,
            "compatible survey only produces diagnostics"
        );
        let policy_row = serde_json::json!({"name":policy,"allowed":allowed});
        println!("policy {policy_row}");
        println!("budget {}", serde_json::to_string(&budget)?);
        if let Some(previous) = gaps {
            return fill_gaps(
                previous,
                &env,
                &roots,
                budget,
                allowed,
                policy_row,
                batch_roots.unwrap(),
            );
        }
        // Explicit independent diagnostic requests only. A failed request
        // never retries a root or supplies evidence to another batch.
        let size = batch_roots.unwrap_or(roots.len().max(1));
        let scan = |start: usize, chunk: &[NameId]| -> Result<_> {
            let mut total = Survey::default();
            let mut library = env.diagnostic_survey(budget, allowed)?;
            for (offset, &id) in chunk.iter().enumerate() {
                let index = start + offset;
                if library.exhausted().is_some() {
                    total.untested.extend(index..start + chunk.len());
                    break;
                }
                let failure = library
                    .observe(id)
                    .map(|used| {
                        *total.combinations.entry(used.clone()).or_default() += 1;
                        if outcomes && !used.is_empty() {
                            total.uses.insert(index, used);
                        }
                    })
                    .err()
                    .map(|e| {
                        let key = total.rejection(
                            index,
                            library.last_active_path(),
                            e,
                            library.last_limit(),
                        );
                        let sample = total.blockers.get_mut(&key).unwrap();
                        if sample.index == index {
                            sample.cached_tail = library.last_cached_tail().to_vec();
                        }
                        key
                    });
                if outcomes || list && failure.is_none() {
                    total.outcomes.push((index, failure));
                }
            }
            Ok((total, library.usage()))
        };
        // Join in export order. Workers share only immutable input, each
        // independent diagnostic request has the printed budget.
        let mut chunks = roots.chunks(size).enumerate().peekable();
        while chunks.peek().is_some() {
            let width = super::parallel::workers(batch_workers.unwrap_or(1), budget.arena_bytes);
            thread::scope(|scope| -> Result<()> {
                let handles = chunks
                    .by_ref()
                    .take(width)
                    .map(|(i, chunk)| {
                        let start = i * size;
                        (start, chunk.len(), scope.spawn(move || scan(start, chunk)))
                    })
                    .collect::<Vec<_>>();
                workers = workers.max(handles.len());
                for (start, len, handle) in handles {
                    let (part, usage) = handle.join().unwrap()?;
                    if batch_roots.is_some() {
                        println!(
                            "survey-batch {start} {len} untested {}",
                            part.untested.len()
                        );
                    }
                    println!("library {}", serde_json::to_string(&usage)?);
                    total.merge(part);
                }
                Ok(())
            })?;
        }
        for (used, count) in total.combinations {
            println!(
                "combination {}",
                serde_json::json!({"used":used,"roots":count})
            );
        }
    } else {
        thread::scope(|scope| {
            let worker = || {
                let mut survey = Survey::default();
                let mut path = vec![];
                loop {
                    let offset = next.fetch_add(128, Ordering::Relaxed);
                    if offset >= roots.len() {
                        break;
                    }
                    let mut checker = env.checker();
                    for (i, &id) in roots[offset..].iter().take(128).enumerate() {
                        let index = offset + i;
                        let failure =
                            checker
                                .check_theorem_with_path(id, &mut path)
                                .err()
                                .map(|e| {
                                    if path.is_empty() {
                                        path.push(id);
                                    }
                                    survey.rejection(index, &path, e, checker.last_limit())
                                });
                        if outcomes || list && failure.is_none() {
                            survey.outcomes.push((index, failure));
                        }
                    }
                }
                survey
            };
            let threads = (0..workers)
                .map(|_| scope.spawn(worker))
                .collect::<Vec<_>>();
            for handle in threads {
                total.merge(handle.join().unwrap());
            }
        });
    }
    let mut counts = BTreeMap::<_, usize>::new();
    for (&(_, reason), b) in &total.blockers {
        *counts.entry(reason).or_default() += b.count;
    }
    let failed = counts.values().sum::<usize>();
    let untested = total.untested;
    let skipped = untested.len();
    println!(
        "kernel {:?}, {workers} workers, {}/{} checked, {}, {skipped} untested",
        start.elapsed(),
        roots.len() - failed - skipped,
        roots.len(),
        if compatible {
            policy
        } else {
            "no axioms allowed"
        }
    );
    for (reason, count) in counts {
        println!("{reason}: {count}, first {}", total.first[reason].1);
    }
    let mut limits = BTreeMap::<_, usize>::new();
    for b in total.blockers.values() {
        for (cause, n) in &b.limits {
            *limits.entry(cause).or_default() += n;
        }
    }
    for (cause, n) in limits {
        println!("  {cause}: {n}");
    }
    let declarations = total
        .blockers
        .keys()
        .map(|k| k.0)
        .collect::<HashSet<_>>()
        .len();
    let mut blockers = total.blockers.into_iter().collect::<Vec<_>>();
    blockers.sort_unstable_by_key(|(_, b)| (Reverse(b.count), b.index));
    println!(
        "{declarations} failed declarations, {} blocker groups, {failed} rejected roots",
        blockers.len()
    );
    for ((id, reason), b) in blockers.into_iter().take(if all { usize::MAX } else { 20 }) {
        let path = b
            .path
            .iter()
            .chain(&b.cached_tail)
            .map(|&n| env.display_name(n))
            .collect::<Vec<_>>();
        println!(
            "blocker {}",
            serde_json::json!({
                "declaration": env.display_name(id),
                "line": env.declaration(id).unwrap().line,
                "kind": reason,
                "roots": b.count,
                "path": path,
                "depth_start": depth_start(path.len(), b.limit),
                "cached_tail": &path[b.path.len()..],
                "cause": b.cause,
                "limit": b.limit,
                "limits": b.limits,
                "root_line": env.declaration(roots[b.index]).unwrap().line,
            })
        );
    }
    if outcomes {
        total.outcomes.extend(
            untested
                .into_iter()
                .map(|i| (i, Some((roots[i], "untested")))),
        );
    }
    total.outcomes.sort_unstable_by_key(|x| x.0);
    for (index, failure) in total.outcomes {
        let id = roots[index];
        let name = env.display_name(id);
        if outcomes {
            let at = env.declaration(id).unwrap().line;
            let issue = failure
                .map(|(n, kind)| (env.declaration(n).unwrap().line, env.display_name(n), kind));
            println!("outcome {}", serde_json::to_string(&(at, &name, issue))?);
            if shared {
                let used = failure
                    .is_none()
                    .then(|| total.uses.remove(&index).unwrap_or_default());
                println!("used {}", serde_json::to_string(&(at, used))?);
            }
        }
        if list && failure.is_none() {
            let kind = if env.find(&name).is_some_and(|d| d.name == id) {
                "checked"
            } else {
                "structured"
            };
            println!("{kind} {}", serde_json::to_string(&name)?);
        }
    }
    Ok(())
}

// Reports only describe observations. This path has no checker or cache.
pub(super) type Outcome = (u64, String, Option<(u64, String, String)>);

pub(super) fn parse_used(row: &str, at: u64, passed: bool) -> Result<Option<Vec<String>>> {
    let (id, used): (u64, Option<Vec<String>>) =
        serde_json::from_str(row.strip_prefix("used ").context("expected used row")?)?;
    ensure!(
        id == at && passed == used.is_some(),
        "inconsistent outcome at {at}"
    );
    Ok(used)
}

// Older reports and the independent checker omit the "used" rows.
type Observation = (Outcome, Option<Vec<String>>);

// A combined diagnostic report is useful for comparisons and scheduling.
// No row from the old report ever enters the checker. A gap starts with
// the root that exhausted the previous ledger, not its first skipped sibling.
fn fill_gaps(
    previous: &str,
    env: &Pending,
    roots: &[NameId],
    budget: LibraryBudget,
    allowed: &[&str],
    policy: serde_json::Value,
    size: usize,
) -> Result<()> {
    let mut header = BufReader::new(File::open(previous)?).lines();
    ensure!(
        header
            .next()
            .transpose()?
            .is_some_and(|s| s.starts_with("pending import ")),
        "missing pending import"
    );
    let mut read = |prefix: &str| -> Result<serde_json::Value> {
        let line = header.next().context("incomplete survey header")??;
        Ok(serde_json::from_str(
            line.strip_prefix(prefix).context("invalid survey header")?,
        )?)
    };
    ensure!(read("policy ")? == policy, "different survey policy");
    let mut prior = read("budget ")?;
    if let Some(obj) = prior.as_object_mut() {
        // Old reports printed the requested limits before the kernel
        // silently capped them. They cannot establish a higher budget.
        if !obj.contains_key("expansion") {
            let defaults = LibraryBudget::default();
            ensure!(
                budget.local_frames <= defaults.local_frames
                    && budget.local_terms <= defaults.local_terms,
                "legacy survey did not enforce the requested limits"
            );
        }
        obj.entry("expansion")
            .or_insert(LibraryBudget::default().expansion.into());
    }
    ensure!(
        prior == serde_json::to_value(budget)?,
        "different survey budget"
    );

    let mut resources = vec![];
    let mut data = rows(previous, &mut resources)?
        .take(roots.len() + 1)
        .collect::<Result<Vec<_>>>()?;
    ensure!(data.len() == roots.len(), "different survey length");
    let mut ranges = Vec::<std::ops::Range<usize>>::new();
    for (i, ((at, name, issue), used)) in data.iter().enumerate() {
        let id = roots[i];
        ensure!(
            env.declaration(id).unwrap().line as u64 == *at && env.display_name(id) == *name,
            "different survey root at {i}"
        );
        ensure!(
            issue.is_none() == used.is_some(),
            "missing axiom set at {i}"
        );
        if issue.as_ref().is_some_and(|x| x.2 == "untested") {
            if let Some(tail) = ranges.last_mut().filter(|r| r.end == i) {
                tail.end += 1;
            } else {
                ensure!(
                    i > 0
                        && data[i - 1]
                            .0
                            .2
                            .as_ref()
                            .is_some_and(|x| x.2 == "resource limit"),
                    "untested without an exhausted root at {i}"
                );
                ranges.push(i - 1..i + 1);
            }
        }
    }
    ensure!(!ranges.is_empty(), "no untested roots");
    let mut revisited = 0;
    for range in ranges {
        for start in range.clone().step_by(size) {
            let end = start.saturating_add(size).min(range.end);
            let mut library = env.diagnostic_survey(budget, allowed)?;
            for i in start..end {
                let ((_, _, issue), used) = &mut data[i];
                match library.observe(roots[i]) {
                    Ok(axioms) => {
                        *issue = None;
                        *used = Some(axioms);
                    }
                    Err(e) => {
                        ensure!(
                            library.exhausted().is_none(),
                            "gap exhausted at {i}, reduce --batch-roots"
                        );
                        let id = library
                            .last_active_path()
                            .last()
                            .copied()
                            .unwrap_or(roots[i]);
                        *issue = Some((
                            env.declaration(id).unwrap().line as u64,
                            env.display_name(id),
                            classify(&e.root_cause().to_string()).into(),
                        ));
                    }
                }
            }
            println!("gap-batch {start} {}", end - start);
            println!("library {}", serde_json::to_string(&library.usage())?);
            revisited += end - start;
        }
    }
    let passed = data.iter().filter(|(_, used)| used.is_some()).count();
    // Keep the original process peak separate from the gap scan's peak.
    for measurement in resources {
        println!("survey-resources {}", serde_json::to_string(&measurement)?);
    }
    println!(
        "combined survey {revisited} revisited, {passed}/{} checked, 0 untested",
        data.len()
    );
    for (outcome, used) in data {
        println!("outcome {}", serde_json::to_string(&outcome)?);
        println!("used {}", serde_json::to_string(&(outcome.0, used))?);
    }
    Ok(())
}

fn rows<'a>(
    path: &str,
    resources: &'a mut Vec<Resources>,
) -> Result<impl Iterator<Item = Result<Observation>> + 'a> {
    let file = File::open(path).with_context(|| path.to_owned())?;
    let mut lines = BufReader::new(file).lines().peekable();
    Ok(std::iter::from_fn(move || {
        for line in lines.by_ref() {
            let line = match line {
                Ok(line) => line,
                Err(err) => return Some(Err(err.into())),
            };
            if let Some(s) = line.strip_prefix("survey-resources ") {
                match serde_json::from_str(s) {
                    Ok(record) => resources.push(record),
                    Err(e) => return Some(Err(e.into())),
                }
            } else if let Some(s) = line.strip_prefix("outcome ") {
                return Some((|| {
                    let outcome: Outcome = serde_json::from_str(s)?;
                    let used = if matches!(lines.peek(), Some(Ok(s)) if s.starts_with("used ")) {
                        parse_used(&lines.next().unwrap()?, outcome.0, outcome.2.is_none())?
                    } else {
                        None
                    };
                    Ok((outcome, used))
                })());
            }
        }
        None
    }))
}

#[derive(serde::Deserialize)]
pub(super) struct TrialRow {
    pub root: String,
    pub depth: usize,
    // Both keys must be present. Null distinguishes a failed trial from
    // a successful trial using no axioms.
    #[serde(deserialize_with = "serde::Deserialize::deserialize")]
    used: Option<Vec<String>>,
    #[serde(deserialize_with = "serde::Deserialize::deserialize")]
    pub error: Option<String>,
    #[serde(default)]
    pub untested: bool,
    blocker: Option<String>,
    limit: Option<TrialLimit>,
}

#[derive(serde::Deserialize)]
struct TrialLimit {
    resource: String,
}

pub(super) fn trial_rows(
    reader: impl BufRead,
    resources: &mut Vec<Resources>,
) -> impl Iterator<Item = Result<TrialRow>> {
    let mut seen = HashSet::new();
    reader.lines().filter_map(move |line| {
        let line = match line {
            Ok(line) => line,
            Err(error) => return Some(Err(error.into())),
        };
        if let Some(record) = line.strip_prefix("survey-resources ") {
            match serde_json::from_str(record) {
                Ok(record) => resources.push(record),
                Err(error) => return Some(Err(error.into())),
            }
            return None;
        }
        Some((|| {
            let row: TrialRow =
                serde_json::from_str(line.strip_prefix("trial ").context("expected trial")?)?;
            ensure!(
                row.error.is_some() != row.used.is_some() && (!row.untested || row.error.is_some()),
                "inconsistent trial for {}",
                row.root
            );
            ensure!(
                seen.insert(row.root.clone()),
                "duplicate trial for {}",
                row.root
            );
            Ok(row)
        })())
    })
}

// Trial reports lack source line numbers. Compare only reports with the
// exact same ordered roots. Never feed their positions to gap filling.
fn comparison_rows<'a>(
    path: &str,
    resources: &'a mut Vec<Resources>,
    focused: bool,
) -> Result<Box<dyn Iterator<Item = Result<Observation>> + 'a>> {
    if !focused {
        return Ok(Box::new(rows(path, resources)?));
    }
    let input = BufReader::new(File::open(path)?);
    Ok(Box::new(trial_rows(input, resources).enumerate().map(
        |(i, row)| {
            let row = row?;
            let issue = row.error.as_deref().map(|message| {
                let cause = if row.untested {
                    "untested".to_owned()
                } else {
                    row.limit
                        .map_or_else(|| classify(message).to_owned(), |l| l.resource)
                };
                (0, row.blocker.unwrap_or_default(), cause)
            });
            Ok(((i as u64 + 1, row.root, issue), row.used))
        },
    )))
}

pub(super) fn compare(before: &str, after: &str, focused: bool) -> Result<()> {
    let (mut original, mut updated) = (vec![], vec![]);
    let mut current = comparison_rows(after, &mut updated, focused)?;
    let (mut n, mut last, mut gained, mut lost, mut changed) = (0, 0, 0, 0, 0);
    let mut first_loss = None;
    let (mut compared, mut changed_axioms, mut missing_axioms) = (0, 0, 0);
    // Missing historical data (null) is distinct from a checked proof that
    // uses no axioms ([]). Count only pairs for which both roots were tested.
    let mut combinations = BTreeMap::<Option<Vec<String>>, [usize; 4]>::new();
    let mut passed = [0usize; 2];
    let mut untested = [0; 2];
    let mut incomparable = 0;
    for row in comparison_rows(before, &mut original, focused)? {
        let ((at, root, old), old_used) = row?;
        let ((line, name, new), new_used) = current
            .next()
            .context("missing outcome in second survey")??;
        ensure!(
            at > last && line == at && root == name,
            "different or unordered survey roots at {at}: {root}"
        );
        last = at;
        n += 1;
        let missing =
            [&old, &new].map(|issue| issue.as_ref().is_some_and(|row| row.2 == "untested"));
        passed[0] += usize::from(old.is_none());
        passed[1] += usize::from(new.is_none());
        if missing[0] || missing[1] {
            untested[0] += usize::from(missing[0]);
            untested[1] += usize::from(missing[1]);
            incomparable += 1;
            continue;
        }
        match (&old, &new) {
            (None, Some(_)) => {
                lost += 1;
                let counts = combinations.entry(old_used).or_default();
                counts[0] += 1;
                counts[3] += 1;
                first_loss.get_or_insert((at, name, new));
            }
            (None, None) => {
                if let (Some(a), Some(b)) = (&old_used, &new_used) {
                    compared += 1;
                    changed_axioms += usize::from(a != b);
                } else {
                    missing_axioms += 1;
                }
                combinations.entry(old_used).or_default()[0] += 1;
                combinations.entry(new_used).or_default()[1] += 1;
            }
            (Some(_), None) => {
                gained += 1;
                let counts = combinations.entry(new_used).or_default();
                counts[1] += 1;
                counts[2] += 1;
            }
            (Some(_), Some(_)) if old != new => changed += 1,
            _ => {}
        }
    }
    ensure!(n > 0, "missing outcomes or trials");
    ensure!(
        current.next().transpose()?.is_none(),
        "extra outcome in second survey"
    );
    drop(current);
    if !original.is_empty() || !updated.is_empty() {
        println!(
            "resource-comparison {}",
            serde_json::json!({"before":original, "after":updated})
        );
    }
    println!("{n} roots, {gained} newly checked, {lost} regressions, {changed} changed blockers");
    println!(
        "coverage {}/{n} ({:.2}%) before, {}/{n} ({:.2}%) after",
        passed[0],
        100.0 * passed[0] as f64 / n as f64,
        passed[1],
        100.0 * passed[1] as f64 / n as f64,
    );
    println!(
        "{incomparable} incomparable, {} before and {} after untested",
        untested[0], untested[1]
    );
    println!(
        "{compared} axiom sets compared, {changed_axioms} changed, {missing_axioms} unavailable"
    );
    if let Some(row) = first_loss {
        println!("first regression {}", serde_json::to_string(&row)?);
    }
    for (used, [before, after, gained, lost]) in combinations {
        println!(
            "axiom-comparison {}",
            serde_json::json!({"used":used, "before":before, "after":after, "gained":gained, "lost":lost})
        );
    }
    Ok(())
}

pub(super) fn budget_option(
    budget: &mut LibraryBudget,
    flag: &str,
    value: Option<&String>,
) -> Result<()> {
    let target = match flag {
        "--total-frames" => &mut budget.total_frames,
        "--total-terms" => &mut budget.total_terms,
        "--instances" => &mut budget.instances,
        "--visits" => &mut budget.visits,
        "--arena-bytes" => &mut budget.arena_bytes,
        _ => return budget.set_local(flag, value.context("missing library budget value")?),
    };
    *target = value
        .context("missing library budget value")?
        .parse()
        .with_context(|| format!("invalid {flag}"))?;
    budget.validate()
}

pub(super) struct Compatibility<'a> {
    pub(super) resources: bool,
    budget: LibraryBudget,
    batches: DiagnosticBatches,
    compare: bool,
    allow: Vec<&'a str>,
    load: Vec<String>,
    roots: &'a [String],
}

impl<'a> Compatibility<'a> {
    pub(super) fn parse(path: &str, args: &'a [String]) -> Result<Self> {
        let mut budget = LibraryBudget::default();
        let mut resources = false;
        let mut compare = false;
        let mut batches = DiagnosticBatches::default();
        let mut allow = vec![];
        let mut load = vec![];
        let mut args = args.iter();
        while let Some(flag) = args.as_slice().first().filter(|f| f.starts_with("--")) {
            args.next();
            if flag == "--resources" {
                ensure!(!resources, "duplicate --resources");
                resources = true;
            } else if matches!(flag.as_str(), "--batch-workers" | "--batch-roots") {
                batches.set(flag, args.next())?;
            } else if flag == "--compare-generics" {
                ensure!(!compare, "duplicate --compare-generics");
                compare = true;
            } else if flag == "--allow-axiom" {
                allow.push(args.next().context("missing standard axiom")?.as_str());
            } else if flag == "--load-root" {
                ensure!(
                    std::path::Path::new(path)
                        .extension()
                        .is_some_and(|s| s == "airpi"),
                    "--load-root requires a bundle index"
                );
                load.push(args.next().context("missing bundle root")?.clone());
            } else {
                budget_option(&mut budget, flag, args.next())?;
            }
        }
        let roots = args.as_slice();
        ensure!(!roots.is_empty(), "expected at least one declaration");
        batches.validate()?;
        Ok(Self {
            resources,
            budget,
            batches,
            compare,
            allow,
            load,
            roots,
        })
    }

    // Public entry points select the visible bundle closure, even when
    // the requested trial itself names a private dependency.
    pub(super) fn selection(&self) -> &[String] {
        if self.load.is_empty() {
            self.roots
        } else {
            &self.load
        }
    }

    pub(super) fn run(
        &self,
        env: &Pending,
        mut output: impl FnMut(airr_proof_ir::Trial) -> Result<()>,
    ) -> Result<usize> {
        let names = self.roots.iter().map(String::as_str).collect::<Vec<_>>();
        let mut failed = 0;
        let mut chunks = names
            .chunks(self.batches.roots.unwrap_or(names.len()))
            .peekable();
        // Exactly one fresh ledger per explicit chunk. Preserve CLI order even
        // when an earlier batch is slow or runs out of budget before its end.
        let scan = |part: &[&str]| {
            env.compatibility_with_generics(self.budget, &self.allow, part, self.compare)
        };
        let mut emit = |rows: Vec<airr_proof_ir::Trial>| -> Result<()> {
            for row in rows {
                failed += usize::from(row.error.is_some());
                output(row)?;
            }
            Ok(())
        };
        while let Some(first) = chunks.next() {
            let width = super::parallel::workers(
                self.batches.workers.unwrap_or(1),
                self.budget.arena_bytes,
            );
            if width == 1 || chunks.peek().is_none() {
                emit(scan(first)?)?;
                continue;
            }
            thread::scope(|scope| -> Result<()> {
                let handles = chunks
                    .by_ref()
                    .take(width - 1)
                    .map(|part| scope.spawn(move || scan(part)))
                    .collect::<Vec<_>>();
                emit(scan(first)?)?;
                for handle in handles {
                    emit(handle.join().unwrap()?)?;
                }
                Ok(())
            })?;
        }
        Ok(failed)
    }
}

pub(super) fn compatibility(path: &str, args: &[String]) -> Result<()> {
    let start = Instant::now();
    let request = Compatibility::parse(path, args)?;
    let env = Pending::open_roots(path, request.selection())?;
    let failed = request.run(&env, |row| {
        println!("trial {}", serde_json::to_string(&row)?);
        Ok(())
    })?;
    if request.resources {
        report_resources(start, false)?;
    }
    ensure!(failed == 0, "{failed} compatibility checks failed");
    Ok(())
}

pub(super) fn library(path: &str, args: &[String]) -> Result<()> {
    let mut budget = LibraryBudget::default();
    let mut args = args.iter();
    while let Some(flag) = args.as_slice().first().filter(|f| f.starts_with("--")) {
        args.next();
        budget_option(&mut budget, flag, args.next())?;
    }
    let args = args.as_slice();
    ensure!(!args.is_empty(), "expected at least one declaration");
    profile(path, args, Some(budget))
}

pub(super) fn profile(path: &str, names: &[String], budget: Option<LibraryBudget>) -> Result<()> {
    let env = Pending::open_roots(path, names)?;
    let mut checker = env.checker();
    let mut library = budget.map(|b| env.library(b));
    if let Some(lib) = &library {
        println!("budget {}", serde_json::to_string(&lib.budget())?);
    }
    let mut failed = 0;
    for name in names {
        let root = env
            .diagnostic_root(name)
            .with_context(|| format!("unknown declaration {name}"))?
            .name;
        let mut report = Profile::default();
        let result = if let Some(lib) = &mut library {
            lib.profile(root, &mut report)
        } else {
            checker.profile(root, &mut report)
        };
        failed += usize::from(result.is_err());
        let mut rows = report.declarations.iter().collect::<Vec<_>>();
        rows.sort_by_key(|(id, _)| env.declaration(**id).unwrap().line);
        for (&id, cost) in rows {
            println!(
                "cost {}",
                serde_json::json!({
                    "root": name, "name": env.display_name(id),
                    "line": env.declaration(id).unwrap().line,
                    "direct": report.direct.contains(&id), "cost": cost,
                })
            );
        }
        let own = report.declarations.get(&root).copied().unwrap_or_default();
        let deps = report.dependencies(root);
        println!(
            "profile {}",
            serde_json::json!({
                "root": name, "checked": result.is_ok(), "own": own, "dependencies": deps,
                "dependency_count":result.as_ref().ok().map(|c|c.dependencies().count()),
                "library":library.as_ref().map(|lib|lib.usage()),
                "depth": report.depth, "new_universe_nodes": report.level_nodes,
                "arena_bytes": report.arena_bytes, "limit": report.limit,
                "failure": report.failure,
                "path": report.path.iter().map(|&n| env.display_name(n)).collect::<Vec<_>>(),
                "depth_start": depth_start(report.path.len(), report.limit),
                "cached_tail": library.as_ref().map(|l|l.last_cached_tail().iter().map(|&n|env.display_name(n)).collect::<Vec<_>>()),
                "error": result.err().map(|e| e.root_cause().to_string()),
            })
        );
    }
    ensure!(failed == 0, "{failed} declaration(s) rejected");
    Ok(())
}
