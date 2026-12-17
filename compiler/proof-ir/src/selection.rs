//! Expand a root selection before applying the ordinary load and kernel limits.
use super::*;
use std::path::Path;

pub(super) fn check(path: &str, options: &[String], formal: &mut Formal) -> Result<usize> {
    let mut names = vec![];
    let mut manifest = None;
    let mut limits = LoadLimits::default();
    let mut args = options.iter();
    let directory = Path::new(path).is_dir();
    let indexed = directory || path.ends_with(".airpi");
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--roots" => {
                anyhow::ensure!(manifest.is_none(), "duplicate --roots");
                manifest = Some(RootManifest::open(
                    args.next().context("missing root manifest")?,
                )?);
            }
            "--max-load-bytes" if indexed => {
                limits.bytes = args.next().context("missing load budget")?.parse()?
            }
            "--max-records" if indexed => {
                limits.records = args.next().context("missing record budget")?.parse()?
            }
            _ => names.push(arg.clone()),
        }
    }
    if let Some(plan) = &manifest {
        anyhow::ensure!(
            names.is_empty(),
            "cannot combine --roots with declaration arguments"
        );
        names.extend(plan.entries().map(|(name, _)| name.to_owned()));
    }
    anyhow::ensure!(!names.is_empty(), "expected at least one root");
    if directory {
        let plan = manifest
            .as_ref()
            .context("checking a directory requires --roots")?;
        return check_directory(Path::new(path), plan, limits, formal);
    }
    if indexed {
        let index = Bundle::open(path).inspect_err(|e| report(&names, e, formal))?;
        return Ok(check_index(
            path,
            &index,
            &names,
            limits,
            manifest.as_ref(),
            formal,
        ));
    }
    let start = Instant::now();
    let data = match &manifest {
        Some(plan) => plan.read_source(path),
        None => Pending::open(path),
    }
    .inspect_err(|e| report(&names, e, formal))?;
    Ok(check_roots(path, &data, &names, start.elapsed(), formal))
}

fn report(names: &[String], error: &anyhow::Error, formal: &Formal) {
    for name in names {
        formal.rejected(name, error);
    }
}

fn check_index(
    path: &str,
    index: &Bundle,
    names: &[String],
    limits: LoadLimits,
    manifest: Option<&RootManifest>,
    formal: &mut Formal,
) -> usize {
    index
        .batches(names, limits)
        .into_iter()
        .map(|batch| check_batch(path, index, &batch, limits, manifest, formal))
        .sum()
}

// Only resolve the content-addressed, single-component files emitted by
// --bundle. Failure to open one module must not suppress the other reports.
fn check_directory(
    dir: &Path,
    plan: &RootManifest,
    limits: LoadLimits,
    formal: &mut Formal,
) -> Result<usize> {
    let config = std::fs::read_to_string(dir.join("AirR.toml"))?;
    let package: toml::Table = toml::from_str(&config)?;
    let modules = package
        .get("proof")
        .and_then(|p| p.get("modules"))
        .and_then(toml::Value::as_table)
        .context("missing [proof.modules]")?;
    let mut groups = indexmap::IndexMap::<&str, Vec<String>>::new();
    for (name, module) in plan.entries() {
        groups.entry(module).or_default().push(name.into());
    }
    let mut rejected = 0;
    for (module, names) in groups {
        if formal.totals.exhausted.is_some() {
            rejected += formal.untested(&names);
            continue;
        }
        let open = || -> Result<Bundle> {
            let file = modules
                .get(module)
                .and_then(toml::Value::as_str)
                .context("missing proof module")?;
            anyhow::ensure!(
                file.strip_suffix(".airpi")
                    .is_some_and(|s| s.len() == 64 && s.bytes().all(|c| c.is_ascii_hexdigit())),
                "invalid module index filename"
            );
            Bundle::open(dir.join(file))
        };
        match open() {
            Ok(index) => {
                rejected += check_index(module, &index, &names, limits, Some(plan), formal)
            }
            Err(error) => {
                report(&names, &error, formal);
                eprintln!("{module}: {error:#}");
                rejected += names.len();
            }
        }
    }
    Ok(rejected)
}

// Batches use disjoint ID spaces. Carry only the bill, never a proof,
// checked instance or authorization. Memory is a peak, not cumulative.
#[derive(Clone, Default, serde::Serialize)]
pub(super) struct Totals {
    batches: usize,
    usage: LibraryUsage,
    pub(super) exhausted: Option<Limit>,
    pub(super) untested: usize,
}

impl Totals {
    pub(super) fn remaining(&self, mut b: LibraryBudget) -> LibraryBudget {
        b.total_frames = b.total_frames.saturating_sub(self.usage.executed.frames);
        b.total_terms = b.total_terms.saturating_sub(self.usage.executed.terms);
        b.instances = b.instances.saturating_sub(self.usage.instances);
        b.visits = b.visits.saturating_sub(self.usage.visits);
        b
    }

    pub(super) fn record(&mut self, usage: LibraryUsage) {
        self.batches += 1;
        let old = &mut self.usage;
        old.executed = old.executed + usage.executed;
        old.instances += usage.instances;
        old.instance_hits += usage.instance_hits;
        old.visits += usage.visits;
        old.arena_bytes = old.arena_bytes.max(usage.arena_bytes);
        old.retained_terms = old.retained_terms.max(usage.retained_terms);
        old.term_capacity = old.term_capacity.max(usage.term_capacity);
        old.universe_nodes += usage.universe_nodes;
        old.committed += usage.committed;
    }
}

impl Formal {
    pub(super) fn untested(&mut self, names: &[String]) -> usize {
        self.totals.untested += names.len();
        for name in names {
            let error = anyhow::anyhow!("library budget exhausted");
            let mut row = AxiomReport::rejected(self.policy.clone(), name, &error);
            row.status = "untested";
            row.blocker = None;
            row.limit = self.totals.exhausted;
            self.emit(&row);
            eprintln!("{name}: untested, library budget exhausted");
        }
        names.len()
    }
}
