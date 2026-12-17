//! Optional package index above v1. A fragment contains declarations used
//! by exactly the same roots, from one originating module. Byte chunks can
//! be shared by multiple indexes. A chunk is never an importable module.
use super::*;
mod batch;
mod manifest;
mod repartition;
use anyhow::bail;
pub use batch::LoadLimits;
pub use manifest::{BundleOrigins, RootManifest};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io::Write;

const PREFIX: &[u8; 8] = b"AIRRIDX\0";

pub struct BundleInput {
    pub module: String,
    pub path: PathBuf,
    pub exports: Vec<String>,
}

#[derive(Debug, Default)]
pub struct BundleStats {
    pub roots: usize,
    pub declarations: usize,
    pub shared: usize,
    pub chunks: usize,
    pub bytes: usize,
    pub reused_bytes: usize,
    pub index_bytes: usize,
    pub reused_index_bytes: usize,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Index {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    source_sha256: Option<String>,
    #[serde(default)]
    string_dependencies: bool,
    metadata: Metadata,
    capacity: usize,
    fragments: Vec<Fragment>,
    roots: BTreeMap<String, Root>,
}

#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Hash)]
#[serde(deny_unknown_fields)]
struct Fragment {
    module: String,
    declarations: usize,
    #[serde(default)]
    expressions: usize,
    bytes: usize,
    chunks: Vec<Digest>,
}

impl Fragment {
    fn read<'a>(&self, dir: &Path, capacity: usize, bytes: &'a mut Vec<u8>) -> Result<&'a [u8]> {
        let mut offset = 0;
        for digest in &self.chunks {
            let path = part(dir, digest);
            let len = (self.bytes - offset).min(capacity);
            read_into(&path, len, bytes, offset)
                .with_context(|| format!("{}: {}", self.module, path.display()))?;
            ensure!(
                sha(&bytes[offset..offset + len]) == *digest,
                "{}: chunk SHA-256 mismatch",
                path.display()
            );
            offset += len;
        }
        Ok(&bytes[..offset])
    }

    fn decode(
        &self,
        i: usize,
        bytes: &[u8],
        decoder: &mut Decoder,
        records: usize,
    ) -> Result<std::ops::Range<usize>> {
        let prior = decoder.tables().declarations.len();
        let before = decoder.tables().exprs.len();
        decoder
            .fragment(bytes, records)
            .with_context(|| format!("{}: fragment {i}", self.module))?;
        let total = decoder.tables().declarations.len();
        ensure!(
            total - prior == self.declarations,
            "fragment {i} declaration count mismatch"
        );
        ensure!(
            self.expressions == 0 || decoder.tables().exprs.len() - before == self.expressions,
            "fragment {i} expression count mismatch"
        );
        ensure!(
            total <= records,
            "selected {total} declarations, limit {records}"
        );
        Ok(prior..total)
    }
}

#[derive(Serialize, Deserialize, Clone)]
#[serde(deny_unknown_fields)]
struct Root {
    module: String,
    transitive: Digest,
    fragments: Vec<usize>,
}

pub struct Bundle {
    dir: PathBuf,
    index: Index,
    pub directory_hash: Digest,
}

fn filename(hash: &Digest, ext: &str) -> String {
    use std::fmt::Write;
    let mut name = String::with_capacity(70);
    for b in hash {
        write!(name, "{b:02x}").unwrap();
    }
    format!("{name}.{ext}")
}

fn part(dir: &Path, hash: &Digest) -> PathBuf {
    dir.join("airp-parts").join(filename(hash, "part"))
}

fn read_into(path: &Path, len: usize, bytes: &mut Vec<u8>, offset: usize) -> Result<()> {
    let mut file = File::open(path)?;
    ensure!(
        file.metadata()?.len() == len as u64,
        "unexpected length for {}",
        path.display()
    );
    let end = offset.checked_add(len).context("chunk size overflow")?;
    if bytes.len() < end {
        bytes.resize(end, 0);
    }
    file.read_exact(&mut bytes[offset..end])?;
    Ok(())
}

fn read_exact(path: &Path, len: usize) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    read_into(path, len, &mut bytes, 0)?;
    Ok(bytes)
}

impl Bundle {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        let path = path.as_ref();
        Self::open_inner(path).with_context(|| format!("{}: proof index", path.display()))
    }

    fn open_inner(path: &Path) -> Result<Self> {
        let len = usize::try_from(fs::metadata(path)?.len())?;
        ensure!(
            (40..=DIRECTORY_LIMIT).contains(&len),
            "invalid proof index size"
        );
        let bytes = read_exact(path, len)?;
        ensure!(&bytes[..8] == PREFIX, "unknown proof index format");
        let directory_hash = sha(&bytes[40..]);
        ensure!(
            bytes[8..40] == directory_hash,
            "proof index SHA-256 mismatch"
        );
        let index: Index = serde_json::from_slice(&bytes[40..])?;
        ensure!(
            index.metadata.format.version == "3.1.0" && !index.roots.is_empty(),
            "invalid proof index metadata"
        );
        ensure!(
            (1..=FILE_LIMIT).contains(&index.capacity),
            "invalid chunk capacity"
        );
        let mut used = HashSet::new();
        for (name, root) in &index.roots {
            ensure!(
                !name.is_empty() && !root.fragments.is_empty(),
                "invalid root"
            );
            let mut last = None;
            for &i in &root.fragments {
                ensure!(
                    i < index.fragments.len() && last.is_none_or(|j| i > j),
                    "invalid fragment references for {name}"
                );
                used.insert(i);
                last = Some(i);
            }
        }
        ensure!(used.len() == index.fragments.len(), "unreferenced fragment");
        for f in &index.fragments {
            ensure!(
                !f.module.is_empty()
                    && f.declarations > 0
                    && f.declarations <= RECORD_LIMIT
                    && (1..=FILE_LIMIT).contains(&f.bytes)
                    && f.bytes.div_ceil(index.capacity) == f.chunks.len(),
                "invalid fragment in {}",
                f.module
            );
        }
        Ok(Self {
            dir: path.parent().unwrap().to_owned(),
            index,
            directory_hash,
        })
    }

    /// Reassemble the module indexes of one locked package for joint
    /// replay. Equality includes every fragment field and ordered chunk
    /// digest. Each root retains precisely its own fragment selection.
    pub fn join_modules(indexes: Vec<Self>) -> Result<Self> {
        let first = indexes.first().context("missing module indexes")?;
        let dir = first.dir.clone();
        let base = &first.index;
        ensure!(
            base.source_sha256.is_some(),
            "joint replay requires a locked source"
        );
        let mut index = Index {
            source_sha256: base.source_sha256.clone(),
            string_dependencies: base.string_dependencies,
            metadata: base.metadata.clone(),
            capacity: base.capacity,
            fragments: vec![],
            roots: BTreeMap::new(),
        };
        let mut parts = IndexMap::new();
        for bundle in indexes {
            let other = bundle.index;
            ensure!(bundle.dir == dir, "incompatible module indexes");
            index.check_compatible(&other)?;
            let ids = other
                .fragments
                .into_iter()
                .map(|f| parts.insert_full(f, ()).0)
                .collect::<Vec<_>>();
            for (name, mut root) in other.roots {
                for id in &mut root.fragments {
                    *id = ids[*id];
                }
                root.fragments.sort_unstable();
                ensure!(
                    root.fragments.windows(2).all(|pair| pair[0] != pair[1]),
                    "repeated fragment for {name}"
                );
                ensure!(
                    index.roots.insert(name, root).is_none(),
                    "duplicate root across modules"
                );
            }
        }
        index.fragments = parts.into_keys().collect();
        let bytes = index.bytes()?;
        Ok(Self {
            dir,
            index,
            directory_hash: sha(&bytes[40..]),
        })
    }

    pub fn roots(&self) -> impl Iterator<Item = (&str, &str)> {
        self.index
            .roots
            .iter()
            .map(|(name, r)| (name.as_str(), r.module.as_str()))
    }

    fn selection(&self, names: &[String]) -> Result<BTreeSet<usize>> {
        let mut selected = BTreeSet::new();
        ensure!(!names.is_empty(), "expected at least one proof root");
        for n in names {
            let r = self
                .index
                .roots
                .get(n)
                .with_context(|| format!("missing public proof {n}"))?;
            selected.extend(&r.fragments);
        }
        Ok(selected)
    }

    pub fn modules(&self, names: &[String]) -> Result<BTreeSet<&str>> {
        Ok(self
            .selection(names)?
            .into_iter()
            .map(|i| self.index.fragments[i].module.as_str())
            .collect())
    }

    pub fn parts(&self, names: &[String]) -> Result<Vec<PathBuf>> {
        Ok(self
            .selection(names)?
            .into_iter()
            .flat_map(|i| {
                self.index.fragments[i]
                    .chunks
                    .iter()
                    .map(|h| part(&self.dir, h))
            })
            .collect())
    }

    pub fn load(&self, names: &[String]) -> Result<Pending> {
        self.load_with_limits(names, LoadLimits::default())
    }

    pub fn load_with_limits(&self, names: &[String], limits: LoadLimits) -> Result<Pending> {
        self.decode(names, limits, None)
    }

    fn decode(
        &self,
        names: &[String],
        limits: LoadLimits,
        review: Option<&BundleSession<'_>>,
    ) -> Result<Pending> {
        let selected = self.selection(names)?;
        self.budget(&selected, limits)
            .with_context(|| names.join(", "))?;
        let mut decoder = Decoder::new(self.index.metadata.clone())?;
        let mut loaded = vec![];
        let mut bytes = Vec::new();
        for i in selected {
            let f = &self.index.fragments[i];
            let data = f.read(&self.dir, self.index.capacity, &mut bytes)?;
            let records = limits.records.min(RECORD_LIMIT);
            loaded.push((i, f.decode(i, data, &mut decoder, records)?));
        }
        drop(bytes);
        let env = decoder.finish()?;
        let graph = env.directory_graph(self.index.string_dependencies);
        // Check the exact incidence matrix, not just its union. Every
        // declaration of each referenced fragment must belong to precisely
        // the roots claiming it. Shared dependencies are traversed together.
        let mut ids = Vec::with_capacity(names.len());
        for name in names {
            let root = env
                .find(name)
                .with_context(|| format!("missing declaration {name}"))?;
            ensure!(
                graph.nodes[&root.name].transitive == self.index.roots[name].transitive,
                "dependency digest mismatch for {name}"
            );
            ids.push(root.name);
        }
        let reach = graph.reachability(&ids);
        // Keep unreachable declarations in the comparison. Their expected
        // mask is zero and any index claiming them must be rejected.
        let positions = env
            .declarations
            .keys()
            .map(|&n| reach.position(n))
            .collect::<Vec<_>>();
        for (group, roots) in names.chunks(64).zip(ids.chunks(64)) {
            let mut actual = vec![0u64; self.index.fragments.len()];
            for (j, name) in group.iter().enumerate() {
                for &i in &self.index.roots[name].fragments {
                    actual[i] |= 1 << j;
                }
            }
            let expected = reach.masks(roots);
            for (i, range) in &loaded {
                for j in range.clone() {
                    let wanted = positions[j].map_or(0, |p| expected[p]);
                    let difference = wanted ^ actual[*i];
                    if difference != 0 {
                        let bit = difference.trailing_zeros();
                        let name = &group[bit as usize];
                        if actual[*i] & (1 << bit) != 0 {
                            bail!("{name}: unexpected declaration in fragment {i}");
                        }
                        bail!("{name}: incomplete root closure");
                    }
                }
            }
        }
        if let Some(session) = review {
            // Legacy directories omit string dependencies. Their hashes
            // validate the directory only, never the source comparison.
            if self.index.string_dependencies {
                session.compare(names, &graph)?;
            } else {
                drop(graph);
                session.compare(names, &env.graph())?;
            }
        }
        Ok(env)
    }

    pub fn load_all(&self) -> Result<Pending> {
        self.load(&self.index.roots.keys().cloned().collect::<Vec<_>>())
    }
}

// A window holds file handles, never a second copy of the encoded
// fragments. Sync distinct files concurrently, then publish in write order.
// The index is not staged until every part has reached its final path.
struct Parts {
    workers: usize,
    files: Vec<(tempfile::NamedTempFile, PathBuf)>,
}

impl Parts {
    fn write(&mut self, path: PathBuf, chunk: &[u8], digest: Digest) -> Result<bool> {
        if self.workers > 1 && self.files.iter().any(|(_, p)| *p == path) {
            self.publish()?;
        }
        if path.try_exists()? {
            ensure!(
                sha(&read_exact(&path, chunk.len())?) == digest,
                "corrupt shared chunk {}",
                path.display()
            );
            return Ok(true);
        }
        if self.workers == 1 {
            atomic(&path, chunk)?;
        } else {
            let mut tmp = tempfile::NamedTempFile::new_in(
                path.parent().context("missing output directory")?,
            )?;
            tmp.write_all(chunk)?;
            self.files.push((tmp, path));
            if self.files.len() >= 8 * self.workers {
                self.publish()?;
            }
        }
        Ok(false)
    }

    fn publish(&mut self) -> Result<()> {
        if self.files.is_empty() {
            return Ok(());
        }
        let width = self.files.len().div_ceil(self.workers);
        let sync = |files: &[(tempfile::NamedTempFile, PathBuf)]| -> std::io::Result<()> {
            for (tmp, _) in files {
                tmp.as_file().sync_all()?;
            }
            Ok(())
        };
        std::thread::scope(|scope| -> Result<()> {
            let (first, rest) = self.files.split_at(width);
            let mut handles = Vec::new();
            for files in rest.chunks(width) {
                handles.push(std::thread::Builder::new().spawn_scoped(scope, move || sync(files))?);
            }
            sync(first)?;
            for handle in handles {
                handle.join().unwrap()?;
            }
            Ok(())
        })?;
        for (tmp, path) in self.files.drain(..) {
            tmp.persist(path)?;
        }
        Ok(())
    }
}

struct Review<'a> {
    rejected: &'a mut BTreeMap<String, String>,
    workers: usize,
}

fn atomic(path: &Path, bytes: &[u8]) -> Result<()> {
    let mut tmp =
        tempfile::NamedTempFile::new_in(path.parent().context("missing output directory")?)?;
    tmp.write_all(bytes)?;
    tmp.as_file_mut().sync_all()?;
    tmp.persist(path)?;
    Ok(())
}

// Stage indexes in the destination directory. Reopen every index and
// verify the exact per-root fragment membership before publishing any
// new file in the group. Only a locked batch may share the decoder.
#[derive(Default)]
struct PendingIndexes {
    bundles: Vec<Bundle>,
    files: Vec<(tempfile::NamedTempFile, PathBuf)>,
    bytes: usize,
}

impl PendingIndexes {
    fn stage(
        &mut self,
        path: &Path,
        bytes: &[u8],
        addressed: bool,
        stats: &mut BundleStats,
    ) -> Result<()> {
        // Bound staging independently of the decoded selection limits.
        // Leave room for wider fragment numbers in the combined index.
        if self.bundles.len() >= 32 || self.bytes + bytes.len() > DIRECTORY_LIMIT / 4 {
            self.publish()?;
        }
        stats.index_bytes += bytes.len();
        let bundle = if addressed && path.try_exists()? {
            // A digest in a filename is not evidence. Open checks the
            // header and hashes the payload again. Require the exact
            // freshly computed payload and reload every batch below.
            let existing = Bundle::open(path)?;
            ensure!(
                existing.directory_hash == bytes[8..40],
                "conflicting module index {}",
                path.display()
            );
            stats.reused_index_bytes += bytes.len();
            existing
        } else {
            let mut tmp = tempfile::NamedTempFile::new_in(
                path.parent().context("missing output directory")?,
            )?;
            tmp.write_all(bytes)?;
            tmp.as_file_mut().sync_all()?;
            let bundle = Bundle::open(tmp.path())?;
            self.files.push((tmp, path.to_owned()));
            bundle
        };
        self.bundles.push(bundle);
        self.bytes += bytes.len();
        Ok(())
    }

    fn publish(&mut self) -> Result<()> {
        let bundle = match self.bundles.len() {
            0 => return Ok(()),
            1 => self.bundles.pop().unwrap(),
            _ => Bundle::join_modules(std::mem::take(&mut self.bundles))?,
        };
        let roots = bundle.index.roots.keys().cloned().collect::<Vec<_>>();
        for batch in bundle.batches(&roots, LoadLimits::default()) {
            bundle.load(&batch)?;
        }
        for (tmp, path) in self.files.drain(..) {
            tmp.persist(path)?;
        }
        self.bytes = 0;
        Ok(())
    }
}

impl Index {
    fn check_compatible(&self, other: &Self) -> Result<()> {
        ensure!(
            other.capacity == self.capacity
                && other.string_dependencies == self.string_dependencies
                && other.source_sha256 == self.source_sha256
                && serde_json::to_vec(&other.metadata)? == serde_json::to_vec(&self.metadata)?,
            "incompatible module indexes"
        );
        Ok(())
    }

    fn bytes(&self) -> Result<Vec<u8>> {
        let data = serde_json::to_vec(self)?;
        ensure!(data.len() + 40 <= DIRECTORY_LIMIT, "proof index too large");
        Ok([PREFIX.as_slice(), &sha(&data), &data].concat())
    }

    // One public index per source module. A shared fragment is addressed by
    // the same digest even when used in two separately loaded packages.
    fn subset(&self, module: &str) -> Self {
        let mut roots: BTreeMap<_, _> = self
            .roots
            .iter()
            .filter(|(_, r)| r.module == module)
            .map(|(k, r)| (k.clone(), r.clone()))
            .collect();
        let selected: BTreeSet<_> = roots
            .values()
            .flat_map(|r| r.fragments.iter().copied())
            .collect();
        let mut remap = HashMap::new();
        let mut fragments = vec![];
        for i in selected {
            remap.insert(i, fragments.len());
            fragments.push(self.fragments[i].clone());
        }
        for r in roots.values_mut() {
            for i in &mut r.fragments {
                *i = remap[i];
            }
        }
        Self {
            source_sha256: self.source_sha256.clone(),
            string_dependencies: self.string_dependencies,
            metadata: self.metadata.clone(),
            capacity: self.capacity,
            fragments,
            roots,
        }
    }
}

struct Owner {
    source: usize,
    module: String,
    transitive: Digest,
    users: Vec<(usize, u64)>,
}

/// Explicit module boundaries come from the caller: Lean Export 3.1 has no
/// reliable inverse mapping from a declaration namespace to its source file.
pub fn bundle(
    target: impl AsRef<Path>,
    capacity: usize,
    inputs: &[BundleInput],
) -> Result<BundleStats> {
    bundle_with_origins(target, capacity, inputs, &[])
}

/// Origins.lean supplies source modules for physical partitioning only.
/// No origin, path or module name supplies a kernel fact.
pub fn bundle_with_origins(
    target: impl AsRef<Path>,
    capacity: usize,
    inputs: &[BundleInput],
    files: &[PathBuf],
) -> Result<BundleStats> {
    build(target.as_ref(), capacity, inputs, files, None)
}

fn build(
    target: &Path,
    capacity: usize,
    inputs: &[BundleInput],
    files: &[PathBuf],
    manifest: Option<&RootManifest>,
) -> Result<BundleStats> {
    let origins = manifest::read_origins(files, manifest)?;
    ensure!(
        files.is_empty() || !origins.is_empty(),
        "missing origin table entries"
    );
    assemble(target, capacity, inputs, &origins, manifest, None, None)
}

/// One verified input and one immutable graph, including reverse edges.
/// Only structural data survives a batch. No kernel session is shared.
pub struct BundleSession<'a> {
    env: &'a Pending,
    graph: DeclarationGraph<'a>,
    lock: &'a RootManifest,
    path: &'a Path,
    origins: HashMap<QualifiedName, String>,
}

impl RootManifest {
    pub fn with_session<T>(
        plans: &[&Self],
        path: &Path,
        origins: &Path,
        run: impl FnOnce(&BundleSession<'_>) -> Result<T>,
    ) -> Result<T> {
        let lock = *plans.first().context("missing batch plans")?;
        ensure!(
            lock.origins_sha256.is_some(),
            "batch import requires locked origins"
        );
        let origins = manifest::read_origins(&[origins.to_owned()], Some(lock))?;
        for plan in plans {
            lock.same_input(plan)?;
            plan.check_origins(&origins)?;
        }
        let env = lock.read_source(path)?;
        let mut roots = HashSet::new();
        for (name, _) in plans.iter().flat_map(|plan| plan.entries()) {
            roots.insert(
                env.find(name)
                    .with_context(|| format!("unknown export {name}"))?
                    .name,
            );
        }
        run(&BundleSession {
            env: &env,
            graph: env.selected_graph(roots),
            lock,
            path,
            origins,
        })
    }

    fn same_input(&self, plan: &Self) -> Result<()> {
        ensure!(
            self.source_sha256 == plan.source_sha256 && self.origins_sha256 == plan.origins_sha256,
            "batch source or origins changed"
        );
        self.check_toolchain(&plan.toolchain)
    }
}

impl BundleSession<'_> {
    pub fn source(&self) -> &Pending {
        self.env
    }

    pub fn graph(&self) -> &DeclarationGraph<'_> {
        &self.graph
    }

    /// Decode from disk and compare every declaration with the original
    /// selection. The result still requires an independent kernel check.
    pub fn reload(&self, index: &Bundle, names: &[String]) -> Result<Pending> {
        for name in names {
            ensure!(self.graph.find(name).is_some(), "unplanned root {name}");
        }
        index.decode(names, LoadLimits::default(), Some(self))
    }

    fn compare(&self, names: &[String], decoded: &DeclarationGraph<'_>) -> Result<()> {
        let expected = self
            .graph
            .required(names.iter().map(|n| self.env.find(n).unwrap().name));
        let original = expected
            .iter()
            .map(|id| &self.graph.nodes[id])
            .map(|node| (node.identity, node))
            .collect::<HashMap<_, _>>();
        ensure!(
            original.len() == decoded.nodes.len()
                && decoded.nodes.values().all(|node| original
                    .get(&node.identity)
                    .is_some_and(|n| n.same_content(node))),
            "changed declaration in reloaded package"
        );
        Ok(())
    }

    pub fn bundle(
        &self,
        target: &Path,
        capacity: usize,
        plan: &RootManifest,
    ) -> Result<BundleStats> {
        self.package(target, capacity, plan, None)
    }

    /// Only for acceptance batches. All oversized exports are reported as
    /// failures. The ordinary bundler still requires every requested root.
    pub fn bundle_for_review(
        &self,
        target: &Path,
        capacity: usize,
        plan: &RootManifest,
    ) -> Result<(BundleStats, BTreeMap<String, String>)> {
        self.bundle_for_review_with_workers(target, capacity, plan, 1)
    }

    /// During packing, borrow up to four otherwise idle replay workers
    /// for concurrent file syncs. Loading and verification remain unchanged.
    pub fn bundle_for_review_with_workers(
        &self,
        target: &Path,
        capacity: usize,
        plan: &RootManifest,
        workers: usize,
    ) -> Result<(BundleStats, BTreeMap<String, String>)> {
        ensure!(
            !target.extension().is_some_and(|s| s == "airpi"),
            "expected a review directory"
        );
        let mut rejected = BTreeMap::new();
        let stats = self.package(
            target,
            capacity,
            plan,
            Some(Review {
                rejected: &mut rejected,
                workers: workers.clamp(1, 4),
            }),
        )?;
        Ok((stats, rejected))
    }

    fn package(
        &self,
        target: &Path,
        capacity: usize,
        plan: &RootManifest,
        review: Option<Review<'_>>,
    ) -> Result<BundleStats> {
        self.lock.same_input(plan)?;
        let input = BundleInput {
            module: "Mathlib".into(),
            path: self.path.to_owned(),
            exports: plan.entries().map(|(name, _)| name.to_owned()).collect(),
        };
        assemble(
            target,
            capacity,
            &[input],
            &self.origins,
            Some(plan),
            Some(self),
            review,
        )
    }
}

fn assemble(
    target: &Path,
    capacity: usize,
    inputs: &[BundleInput],
    origins: &HashMap<QualifiedName, String>,
    manifest: Option<&RootManifest>,
    session: Option<&BundleSession<'_>>,
    review: Option<Review<'_>>,
) -> Result<BundleStats> {
    if let Some(plan) = manifest {
        plan.check_origins(origins)?;
    }
    ensure!(
        !inputs.is_empty() && (1..=FILE_LIMIT).contains(&capacity),
        "expected modules and a valid byte capacity"
    );
    let single = target.extension().is_some_and(|s| s == "airpi");
    let dir = if single {
        target.parent().context("missing output directory")?
    } else {
        target
    };
    let mut modules = HashSet::new();
    let mut first = None;
    let mut first_ids = HashMap::new();
    let mut owners: HashMap<Digest, Owner> = HashMap::new();
    let mut names = vec![];
    let mut roots = BTreeMap::new();
    let mut metadata: Option<Metadata> = None;
    for (source, input) in inputs.iter().enumerate() {
        ensure!(
            !input.module.is_empty()
                && modules.insert(input.module.clone())
                && !input.exports.is_empty(),
            "expected unique module name and --export roots for {}",
            input.module
        );
        ensure!(
            input
                .module
                .split('.')
                .all(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_')),
            "invalid module name"
        );
        let owned;
        let fresh;
        let (env, graph) = if let Some(session) = session {
            (session.env, &session.graph)
        } else {
            owned = match manifest {
                Some(plan) => plan.read_source(&input.path)?,
                None => Pending::open(&input.path)?,
            };
            let env = if inputs.len() == 1 {
                &*first.insert(owned)
            } else {
                &owned
            };
            fresh = env.graph();
            (env, &fresh)
        };
        if let Some(meta) = &metadata {
            ensure!(
                serde_json::to_vec(&env.metadata)? == serde_json::to_vec(meta)?,
                "module toolchain mismatch for {}",
                input.module
            );
        } else {
            metadata = Some(env.metadata.clone());
        }
        let origin = |name| -> Result<&String> {
            if origins.is_empty() && manifest.is_none() {
                return Ok(&input.module);
            }
            origins
                .get(&env.qualified_name(name))
                .with_context(|| format!("missing origin for {}", env.display_name(name)))
        };
        let offset = names.len();
        let mut selected = Vec::new();
        for path in &input.exports {
            let root = env
                .find(path)
                .with_context(|| format!("{}: unknown export {path}", input.module))?;
            selected.push(root.name);
            names.push(path.clone());
            let transitive = graph
                .nodes
                .get(&root.name)
                .with_context(|| format!("unplanned batch root {path}"))?
                .transitive;
            ensure!(
                roots
                    .insert(
                        path.clone(),
                        Root {
                            module: origin(root.name)?.clone(),
                            transitive,
                            fragments: vec![]
                        }
                    )
                    .is_none(),
                "duplicate public proof {path}"
            );
        }
        for (name, users) in graph.users(&selected, offset) {
            let node = &graph.nodes[&name];
            let module = origin(name)?;
            if let Some(g) = node.group {
                ensure!(
                    origin(g)? == module,
                    "split origin for group {}",
                    env.display_name(g)
                );
            }
            if inputs.len() == 1 {
                first_ids.insert((node.identity, node.transitive), name);
            }
            let owner = owners.entry(node.identity).or_insert_with(|| Owner {
                source,
                module: module.clone(),
                transitive: node.transitive,
                users: vec![],
            });
            ensure!(
                owner.transitive == node.transitive,
                "conflicting versions of {} in {} and {}",
                env.display_name(name),
                inputs[owner.source].module,
                input.module
            );
            if owner.users.is_empty() {
                owner.users = users;
            } else {
                owner.users.extend(users);
            }
        }
    }
    let mut stats = BundleStats {
        roots: roots.len(),
        declarations: owners.len(),
        ..Default::default()
    };
    type Partitions = HashMap<(String, Vec<(usize, u64)>), Vec<(Digest, Digest)>>;
    let mut partitions = BTreeMap::<usize, Partitions>::new();
    for (identity, owner) in owners {
        stats.shared += usize::from(owner.users.len() > 1 || owner.users[0].1.count_ones() > 1);
        partitions
            .entry(owner.source)
            .or_default()
            .entry((owner.module, owner.users))
            .or_default()
            .push((identity, owner.transitive));
    }
    fs::create_dir_all(dir.join("airp-parts"))?;
    let mut parts = Parts {
        workers: review.as_ref().map_or(1, |r| r.workers),
        files: vec![],
    };
    let mut fragments = vec![];
    for (source, partitions) in partitions {
        let input = &inputs[source];
        let reopened;
        let env = match session.map(|s| s.env).or(first.as_ref()) {
            Some(env) => env,
            None => {
                reopened = Pending::open(&input.path)?;
                &reopened
            }
        };
        ensure!(
            serde_json::to_vec(&env.metadata)? == serde_json::to_vec(metadata.as_ref().unwrap())?,
            "module toolchain changed during packaging"
        );
        let ids = if inputs.len() == 1 {
            std::mem::take(&mut first_ids)
        } else {
            env.graph()
                .nodes
                .into_iter()
                .map(|(n, node)| ((node.identity, node.transitive), n))
                .collect::<HashMap<_, _>>()
        };
        // Expand each distinct set once, preserving the original wire order.
        let partitions = partitions
            .into_iter()
            .map(|((module, words), keys)| {
                let mut users = vec![];
                for (start, mut bits) in words {
                    while bits != 0 {
                        users.push(start + bits.trailing_zeros() as usize);
                        bits &= bits - 1;
                    }
                }
                ((module, users), keys)
            })
            .collect::<BTreeMap<_, _>>();
        for ((module, users), keys) in partitions {
            let decls = keys
                .iter()
                .map(|key| {
                    ids.get(key)
                        .copied()
                        .with_context(|| format!("{} changed during packaging", input.module))
                })
                .collect::<Result<HashSet<_>>>()?;
            let (bytes, expressions) = env.fragment(&decls)?;
            ensure!(
                bytes.len().div_ceil(capacity) <= DIRECTORY_LIMIT / 65,
                "too many chunks for the index, increase --max-bytes"
            );
            let mut chunks = vec![];
            for chunk in bytes.chunks(capacity) {
                let h = sha(chunk);
                let path = part(dir, &h);
                if parts.write(path, chunk, h)? {
                    stats.reused_bytes += chunk.len();
                }
                chunks.push(h);
                stats.chunks += 1;
                stats.bytes += chunk.len();
            }
            for id in users {
                roots
                    .get_mut(&names[id])
                    .unwrap()
                    .fragments
                    .push(fragments.len());
            }
            fragments.push(Fragment {
                module,
                declarations: decls.len(),
                expressions,
                bytes: bytes.len(),
                chunks,
            });
        }
    }
    parts.publish()?;
    let mut index = Index {
        source_sha256: manifest.map(|plan| plan.source_sha256.clone()),
        string_dependencies: true,
        metadata: metadata.unwrap(),
        capacity,
        fragments,
        roots,
    };
    if let Some(review) = review {
        *review.rejected = index.isolate_oversized(LoadLimits::default());
        stats.roots = index.roots.len();
    }
    let mut pending = PendingIndexes::default();
    if single {
        pending.stage(target, &index.bytes()?, false, &mut stats)?;
        pending.publish()?;
    } else {
        let package = dir
            .file_name()
            .and_then(|p| p.to_str())
            .context("missing proof package name")?;
        ensure!(
            package
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.')),
            "invalid proof package directory name"
        );
        let mut manifest = format!(
            "# Generated by airr-proof-ir --bundle\n[package]\nname = \"{package}\"\n[proof.modules]\n"
        );
        for m in index
            .roots
            .values()
            .map(|r| &r.module)
            .collect::<BTreeSet<_>>()
        {
            ensure!(
                m.split('.')
                    .all(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_')),
                "invalid public module name"
            );
            let bytes = index.subset(m).bytes()?;
            let file = filename(&sha(&bytes), "airpi");
            pending.stage(&dir.join(&file), &bytes, true, &mut stats)?;
            if session.is_none() {
                pending.publish()?;
            }
            manifest.push_str(&format!("\"{m}\" = \"{file}\"\n"));
        }
        pending.publish()?;
        let path = dir.join("AirR.toml");
        if path.try_exists()? {
            let current = fs::read_to_string(&path)?;
            if !current.starts_with("# Generated by airr-proof-ir --bundle\n") {
                bail!("refusing to overwrite {}", path.display());
            }
            if current == manifest {
                return Ok(stats);
            }
        }
        atomic(&path, manifest.as_bytes())?;
    }
    Ok(stats)
}
