//! A manifest selects pending roots. Only explicit public text paths can
//! enter the v1 index. Neither the digest nor the module supplies evidence.
use super::*;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct FilePlan {
    version: u32,
    source_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    origins_sha256: Option<String>,
    toolchain: Metadata,
    roots: Vec<Selection>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Selection {
    name: QualifiedName,
    module: String,
    public: bool,
}

pub struct RootManifest {
    pub(super) source_sha256: String,
    pub(super) origins_sha256: Option<String>,
    pub(super) toolchain: Metadata,
    roots: indexmap::IndexMap<String, String>,
}

/// Origin data for planning a batch against a single raw export. Only
/// the public manifest and the independent reload can validate a bundle.
pub struct BundleOrigins(HashMap<QualifiedName, String>);

impl BundleOrigins {
    pub fn open(path: &Path) -> Result<Self> {
        Ok(Self(read_origins(&[path.to_owned()], None)?))
    }

    /// Count expression records in each root's selected fragments without
    /// writing the bundle. Moving a root to another batch changes the cuts.
    pub fn expression_counts(&self, env: &Pending, roots: &[String]) -> Result<Vec<usize>> {
        ensure!(!roots.is_empty(), "expected roots");
        let mut ids = IndexSet::new();
        for root in roots {
            let d = env
                .find(root)
                .with_context(|| format!("unknown export {root}"))?;
            ensure!(ids.insert(d.name), "duplicate export {root}");
        }
        let ids = ids.into_iter().collect::<Vec<_>>();
        let mut partitions = HashMap::new();
        let graph = env.dependency_reachability(&ids);
        for (name, users) in graph.users(&ids, 0) {
            let module = self
                .0
                .get(&env.qualified_name(name))
                .with_context(|| format!("missing origin for {}", env.display_name(name)))?;
            if let Some(g) = env.group(name) {
                ensure!(
                    self.0.get(&env.qualified_name(g.types[0])) == Some(module),
                    "split origin for group {}",
                    env.display_name(g.types[0])
                );
            }
            partitions
                .entry((module, users))
                .or_insert_with(Vec::new)
                .push(name);
        }
        // Tag a source ExprId once per fragment, as in Pending::fragment.
        // A shared expression in two different fragments costs two records.
        let mut seen = vec![0u32; env.exprs.len()];
        let mut counts = vec![0usize; roots.len()];
        let mut stack = Vec::new();
        for (i, ((_, users), declarations)) in partitions.into_iter().enumerate() {
            let tag = u32::try_from(i + 1)?;
            let mut size = 0usize;
            for name in declarations {
                stack.extend(env.declarations[&name].roots());
                while let Some(id) = stack.pop() {
                    if seen[id.0] != tag {
                        seen[id.0] = tag;
                        size += 1;
                        stack.extend(env.expr(id).children());
                    }
                }
            }
            for (start, mut bits) in users {
                while bits != 0 {
                    let slot = &mut counts[start + bits.trailing_zeros() as usize];
                    *slot = slot
                        .checked_add(size)
                        .context("expression count overflow")?;
                    bits &= bits - 1;
                }
            }
        }
        Ok(counts)
    }
}

impl RootManifest {
    pub fn open(path: impl AsRef<Path>) -> Result<Self> {
        let path = path.as_ref();
        let data = fs::read(path).with_context(|| path.display().to_string())?;
        Self::parse(&data).with_context(|| path.display().to_string())
    }

    pub fn parse(data: &[u8]) -> Result<Self> {
        Self::from_plan(serde_json::from_slice(data)?)
    }

    fn from_plan(file: FilePlan) -> Result<Self> {
        ensure!(
            file.version == 1 && !file.roots.is_empty(),
            "expected a nonempty v1 root manifest"
        );
        ensure!(hex_id(&file.source_sha256, 64), "invalid source_sha256");
        if let Some(hash) = &file.origins_sha256 {
            ensure!(hex_id(hash, 64), "invalid origins_sha256");
        }
        let mut roots = indexmap::IndexMap::new();
        for row in file.roots {
            let path = row.name.display();
            ensure!(
                row.public
                    && !matches!(row.name.0.first(), Some(Component::Text(s)) if s == "_private"),
                "private root {path} cannot be exported in v1"
            );
            ensure!(!row.name.0.is_empty() && row.name.0.iter().all(|part|
                matches!(part,Component::Text(s) if !s.is_empty() && !s.contains('.') && s.parse::<u64>().is_err())
            ) && row.name==QualifiedName::path(&path),"unsupported v1 root name {path}");
            ensure!(
                row.module
                    .split('.')
                    .all(|s| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_')),
                "invalid module for {path}"
            );
            ensure!(
                roots.insert(path.clone(), row.module).is_none(),
                "duplicate public proof {path}"
            );
        }
        Ok(Self {
            source_sha256: file.source_sha256,
            origins_sha256: file.origins_sha256,
            toolchain: file.toolchain,
            roots,
        })
    }

    pub fn entries(&self) -> impl Iterator<Item = (&str, &str)> {
        self.roots
            .iter()
            .map(|(name, module)| (name.as_str(), module.as_str()))
    }

    pub fn bundle(
        &self,
        target: impl AsRef<Path>,
        capacity: usize,
        input: &BundleInput,
        origins: &[PathBuf],
    ) -> Result<BundleStats> {
        ensure!(
            input.exports.is_empty(),
            "cannot combine --roots with --export"
        );
        ensure!(
            !origins.is_empty(),
            "--roots requires --origins when bundling"
        );
        let source = BundleInput {
            path: input.path.clone(),
            module: input.module.clone(),
            exports: self.roots.keys().cloned().collect(),
        };
        build(target.as_ref(), capacity, &[source], origins, Some(self))
    }

    pub(super) fn check_origins(&self, origins: &HashMap<QualifiedName, String>) -> Result<()> {
        for (root, module) in self.entries() {
            ensure!(
                origins
                    .get(&QualifiedName::path(root))
                    .is_some_and(|s| s == module),
                "missing or mismatched origin for {root}"
            );
        }
        Ok(())
    }

    pub(super) fn check_toolchain(&self, metadata: &Metadata) -> Result<()> {
        ensure!(
            serde_json::to_vec(metadata)? == serde_json::to_vec(&self.toolchain)?,
            "root manifest toolchain mismatch"
        );
        Ok(())
    }

    /// Hash the bytes consumed by the decoder in the same pass, including
    /// record separators. Reopening the input could check a different file.
    pub fn read_source(&self, path: impl AsRef<Path>) -> Result<Pending> {
        let (env, digest) = Pending::read_hashed(File::open(path.as_ref())?)?;
        ensure!(
            digest == self.source_sha256,
            "root manifest source digest mismatch"
        );
        self.check_toolchain(&env.metadata)?;
        Ok(env)
    }

    pub fn check_index(&self, index: &Bundle, names: &[String]) -> Result<()> {
        ensure!(
            index.index.source_sha256.as_ref() == Some(&self.source_sha256),
            "root manifest source digest mismatch"
        );
        self.check_toolchain(&index.index.metadata)?;
        for name in names {
            let root = index
                .index
                .roots
                .get(name)
                .with_context(|| format!("missing public proof {name}"))?;
            ensure!(
                self.roots.get(name) == Some(&root.module),
                "root manifest origin mismatch for {name}"
            );
        }
        Ok(())
    }
}

fn hex_id(id: &str, len: usize) -> bool {
    id.len() == len
        && id
            .bytes()
            .all(|c| c.is_ascii_digit() || matches!(c, b'a'..=b'f'))
}

pub(super) fn read_origins(
    files: &[PathBuf],
    plan: Option<&RootManifest>,
) -> Result<HashMap<QualifiedName, String>> {
    use std::io::BufRead;
    let digest = plan.and_then(|m| m.origins_sha256.as_deref());
    ensure!(
        digest.is_none() || files.len() == 1,
        "locked manifest requires one origins file"
    );
    let mut origins = HashMap::new();
    for path in files {
        let mut source = Hashed {
            file: File::open(path).with_context(|| path.display().to_string())?,
            hash: Sha256::new(),
        };
        for (i, line) in BufReader::new(&mut source).lines().enumerate() {
            let (name, module): (QualifiedName, String) = serde_json::from_str(&line?)
                .with_context(|| format!("{} line {}", path.display(), i + 1))?;
            ensure!(!module.is_empty(), "missing module for {}", name.display());
            if let Some(old) = origins.get(&name) {
                ensure!(old == &module, "conflicting origins for {}", name.display());
            } else {
                origins.insert(name, module);
            }
        }
        if let Some(expected) = digest {
            ensure!(
                format!("{:x}", source.hash.finalize()) == expected,
                "origin table digest mismatch"
            );
        }
    }
    Ok(origins)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceLock {
    version: u32,
    mathlib_revision: String,
    lake_manifest_git_blob: String,
    source_sha256: String,
    origins_sha256: String,
    toolchain: Metadata,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PublicModule {
    module: String,
    names: Vec<QualifiedName>,
}

impl RootManifest {
    /// Merge pinned Lean origin tables independently of the selection.
    /// Only explicit entries from the three public lists become exports.
    pub fn prepare(config: &Path, out: &Path, files: &[PathBuf]) -> Result<Self> {
        let lock: SourceLock = serde_json::from_reader(File::open(config.join("source.lock"))?)?;
        ensure!(
            hex_id(&lock.mathlib_revision, 40) && hex_id(&lock.lake_manifest_git_blob, 40),
            "invalid Mathlib revision or lake-manifest blob"
        );
        let origins = read_origins(files, None)?;
        let mut rows = origins
            .iter()
            .map(|row| serde_json::to_vec(&row))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        rows.sort_unstable();
        let mut bytes = rows.join(&b'\n');
        bytes.push(b'\n');
        ensure!(
            format!("{:x}", Sha256::digest(&bytes)) == lock.origins_sha256,
            "origin table digest mismatch"
        );
        let mut roots = vec![];
        let mut modules = BTreeSet::new();
        for library in ["Init", "Std", "Mathlib"] {
            let path = config.join("public").join(format!("{library}.json"));
            let list: Vec<PublicModule> = serde_json::from_reader(File::open(&path)?)
                .with_context(|| path.display().to_string())?;
            for PublicModule { module, names } in list {
                ensure!(
                    module.split('.').next() == Some(library) && !names.is_empty(),
                    "invalid {library} module {module}"
                );
                ensure!(
                    modules.insert(module.clone()),
                    "duplicate public module {module}"
                );
                for name in names {
                    roots.push(Selection {
                        name,
                        module: module.clone(),
                        public: true,
                    });
                }
            }
        }
        let file = FilePlan {
            version: lock.version,
            source_sha256: lock.source_sha256,
            origins_sha256: Some(lock.origins_sha256),
            toolchain: lock.toolchain,
            roots,
        };
        let data = serde_json::to_vec_pretty(&file)?;
        let plan = Self::from_plan(file)?;
        plan.check_origins(&origins)?;
        fs::create_dir_all(out)?;
        atomic(&out.join("origins.ndjson"), &bytes)?;
        atomic(&out.join("roots.json"), &data)?;
        Ok(plan)
    }
}

impl Pending {
    /// Fingerprint exactly the export bytes consumed by this import.
    pub fn read_hashed(file: impl Read) -> Result<(Self, String)> {
        let mut source = Hashed {
            file,
            hash: Sha256::new(),
        };
        let env = Self::read(BufReader::new(&mut source))?;
        Ok((env, format!("{:x}", source.hash.finalize())))
    }
}

struct Hashed<R> {
    file: R,
    hash: Sha256,
}

impl<R: Read> Read for Hashed<R> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let n = self.file.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}
