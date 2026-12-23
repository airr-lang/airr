//! Root-owned policy. Proof files, reports, and dependency manifests cannot
//! extend it. A lock selects one exact declaration, never an entire namespace.
#[cfg(feature = "files")]
use crate::Pending;
use crate::{AxiomPolicy, Digest};
#[cfg(feature = "files")]
use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest as _, Sha256};
use std::{collections::BTreeMap, sync::Arc};
#[cfg(feature = "files")]
use std::{
    collections::BTreeSet,
    fs,
    io::Write,
    path::{Path, PathBuf},
};

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageSource {
    package: String,
    version: String,
    directory: String,
    library: String,
}

impl std::fmt::Display for PackageSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {} ({})", self.package, self.version, self.directory)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Grant {
    pub source: PackageSource,
    pub sha256: String,
}

fn fingerprint(source: &PackageSource, name: &str, digest: Digest) -> String {
    let mut sha = Sha256::new();
    sha.update(b"airr-axiom-v1");
    for part in [
        source.package.as_str(),
        &source.version,
        &source.directory,
        &source.library,
        name,
    ] {
        sha.update((part.len() as u64).to_le_bytes());
        sha.update(part.as_bytes());
    }
    sha.update(digest);
    format!("{:x}", sha.finalize())
}

impl Grant {
    pub(crate) fn matches(&self, name: &str, digest: Digest) -> bool {
        self.sha256 == fingerprint(&self.source, name, digest)
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize)]
pub struct Authority {
    pub(crate) standard: AxiomPolicy,
    pub(crate) grants: Option<Arc<BTreeMap<String, Grant>>>,
}

impl From<AxiomPolicy> for Authority {
    fn from(standard: AxiomPolicy) -> Self {
        Self {
            standard,
            grants: None,
        }
    }
}

impl Authority {
    pub fn label(&self) -> &'static str {
        match (self.standard, self.grants.is_some()) {
            (AxiomPolicy::AirrStrict, false) => "airr-strict",
            (AxiomPolicy::LeanCompatible, false) => "lean-compatible",
            (AxiomPolicy::AirrStrict, true) => "custom-only",
            (AxiomPolicy::LeanCompatible, true) => "lean-compatible+custom",
        }
    }

    pub fn is_strict(&self) -> bool {
        self.grants.is_none() && self.standard == AxiomPolicy::AirrStrict
    }
    pub fn allowed(&self) -> Vec<String> {
        let mut names: Vec<_> = self
            .standard
            .allowed()
            .iter()
            .map(|n| n.to_string())
            .collect();
        if let Some(grants) = &self.grants {
            names.extend(grants.keys().cloned());
            names.sort();
        }
        names
    }
}

#[derive(Default)]
pub struct ProofConfig {
    #[cfg(feature = "files")]
    root: PathBuf,
    #[cfg(feature = "files")]
    cli: Option<AxiomPolicy>,
    #[cfg(feature = "files")]
    standard: AxiomPolicy,
    // Keys here and in the kernel are segmented Proof IR paths.
    sources: BTreeMap<String, PackageSource>,
}

impl ProofConfig {
    pub fn source_matches(&self, name: &str, source: &PackageSource) -> bool {
        self.sources.get(name).is_some_and(|s| s == source)
    }
}

#[cfg(feature = "files")]
fn qualified(name: &str) -> Result<String> {
    let valid = |word: &str| {
        let mut s = word.chars();
        s.next().is_some_and(|c| c == '_' || c.is_alphabetic())
            && s.all(|c| c == '_' || c.is_alphanumeric())
    };
    ensure!(
        name.contains("::") && name.split("::").all(valid),
        "expected a fully qualified axiom name, got {name:?}"
    );
    let path = name.replace("::", ".");
    for reserved in ["propext", "Classical.choice", "Quot.sound", "sorryAx"] {
        ensure!(
            path != reserved && !path.ends_with(&format!(".{reserved}")),
            "reserved axiom {name}"
        );
    }
    Ok(path)
}

#[cfg(feature = "files")]
fn manifest(path: &Path) -> Result<toml::Table> {
    let file = path.join("AirR.toml");
    fs::read_to_string(&file)?
        .parse()
        .with_context(|| file.display().to_string())
}

#[cfg(feature = "files")]
fn package(table: &toml::Table) -> Option<&str> {
    table.get("package")?.get("name")?.as_str()
}

#[cfg(feature = "files")]
pub fn package_source(dir: &Path, table: &toml::Table) -> Result<PackageSource> {
    let package = package(table).context("custom axioms require [package].name")?;
    let version = table["package"]
        .get("version")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let lib = table
        .get("lib")
        .and_then(|v| v.get("path"))
        .and_then(|v| v.as_str())
        .unwrap_or("src/lib.airr");
    Ok(PackageSource {
        package: package.into(),
        version: version.into(),
        directory: dir
            .canonicalize()?
            .to_str()
            .context("non UTF-8 package source")?
            .into(),
        library: lib.into(),
    })
}

#[cfg(feature = "files")]
impl ProofConfig {
    pub fn read(dir: &Path, cli: Option<AxiomPolicy>) -> Result<Self> {
        Self::from_manifest(dir, &manifest(dir)?, cli)
    }

    pub fn from_manifest(
        dir: &Path,
        table: &toml::Table,
        cli: Option<AxiomPolicy>,
    ) -> Result<Self> {
        let mut result = Self {
            cli,
            standard: cli.unwrap_or_default(),
            ..Default::default()
        };
        let Some(proof) = table.get("proof") else {
            return Ok(result);
        };
        let proof = proof.as_table().context("expected a [proof] table")?;
        let configured = proof
            .get("axioms")
            .map(|v| {
                v.as_str()
                    .context("proof.axioms must be a string")?
                    .parse()
                    .map_err(anyhow::Error::msg)
            })
            .transpose()?;
        result.standard = cli.or(configured).unwrap_or_default();
        let Some(custom) = proof.get("custom-axioms") else {
            return Ok(result);
        };
        let custom = custom
            .as_table()
            .context("expected [proof.custom-axioms]")?;
        ensure!(
            custom
                .keys()
                .all(|k| matches!(k.as_str(), "allow" | "enabled")),
            "unknown custom axiom setting"
        );
        let enabled = custom
            .get("enabled")
            .map(|v| {
                v.as_bool()
                    .context("proof.custom-axioms.enabled must be a boolean")
            })
            .transpose()?
            .unwrap_or(false);
        ensure!(
            !enabled || configured != Some(AxiomPolicy::AirrStrict),
            "airr-strict conflicts with enabled custom axioms"
        );
        let mut names = BTreeSet::new();
        if let Some(values) = custom.get("allow") {
            for name in values.as_array().context("expected an axiom allow list")? {
                let name = name.as_str().context("expected an axiom name")?;
                ensure!(names.insert(qualified(name)?), "duplicate axiom {name}");
            }
        }
        if !enabled || names.is_empty() || cli == Some(AxiomPolicy::AirrStrict) {
            return Ok(result);
        }
        result.root = dir.canonicalize()?;
        // Follow local package locations only. Never read [proof] from a dependency.
        let mut todo = vec![(result.root.clone(), table.clone())];
        let mut seen = BTreeSet::new();
        let mut origins = BTreeMap::new();
        while let Some((path, table)) = todo.pop() {
            if !seen.insert(path.clone()) {
                continue;
            }
            if let Some(name) = package(&table) {
                let key = name.replace('-', "_");
                if names.iter().any(|n| n.starts_with(&format!("{key}."))) {
                    ensure!(
                        origins
                            .insert(key, package_source(&path, &table)?)
                            .is_none(),
                        "ambiguous package {name} for custom axiom"
                    );
                }
            }
            if let Some(deps) = table.get("dependencies").and_then(|v| v.as_table()) {
                for dep in deps.values() {
                    if let Some(rel) = dep.get("path").and_then(|v| v.as_str()) {
                        let p = path.join(rel);
                        if p.join("AirR.toml").is_file() {
                            let p = p.canonicalize()?;
                            if !seen.contains(&p) {
                                todo.push((p.clone(), manifest(&p)?));
                            }
                        }
                    }
                }
            }
        }
        for name in names {
            let pkg = name.split('.').next().unwrap();
            let origin = origins
                .get(pkg)
                .with_context(|| format!("unknown defining package for axiom {name}"))?;
            result.sources.insert(name, origin.clone());
        }
        Ok(result)
    }

    /// Review only modules registered by the declared defining package.
    /// The consumer never takes an axiom identity from an import alias.
    pub fn registered_axiom(&self, name: &str) -> Result<Option<(&PackageSource, Pending)>> {
        let path = qualified(name)?;
        let source = self
            .sources
            .get(&path)
            .with_context(|| format!("root project did not authorize {name}"))?;
        let dir = Path::new(&source.directory);
        let table = manifest(dir)?;
        ensure!(
            &package_source(dir, &table)? == source,
            "axiom source changed while resolving {name}"
        );
        let Some(files) = table.get("proof").and_then(|v| v.get("modules")) else {
            return Ok(None);
        };
        let mut found = None;
        for file in files
            .as_table()
            .context("expected [proof.modules]")?
            .values()
        {
            let file = dir.join(file.as_str().context("expected a registered proof file")?);
            let env = match file.extension().and_then(|s| s.to_str()) {
                Some("airp") => crate::Module::open(&file)?.load()?,
                Some("airpi") => crate::Bundle::open(&file)?.load_all()?,
                _ => bail!("unsupported proof module {}", file.display()),
            };
            if env.find(&path).is_some() {
                let digest = env.graph().find(&path).unwrap().transitive;
                if let Some((prior, _)) = &found {
                    ensure!(
                        *prior == digest,
                        "ambiguous axiom {name} in registered modules"
                    );
                } else {
                    found = Some((digest, env))
                }
            }
        }
        let (_, env) =
            found.with_context(|| format!("missing axiom {name} in registered modules"))?;
        Ok(Some((source, env)))
    }

    pub fn is_root(&self, dir: &Path) -> bool {
        dir.canonicalize().is_ok_and(|d| d == self.root)
    }

    fn lock(&self) -> Result<toml::Table> {
        let path = self.root.join("AirR.lock");
        ensure!(!path.is_symlink(), "refusing symbolic link AirR.lock");
        if !path.try_exists()? {
            return Ok(toml::Table::new());
        }
        fs::read_to_string(path)?
            .parse()
            .context("invalid AirR.lock")
    }

    fn resolve(&self, lock: &toml::Table, updating: Option<&str>) -> Result<Authority> {
        let mut grants = BTreeMap::new();
        for (name, source) in &self.sources {
            let key = name.replace('.', "::");
            if updating == Some(name) {
                continue;
            }
            let Some(entry) = lock.get("axioms").and_then(|v| v.get(&key)) else {
                if updating.is_some() {
                    continue;
                }
                bail!(
                    "missing AirR.lock entry for {key} from {source}, run airr update --axiom {key}"
                );
            };
            let grant: Grant = entry
                .clone()
                .try_into()
                .with_context(|| format!("invalid axiom lock {key}"))?;
            if updating.is_some() && &grant.source != source {
                continue;
            }
            ensure!(
                &grant.source == source,
                "axiom source changed for {key}, expected {source}"
            );
            ensure!(
                grant.sha256.len() == 64 && grant.sha256.bytes().all(|c| c.is_ascii_hexdigit()),
                "invalid axiom digest for {key}"
            );
            grants.insert(name.clone(), grant);
        }
        Ok(Authority {
            standard: self.standard,
            grants: (!grants.is_empty()).then(|| Arc::new(grants)),
        })
    }

    pub fn authority(&self) -> Result<Authority> {
        if self.sources.is_empty() {
            return Ok(self.standard.into());
        }
        self.resolve(&self.lock()?, None)
    }

    /// The caller resolves the definition from the named source package.
    /// No checked handles or provisional grants escape this review.
    pub fn update(&self, name: &str, source: &PackageSource, env: &Pending) -> Result<String> {
        let path = qualified(name)?;
        ensure!(
            self.source_matches(&path, source),
            "root project did not authorize {name} from {source}"
        );
        let directory = fs::File::open(&self.root)?;
        directory.lock()?;
        // Resolution may have taken place before another writer or a
        // manifest edit. Never install a lock for a now-revoked source.
        let current = Self::read(&self.root, self.cli)?;
        ensure!(
            current.standard == self.standard && current.sources == self.sources,
            "axiom authorization changed during review"
        );
        let mut lock = self.lock()?;
        let mut auth = self.resolve(&lock, Some(&path))?;
        let node = env
            .graph()
            .find(&path)
            .context("missing axiom declaration")?
            .transitive;
        let grant = Grant {
            source: source.to_owned(),
            sha256: fingerprint(source, &path, node),
        };
        Arc::make_mut(auth.grants.get_or_insert_with(Default::default))
            .insert(path.clone(), grant.clone());
        env.check_custom_axiom(&path, auth)?;
        lock.entry("axioms")
            .or_insert_with(|| toml::Value::Table(Default::default()))
            .as_table_mut()
            .context("invalid [axioms] lock table")?
            .insert(name.into(), toml::Value::try_from(&grant)?);
        let mut out = tempfile::NamedTempFile::new_in(&self.root)?;
        write!(out, "{}", toml::to_string(&lock)?)?;
        out.as_file().sync_all()?;
        out.persist(self.root.join("AirR.lock"))?;
        Ok(grant.sha256)
    }
}

#[cfg(feature = "files")]
impl Pending {
    /// Discharge a conditional goal in a fresh kernel session. The caller has
    /// resolved these exact local declarations from a frozen plan. No authority,
    /// solution, lock entry or certificate can escape this call.
    pub fn check_conditional(
        self,
        root: &str,
        assumptions: &[String],
        mut options: crate::ProofOptions,
    ) -> Result<()> {
        ensure!(options.policy.is_strict(), "conditional preview requires strict proofs");
        let source = PackageSource {
            package: "<plan>".into(), directory: String::new(),
            version: String::new(), library: String::new(),
        };
        let mut grants = BTreeMap::new();
        for path in assumptions {
            ensure!(path != root, "cannot assume the target");
            let node = self.graph().find(path).context("missing local hypothesis")?.transitive;
            grants.insert(path.clone(), Grant {
                sha256: fingerprint(&source, path, node),
                source: source.clone(),
            });
        }
        options.policy.grants = Some(Arc::new(grants));
        for path in assumptions {
            self.check_custom_axiom(path, options.policy.clone())?;
        }
        self.solve_claim(root, options).map(drop)
    }
}
