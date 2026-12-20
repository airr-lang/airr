//! In-place reuse of one verified Bun product per destination. Only the
//! receipt is cached. Missing inputs or an unusable cache mean a normal build.
use super::{Cfg, Module, Path, PathBuf, bun, fs, parent};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeSet, env, io, time::SystemTime};

#[derive(Serialize, Deserialize)]
struct Receipt {
    key: String,
    inputs: Vec<String>,
    output: [u64; 8],
}

pub(super) struct Cache {
    path: PathBuf,
    key: Sha256,
    started: SystemTime,
}

// Renaming or editing the output (including restoring mtime) invalidates it.
// Use the inode we published, not a second lookup that could race another build.
#[cfg(target_os = "linux")]
fn stamp(meta: &fs::Metadata) -> Option<[u64; 8]> {
    use std::os::unix::fs::MetadataExt;
    meta.is_file().then(|| {
        [
            meta.dev(),
            meta.ino(),
            meta.len(),
            meta.mode().into(),
            meta.mtime() as u64,
            meta.mtime_nsec() as u64,
            meta.ctime() as u64,
            meta.ctime_nsec() as u64,
        ]
    })
}

#[cfg(not(target_os = "linux"))]
fn stamp(_: &fs::Metadata) -> Option<[u64; 8]> {
    None
}

fn field(key: &mut Sha256, data: impl AsRef<[u8]>) {
    let bytes = data.as_ref();
    key.update((bytes.len() as u64).to_le_bytes());
    key.update(bytes);
}

// Never load an entire package tree or an arbitrarily large resource into
// memory. A non-regular input or one that changes during hashing is a miss.
fn hash_file(key: &mut Sha256, path: &Path) -> Option<()> {
    let before = stamp(&path.metadata().ok()?)?;
    let mut file = fs::File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    key.update(meta.len().to_le_bytes());
    if io::copy(&mut file, key).ok()? != meta.len() || before != stamp(&file.metadata().ok()?)? {
        return None;
    }
    Some(())
}

impl Cache {
    pub(super) fn open(
        file: &Path,
        destination: &Path,
        cfg: &Cfg,
        product: &Module,
        manifest: Option<&[u8]>,
    ) -> Option<Self> {
        if env::var_os("AIRR_BUN_CACHE").as_deref() == Some("0".as_ref()) {
            return None;
        }
        let started = SystemTime::now();
        let base = parent(destination).canonicalize().ok()?;
        let dest = base.join(destination.file_name()?);
        let id = Sha256::digest(dest.as_os_str().as_encoded_bytes());
        let path = crate::rust_crates::cache_dir()
            .ok()?
            .join(format!("bun-v1-{id:x}.json"));
        let revision = bun().arg("--revision").output().ok()?;
        if !revision.status.success() || revision.stdout.is_empty() {
            return None;
        }
        let compiler = stamp(&fs::metadata(env::current_exe().ok()?).ok()?)?;
        let source = file.canonicalize().ok()?;
        let mut key = Sha256::new();
        let options = (
            if manifest.is_some() { "npm" } else { "aot" },
            compiler,
            cfg.cache_flags(),
            cfg.release(),
            cfg.debug_assertions(),
            cfg.offline,
            env::consts::OS,
            env::consts::ARCH,
            env::current_dir().ok()?,
            &source,
            dest,
        );
        field(&mut key, serde_json::to_vec(&options).ok()?);
        field(&mut key, revision.stdout);
        if let Some(manifest) = manifest {
            field(&mut key, manifest);
        }
        // Keep potentially private environment values out of the receipt.
        let vars = env::vars_os()
            .filter(|(k, _)| {
                let name = k.to_string_lossy();
                name.starts_with("BUN_")
                    || matches!(
                        name.as_ref(),
                        "HOME" | "PATH" | "NODE_ENV" | "NODE_PATH" | "XDG_CONFIG_HOME"
                    )
            })
            .collect::<BTreeSet<_>>();
        for (name, value) in vars {
            field(&mut key, name.as_encoded_bytes());
            field(&mut key, value.as_encoded_bytes());
        }
        field(&mut key, &product.source);
        field(&mut key, &product.declarations);
        // A manifest or lock can change without altering generated TS.
        let mut roots = BTreeSet::new();
        for dir in [parent(&source), &base]
            .into_iter()
            .chain(product.imports.iter().map(|i| parent(&i.module)))
        {
            roots.extend(dir.ancestors());
        }
        for root in roots {
            for name in [
                "AirR.toml",
                "package.json",
                "bun.lock",
                "bun.lockb",
                "bunfig.toml",
                "tsconfig.json",
            ] {
                let p = root.join(name);
                if p.try_exists().ok()? {
                    field(&mut key, p.as_os_str().as_encoded_bytes());
                    hash_file(&mut key, &p)?;
                }
            }
        }
        Some(Self { path, key, started })
    }

    // A previous graph alone cannot see a newly added higher-priority module.
    // Re-resolve the entry with Bun and include the actual AOT inputs below.
    pub(super) fn resolve_aot(self, dir: &Path) -> Option<Self> {
        let mut args = vec!["build", "--target=bun"];
        if !dir.join("node_modules").is_symlink() {
            args.push("--preserve-symlinks");
        }
        args.extend([
            "./index.ts",
            "--metafile=resolve.json",
            "--outdir",
            "./probe",
        ]);
        super::invoke(dir, &args).ok()?;
        self.with_bundle(&dir.join("probe/index.js"), &dir.join("resolve.json"))
    }

    pub(super) fn with_bundle(mut self, js: &Path, graph: &Path) -> Option<Self> {
        hash_file(&mut self.key, js)?;
        hash_file(&mut self.key, graph)?;
        Some(self)
    }

    fn fingerprint(&self, dir: &Path, inputs: &[String]) -> Option<String> {
        let mut key = self.key.clone();
        for input in inputs {
            // Resolve relative to the new staging directory, including links
            // that may have been retargeted since the last successful build.
            let p = dir.join(input).canonicalize().ok()?;
            let meta = p.metadata().ok()?;
            if !meta.is_file() || meta.modified().ok()? > self.started {
                return None;
            }
            field(&mut key, input);
            field(&mut key, p.as_os_str().as_encoded_bytes());
            hash_file(&mut key, &p)?;
        }
        Some(format!("{:x}", key.finalize()))
    }

    fn lookup(&self, dir: &Path, destination: &Path) -> Option<bool> {
        let saved: Receipt = serde_json::from_slice(&fs::read(&self.path).ok()?).ok()?;
        Some(
            stamp(&destination.symlink_metadata().ok()?)? == saved.output
                && self.fingerprint(dir, &saved.inputs)? == saved.key,
        )
    }

    fn save(&self, dir: &Path, output: [u64; 8]) -> Option<()> {
        let graph: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join("graph.json")).ok()?).ok()?;
        let graph = graph["inputs"].as_object()?;
        if !graph.contains_key("index.ts") {
            return None;
        }
        let inputs = graph
            .keys()
            .filter(|s| *s != "index.ts")
            .cloned()
            .collect::<Vec<_>>();
        let receipt = Receipt {
            key: self.fingerprint(dir, &inputs)?,
            inputs,
            output,
        };
        let mut temp = tempfile::NamedTempFile::new_in(parent(&self.path)).ok()?;
        serde_json::to_writer(&mut temp, &receipt).ok()?;
        temp.persist(&self.path).ok()?;
        Some(())
    }
}

pub(super) fn hit(
    cache: Option<&Cache>,
    dir: &Path,
    destination: &Path,
    stage: &mut dyn FnMut(&'static str),
) -> bool {
    let Some(cache) = cache else {
        stage("cache_bypass");
        return false;
    };
    let hit = cache.lookup(dir, destination).unwrap_or(false);
    stage(if hit { "cache_hit" } else { "cache_miss" });
    hit
}

pub(super) fn publish(
    cache: Option<Cache>,
    dir: &Path,
    product: &Path,
    destination: &Path,
) -> io::Result<()> {
    let file = cache.as_ref().and_then(|_| fs::File::open(product).ok());
    fs::rename(product, destination)?;
    if let (Some(cache), Some(file)) = (cache, file)
        && let Some(output) = file.metadata().ok().and_then(|meta| stamp(&meta))
    {
        cache.save(dir, output);
    }
    Ok(())
}
