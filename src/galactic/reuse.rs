//! A successful full test is reusable only by its original seat within this
//! running publisher. No disk cache, client reports or quick checks are read.
use super::*;

pub(super) struct Tested {
    key: String,
    pub request: String,
    pub elapsed_ms: u64,
    pub rows: Vec<Json>,
}

impl Tested {
    pub fn matches(&self, key: Option<&str>) -> bool {
        key == Some(self.key.as_str())
    }

    pub fn new(key: String, request: String, elapsed_ms: u64, rows: Vec<Json>) -> Option<Self> {
        if rows.is_empty()
            || !rows.iter().all(|row| {
                row["status"] == "locally_checked"
                    && row["type_check"] == "passed"
                    && row["verification"] == "locally_checked"
                    && row.get("airr_math_proofs").is_none()
                    && matches!(
                        (
                            row["kind"].as_str(),
                            row["preview_compile"].as_str(),
                            row["smoke"]["status"].as_str()
                        ),
                        (Some("fn"), Some("passed"), Some("passed"))
                            | (
                                Some("proof fn"),
                                Some("not_applicable"),
                                Some("not_applicable")
                            )
                    )
            })
        {
            return None;
        }
        Some(Self {
            key,
            request,
            elapsed_ms,
            rows,
        })
    }
}

// Hash sorted relative paths and file contents, including added or removed
// modules. Never follow a symlink out of a frozen dependency tree.
fn files(
    root: &Path,
    dir: &Path,
    inputs: &mut BTreeMap<PathBuf, String>,
    fuel: &mut u64,
    depth: usize,
) -> Result<()> {
    ensure!(
        depth < 32 && !dir.is_symlink(),
        "unsupported dependency directory"
    );
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_dir() {
            files(root, &path, inputs, fuel, depth + 1)?;
        } else {
            ensure!(
                kind.is_file() && inputs.len() < 8192,
                "unsupported dependency entry"
            );
            *fuel = fuel
                .checked_sub(entry.metadata()?.len())
                .context("dependency tree too large")?;
            inputs.insert(path.strip_prefix(root)?.into(), hash(fs::read(path)?));
        }
    }
    Ok(())
}

fn local_path(dep: &toml::Value) -> Option<&str> {
    let fields = dep.as_table()?;
    if fields.len() != 1 {
        return None;
    }
    fields.get("path")?.as_str()
}

// Support the standalone and frozen Galactic layouts. Unexpected
// resolution rules, mutable tool inputs or I/O errors always force a recheck.
fn inputs(base: &Path) -> Result<BTreeMap<PathBuf, String>> {
    let mut inputs = BTreeMap::new();
    for dir in base.ancestors() {
        for name in [
            ".cargo/config.toml",
            ".cargo/config",
            "rust-toolchain.toml",
            "rust-toolchain",
        ] {
            let path = dir.join(name);
            if path.try_exists()? {
                inputs.insert(path.clone(), hash(fs::read(path)?));
            }
        }
    }
    let mut package = None;
    for dir in base.ancestors() {
        if dir.join("AirR.toml").try_exists()? {
            package = Some(dir);
            break;
        }
    }
    let Some(root) = package else {
        return Ok(inputs);
    };
    let manifest = fs::read_to_string(root.join("AirR.toml"))?;
    let table = manifest.parse::<toml::Table>()?;
    ensure!(
        table
            .keys()
            .all(|k| matches!(k.as_str(), "package" | "proof" | "dependencies"))
            && !root.join("Cargo.toml").try_exists()?
            && !root.join("src").try_exists()?,
        "untracked package inputs"
    );
    inputs.insert("AirR.toml".into(), hash(manifest));
    if let Some(deps) = table.get("dependencies") {
        let deps = deps.as_table().context("dependencies")?;
        ensure!(deps.contains_key("airr_math"), "missing base dependency");
        let mut fuel = 32u64 << 20;
        for (name, dep) in deps {
            let path = match name.as_str() {
                "airr_math" => "shared/airr-public/airr_math",
                "airr_floatlib" => "shared/airr-public/airr_floatlib",
                _ => bail!("nonstandard dependency"),
            };
            ensure!(local_path(dep) == Some(path), "unexpected dependency path");
            let lib = root.join(path);
            ensure!(lib.canonicalize()? == lib, "indirect dependency path");
            let mut manifest = fs::read_to_string(lib.join("AirR.toml"))?.parse::<toml::Table>()?;
            if name == "airr_floatlib" {
                // This edge must resolve to the very same tree hashed for airr_math.
                let nested = manifest
                    .remove("dependencies")
                    .context("missing math dependency")?;
                let nested = nested.as_table().context("dependencies")?;
                ensure!(
                    nested.len() == 1
                        && nested.get("airr_math").and_then(local_path) == Some("../airr_math"),
                    "untracked floatlib dependency"
                );
            }
            ensure!(
                manifest
                    .keys()
                    .all(|k| matches!(k.as_str(), "package" | "features" | "proof")),
                "transitive package inputs"
            );
            files(root, &lib, &mut inputs, &mut fuel, 0)?;
        }
    }
    Ok(inputs)
}

pub(super) fn key(state: &State, agent: &str, r: &Request) -> Option<String> {
    let root = state
        .preview_root
        .clone()
        .unwrap_or_else(std::env::temp_dir);
    let packages = inputs(&root.canonicalize().ok()?).ok()?;
    // This process starts all compilers from /proc/self/exe. Reloading the
    // publisher drops the entire cache, including on an identical executable.
    let bytes = serde_json::to_vec(&(
        "native-full-smoke-v1",
        agent,
        &r.run_id,
        &r.session_id,
        r.plan_version,
        &r.plan_sha256,
        &r.targets,
        &state.spec_sha256,
        &state.config,
        &state.plan,
        state.revision,
        &state.source_sha256,
        packages,
    ))
    .ok()?;
    Some(hash(bytes))
}
