#[cfg(feature = "compiler")]
use crate::diagnostic::{Diagnostic, Position};
#[cfg(feature = "compiler")]
use std::{
    fs,
    path::{Path, PathBuf},
};

#[cfg(feature = "compiler")]
#[derive(Default, Clone)]
pub(crate) struct Manifest {
    pub(crate) dir: PathBuf,
    pub(super) table: toml::Table,
    pub(super) features: super::features::Features,
    build: BuildOptions,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct BuildOptions {
    #[cfg(feature = "compiler")]
    pub(crate) profiles: crate::cfg::Profiles,
    pub(crate) unchecked_access: bool,
    pub(crate) compact: bool,
    pub(crate) comptime: Comptime,
}

#[derive(Clone, Copy)]
pub(crate) struct Comptime {
    pub max_steps: usize,
    pub max_value_bytes: usize,
    pub max_depth: usize,
    pub max_nesting: usize,
    pub max_dependencies: usize,
    pub max_unroll: usize,
    #[cfg(feature = "compiler")]
    pub timeout: usize,
}

impl Default for Comptime {
    fn default() -> Self {
        Self {
            max_steps: 10_000_000,
            max_value_bytes: 16 * 1024 * 1024,
            max_depth: 512,
            max_nesting: 128,
            max_dependencies: 1024,
            max_unroll: 16_384,
            #[cfg(feature = "compiler")]
            timeout: 30,
        }
    }
}

#[cfg(feature = "compiler")]
impl Comptime {
    fn read(value: Option<&toml::Value>) -> Result<Self, String> {
        let mut limits = Self::default();
        let Some(value) = value else {
            return Ok(limits);
        };
        let table = value.as_table().ok_or("expected a [comptime] table")?;
        for (name, value) in table {
            let slot = match name.as_str() {
                "max_steps" => &mut limits.max_steps,
                "max_value_bytes" => &mut limits.max_value_bytes,
                "max_depth" => &mut limits.max_depth,
                "max_nesting" => &mut limits.max_nesting,
                "max_dependencies" => &mut limits.max_dependencies,
                "max_unroll" => &mut limits.max_unroll,
                "timeout" => &mut limits.timeout,
                _ => return Err(format!("unknown option comptime.{name}")),
            };
            *slot = value
                .as_integer()
                .and_then(|v| usize::try_from(v).ok())
                .filter(|&v| v > 0)
                .ok_or_else(|| format!("comptime.{name} must be a positive integer"))?;
        }
        if std::time::Instant::now()
            .checked_add(std::time::Duration::from_secs(limits.timeout as u64))
            .is_none()
        {
            return Err("comptime.timeout is too large".into());
        }
        Ok(limits)
    }
}

#[cfg(feature = "compiler")]
impl Manifest {
    pub(super) fn proof_config(
        &self,
        cli: Option<airr_proof_ir::AxiomPolicy>,
    ) -> Result<airr_proof_ir::ProofConfig, Diagnostic> {
        airr_proof_ir::ProofConfig::from_manifest(&self.dir, &self.table, cli).map_err(|why| {
            Diagnostic::new("PackageError", Position::START, format!("{why:#}"))
                .in_file(&self.dir.join("AirR.toml").to_string_lossy())
        })
    }

    pub(super) fn read(path: &Path) -> Result<Self, Diagnostic> {
        Self::read_in(path, None)
    }

    pub(super) fn read_in(path: &Path, inputs: Option<&crate::workspace::Inputs<'_>>) -> Result<Self, Diagnostic> {
        let text = inputs.map_or_else(|| fs::read_to_string(path), |w| w.read(path))
            .map_err(|e| Diagnostic::from(e).in_file(&path.to_string_lossy()))?;
        let table: toml::Table = text.parse().map_err(|e: toml::de::Error| {
            Diagnostic::new("PackageError", Position::START, e.to_string())
                .in_file(&path.to_string_lossy())
        })?;
        let flag = |name: &str| {
            let Some(value) = table.get("build").and_then(|build| build.get(name)) else {
                return Ok(false);
            };
            value.as_bool().ok_or_else(|| {
                Diagnostic::new(
                    "PackageError",
                    Position::START,
                    format!("build.{name} must be a boolean"),
                )
                .in_file(&path.to_string_lossy())
            })
        };
        Ok(Self {
            features: Default::default(),
            build: BuildOptions {
                profiles: crate::cfg::Profiles::read(&table).map_err(|message| {
                    Diagnostic::new("PackageError", Position::START, message)
                        .in_file(&path.to_string_lossy())
                })?,
                unchecked_access: flag("unsafe-optimizations")?,
                compact: flag("compact")?,
                comptime: Comptime::read(table.get("comptime")).map_err(|message| {
                    Diagnostic::new("PackageError", Position::START, message)
                        .in_file(&path.to_string_lossy())
                })?,
            },
            dir: path.parent().unwrap_or(Path::new(".")).into(),
            table,
        })
    }

    pub(crate) fn for_source(dir: &Path) -> Result<(Option<Self>, BuildOptions), Diagnostic> {
        let (manifest, options, _) = Self::for_source_in(dir, None)?;
        Ok((manifest, options))
    }

    // Even a virtual workspace supplies the base for portable source names.
    pub(super) fn for_source_in<'d>(
        dir: &'d Path,
        inputs: Option<&crate::workspace::Inputs<'_>>,
    ) -> Result<(Option<Self>, BuildOptions, &'d Path), Diagnostic> {
        let Some(root) = dir.ancestors().find(|p| {
            let path = p.join("AirR.toml");
            inputs.map_or_else(|| path.is_file(), |w| w.is_file(&path))
        }) else {
            return Ok((None, BuildOptions::default(), dir));
        };
        let manifest = Self::read_in(&root.join("AirR.toml"), inputs)?;
        // A virtual workspace drives Cargo directory builds without claiming
        // standalone scripts or pulling the compiler's dependencies into stdin.
        if manifest.table.contains_key("workspace")
            && manifest
                .table
                .keys()
                .all(|k| matches!(k.as_str(), "workspace" | "build" | "repl" | "comptime" | "profile"))
        {
            return Ok((None, manifest.build, root));
        }
        let build = manifest.build;
        Ok((Some(manifest), build, root))
    }

    pub(super) fn library(&self) -> PathBuf {
        self.dir.join(
            self.table
                .get("lib")
                .and_then(|v| v.get("path"))
                .and_then(|v| v.as_str())
                .unwrap_or("src/lib.airr"),
        )
    }

    pub(super) fn axiom_origin(&self) -> Option<(String, airr_proof_ir::PackageSource)> {
        let name = self.table.get("package")?.get("name")?.as_str()?;
        let source = airr_proof_ir::package_source(&self.dir, &self.table).ok()?;
        Some((name.replace('-', "_"), source))
    }

    pub(super) fn name(&self) -> Option<String> {
        self.table
            .get("lib")
            .and_then(|v| v.get("name"))
            .or_else(|| self.table.get("package")?.get("name"))?
            .as_str()
            .map(|n| n.replace('-', "_"))
    }

    pub(super) fn dependency(&self, alias: &str, tests: bool) -> Option<&toml::Value> {
        let find = |group| {
            self.table
                .get(group)
                .and_then(|v: &toml::Value| v.get(alias).or_else(|| v.get(alias.replace('_', "-"))))
        };
        find("dependencies").or_else(|| {
            if tests {
                find("dev-dependencies")
            } else {
                None
            }
        })
    }
}

#[cfg(feature = "compiler")]
pub fn library_entry(dir: &Path) -> Result<Option<PathBuf>, Diagnostic> {
    let path = dir.join("AirR.toml");
    let library = if path.try_exists()? {
        let manifest = Manifest::read(&path)?;
        let library = manifest.library();
        if manifest.table.contains_key("lib") {
            return Ok(Some(library));
        }
        library
    } else {
        dir.join("src/lib.airr")
    };
    Ok(library.try_exists()?.then_some(library))
}
