use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::env::consts::{DLL_EXTENSION, DLL_PREFIX};
use std::ffi::OsString;
use std::fs::{self, File};
#[cfg(unix)]
use std::os::unix::fs::MetadataExt;
#[cfg(windows)]
use std::os::windows::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::{Config, Profile};

pub(crate) fn checked(command: &mut Command) -> Result<String> {
    let output = command
        .output()
        .with_context(|| format!("starting {:?}", command.get_program()))?;
    if !output.status.success() {
        bail!(
            "{} failed ({})\n{}",
            command.get_program().to_string_lossy(),
            output.status,
            String::from_utf8_lossy(&output.stderr).trim_end()
        );
    }
    Ok(String::from_utf8(output.stdout)?)
}

pub(crate) fn hash(data: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(data))
}

// Cache builds in a private staging directory. A second process can only see
// complete artifacts, and an unsuccessful build never replaces a good one.
pub(crate) fn cached(dir: &Path, build: impl FnOnce(&Path) -> Result<()>) -> Result<()> {
    if dir.is_dir() {
        return Ok(());
    }
    let base = dir.parent().context("missing cache parent")?;
    fs::create_dir_all(base)?;
    let guard = File::create(dir.with_extension("lock"))?;
    guard.lock()?;
    if !dir.is_dir() {
        let temp = tempfile::tempdir_in(base)?;
        build(temp.path())?;
        fs::rename(temp.path(), dir)?;
    }
    Ok(())
}

#[cfg(unix)]
pub(crate) type FileStamp = (u64, u64, u64, i64, i64);
#[cfg(windows)]
pub(crate) type FileStamp = (u64, u64, u64);

pub(crate) fn stamp(path: &Path) -> Result<FileStamp> {
    let m = path
        .metadata()
        .with_context(|| format!("reading {}", path.display()))?;
    #[cfg(windows)]
    return Ok((m.creation_time(), m.last_write_time(), m.len()));
    #[cfg(unix)]
    Ok((m.dev(), m.ino(), m.len(), m.mtime(), m.mtime_nsec()))
}

#[derive(Clone)]
pub(crate) struct Toolchain {
    pub(crate) profile: Profile,
    pub(crate) cwd: PathBuf,
    pub(crate) cache: PathBuf,
    pub(crate) runtime: PathBuf,
    pub(crate) libs: PathBuf,
    pub(crate) host: String,
    pub(crate) version: String,
    cargo: PathBuf,
    rustc: PathBuf,
    channel: Option<String>,
    identity: String,
}

fn locate(name: &str, channel: Option<&str>, cwd: &Path) -> Result<PathBuf> {
    let mut cmd = Command::new("rustup");
    cmd.current_dir(cwd).arg("which");
    if let Some(tc) = channel {
        cmd.args(["--toolchain", tc]);
    }
    let result = checked(cmd.arg(name));
    match result {
        Ok(path) => Ok(PathBuf::from(path.trim())),
        Err(e)
            if channel.is_none()
                && e.downcast_ref::<std::io::Error>()
                    .is_some_and(|e| e.kind() == std::io::ErrorKind::NotFound) =>
        {
            std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
                .map(|dir| {
                    dir.join(name)
                        .with_extension(std::env::consts::EXE_EXTENSION)
                })
                .find(|file| file.is_file())
                .context("Rust toolchain not found")
        }
        Err(e) => Err(e),
    }
}

fn identity(cargo: &Path, rustc: &Path, libs: &Path) -> Result<String> {
    Ok(format!(
        "{cargo:?} {:?} {rustc:?} {:?} {libs:?} {:?}",
        stamp(cargo)?,
        stamp(rustc)?,
        stamp(libs)?
    ))
}

impl Toolchain {
    pub(crate) fn select(config: &Config) -> Result<Self> {
        let cwd = match config.manifest_path.as_deref() {
            Some(m) => m
                .canonicalize()
                .with_context(|| format!("reading {}", m.display()))?
                .parent()
                .unwrap()
                .to_owned(),
            None => std::env::current_dir()?,
        };
        let channel = config.toolchain.clone();
        let rustc = locate("rustc", channel.as_deref(), &cwd)?;
        let cargo = locate("cargo", channel.as_deref(), &cwd)?;
        let libs =
            PathBuf::from(checked(Command::new(&rustc).args(["--print", "target-libdir"]))?.trim());
        let version = format!(
            "{} · {}",
            checked(Command::new(&cargo).arg("-V"))?.trim(),
            checked(Command::new(&rustc).arg("-V"))?.trim()
        );
        let identity = identity(&cargo, &rustc, &libs)?;
        let rustc_info = checked(Command::new(&rustc).arg("-vV"))?;
        let host = rustc_info
            .lines()
            .find_map(|line| line.strip_prefix("host: "))
            .context("missing rustc host triple")?
            .to_owned();
        let key = hash(format!(
            "{identity} {} {} {} {} {}",
            rustc_info,
            checked(Command::new(&cargo).arg("-Vv"))?,
            include_str!("../runtime/worker.rs"),
            include_str!("../runtime/store.rs"),
            include_str!("../runtime/wire.rs")
        ));
        let cache = match &config.cache_dir {
            Some(p) => std::path::absolute(p)?,
            None => std::env::var_os("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .or_else(|| {
                    std::env::var_os("LOCALAPPDATA")
                        .filter(|_| cfg!(windows))
                        .map(PathBuf::from)
                })
                .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
                .context("set XDG_CACHE_HOME or Config::cache_dir")?
                .join("rust-repl"),
        };
        // Keep existing unoptimized workers warm. The dependency snapshot
        // key includes this path, so optimized sessions get their own dylibs.
        let runtime = cache.join("runtime").join(match config.profile {
            Profile::Debug => key,
            Profile::Release => format!("release-{key}"),
        });
        Ok(Self {
            profile: config.profile,
            cwd,
            cache,
            runtime,
            libs,
            host,
            version,
            cargo,
            rustc,
            channel,
            identity,
        })
    }

    pub(crate) fn verify(&self) -> Result<()> {
        ensure!(
            self.identity == identity(&self.cargo, &self.rustc, &self.libs)?,
            "toolchain changed on disk, open a new session"
        );
        Ok(())
    }

    pub(crate) fn cargo(&self, subcommand: &str) -> Command {
        let mut cmd = Command::new(&self.cargo);
        cmd.arg(subcommand)
            .current_dir(&self.cwd)
            .env("RUSTC", &self.rustc);
        // The build and the --extern disambiguation probe must agree.
        // cargo metadata does not accept a profile.
        if self.profile == Profile::Release && matches!(subcommand, "build" | "rustc") {
            cmd.arg("--release");
        }
        if let Some(tc) = &self.channel {
            cmd.env("RUSTUP_TOOLCHAIN", tc);
        }
        cmd
    }

    pub(crate) fn compiler(&self) -> Command {
        let mut cmd = Command::new(&self.rustc);
        cmd.current_dir(&self.cwd).args([
            "--edition=2024",
            "-Cprefer-dynamic",
            "-Ccodegen-units=1",
        ]);
        if self.profile == Profile::Release {
            cmd.args(["-Copt-level=3", "-Cdebug-assertions=off"]);
        }
        cmd
    }

    pub(crate) fn cell_compiler(&self) -> Command {
        let mut cmd = self.compiler();
        // Linking large dependencies dominates small interactive builds.
        // Keep the system cc driver and use rustup's LLD when bundled.
        if let Some(target) = self.libs.parent() {
            let bin = target.join("bin");
            let driver = bin.join("gcc-ld");
            if driver.join("ld.lld").is_file() && bin.join("rust-lld").is_file() {
                let mut search = OsString::from("-Clink-arg=-B");
                search.push(driver);
                cmd.arg(search).arg("-Clink-arg=-fuse-ld=lld");
            }
        }
        cmd
    }

    pub(crate) fn store_arg(&self) -> OsString {
        let mut arg = OsString::from("repl_store=");
        arg.push(
            self.runtime
                .join(format!("{DLL_PREFIX}repl_store"))
                .with_extension(DLL_EXTENSION),
        );
        arg
    }

    pub(crate) fn build_runtime(&self) -> Result<()> {
        cached(&self.runtime, |root| {
            fs::write(root.join("store.rs"), include_str!("../runtime/store.rs"))?;
            fs::write(root.join("wire.rs"), include_str!("../runtime/wire.rs"))?;
            fs::write(root.join("worker.rs"), include_str!("../runtime/worker.rs"))?;
            checked(self.compiler().current_dir(root).args([
                "--crate-name=repl_store",
                "--crate-type=dylib",
                "store.rs",
            ]))?;
            checked(
                self.compiler()
                    .current_dir(root)
                    .arg("--extern")
                    .arg(format!("repl_store={DLL_PREFIX}repl_store.{DLL_EXTENSION}"))
                    .arg("worker.rs"),
            )?;
            Ok(())
        })
    }
}
