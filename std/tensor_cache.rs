//! Bounded, per-host-thread caches for device code. Executables and in-flight
//! work keep their own references, so eviction never invalidates a launch.
use super::Error;
pub(super) use super::lru::Cache;
use std::env;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::rc::Rc;

// Identify replacements at the same path without executing a version probe
// on every launch. Resolve bare commands using the same PATH as Command.
#[derive(PartialEq, Eq)]
struct Tool {
    path: PathBuf,
    stamp: Option<(u64, u64, u64, i64, i64)>,
}

impl Tool {
    fn new(command: &Path) -> Self {
        let path = if command.components().count() == 1 {
            env::split_paths(&env::var_os("PATH").unwrap_or_default())
                .map(|dir| dir.join(command))
                .find(|p| {
                    p.metadata()
                        .is_ok_and(|m| m.is_file() && m.mode() & 0o111 != 0)
                })
                .unwrap_or_else(|| command.into())
        } else {
            command.into()
        };
        let stamp = path
            .metadata()
            .ok()
            .map(|m| (m.dev(), m.ino(), m.len(), m.ctime(), m.ctime_nsec()));
        Self { path, stamp }
    }
}

#[derive(PartialEq, Eq)]
struct Key {
    target: &'static str,
    mode: String,
    tools: Vec<Tool>,
    mlir: String,
}

thread_local! {
    static IMAGES: Cache<Key, Vec<u8>> = const { Cache::new() };
    #[cfg(feature = "simt")]
    static EMBEDDED: Cache<&'static [u8], Vec<u8>> = const { Cache::new() };
}

#[cfg(feature = "simt")]
pub(super) fn embedded(image: &'static [u8]) -> Result<Image, Error> {
    EMBEDDED.with(|cache| cache.get(image, || Ok(image.to_vec())).map(Image))
}

/// A loaded instance belongs to this exact compilation. Keeping the image
/// alive also prevents address reuse from matching an unrelated compilation.
#[derive(Clone)]
pub(super) struct Image(Rc<Vec<u8>>);

impl PartialEq for Image {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Image {}

impl std::ops::Deref for Image {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

pub(super) fn trace(stage: &str, name: &str) {
    if env::var_os("AIRR_CUDA_CACHE_TRACE").is_some_and(|s| s == "1") {
        eprintln!("airr.cuda.cache {stage} {name}");
    }
}

/// Retain the checked module for each distinct compiled specialization.
#[cfg(any(feature = "tensor-ir", feature = "cutile"))]
pub(super) fn dump_ir(dialect: &str, text: &[u8]) -> Result<(), Error> {
    dump_artifact(&format!("{dialect}.mlir"), text)
}

#[cfg(any(feature = "tensor-ir", feature = "cutile"))]
pub(super) fn dump_artifact(suffix: &str, data: &[u8]) -> Result<(), Error> {
    use std::{fs, hash::{DefaultHasher, Hash, Hasher}};
    let Some(dir) = env::var_os("AIRR_GPU_IR_DIR") else {
        return Ok(());
    };
    let mut hash = DefaultHasher::new();
    data.hash(&mut hash);
    let path = PathBuf::from(dir).join(format!("{:016x}.{suffix}", hash.finish()));
    fs::create_dir_all(path.parent().unwrap())
        .and_then(|_| fs::write(&path, data))
        .map_err(|e| Error::Backend(format!("cannot save {}: {e}", path.display())))
}

pub(super) fn image(
    target: &'static str,
    mode: &str,
    tools: &[PathBuf],
    mlir: &str,
    build: impl FnOnce() -> Result<Vec<u8>, Error>,
) -> Result<Image, Error> {
    let key = Key {
        target,
        mode: mode.into(),
        tools: tools.iter().map(|p| Tool::new(p)).collect(),
        mlir: mlir.into(),
    };
    IMAGES.with(|images| {
        images
            .get(key, || {
                trace("compile", target);
                build()
            })
            .map(Image)
    })
}
