//! Request-local file view. Immutable syntax, pending proof terms and editor
//! indexes may outlive a project. No checker, verdict or execution state is cached.
mod budget;
mod cache;
pub(crate) use budget::memory_capacity;
pub(crate) use cache::Cache;

use crate::{cfg::Cfg, diagnostic::Diagnostic, modules::Parsed};
#[cfg(feature = "analysis")]
use sha2::{Digest, Sha256};
#[cfg(feature = "analysis")]
use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
};
use std::{
    fs, io,
    path::{Path, PathBuf},
};

#[cfg(feature = "analysis")]
#[derive(PartialEq)]
enum Observed {
    File(bool),
    Directory(bool),
    Text([u8; 32], Option<PathBuf>),
}

#[cfg(feature = "analysis")]
#[derive(Default)]
struct Dependencies(HashMap<PathBuf, Observed>);

#[cfg(feature = "analysis")]
pub(crate) struct Inputs<'a> {
    pub cache: &'a Cache,
    pub(crate) editor_memo: RefCell<Option<Box<crate::check::hints::Memo>>>,
    pub(crate) partial_hints: RefCell<Option<Box<crate::check::hints::Facts>>>,
    #[cfg(feature = "query")]
    pub(crate) goal_query: Option<crate::query::GoalQuery>,
    indexing: Cell<bool>,
    open: HashMap<&'a Path, &'a str>,
    observed: RefCell<Dependencies>,
    cacheable: Cell<bool>,
}

#[cfg(feature = "analysis")]
impl<'a> Inputs<'a> {
    pub fn disk(cache: &'a Cache) -> Self {
        Self::new(cache, std::iter::empty())
    }

    pub fn new(cache: &'a Cache, open: impl Iterator<Item = (&'a Path, &'a str)>) -> Self {
        Self {
            cache,
            editor_memo: RefCell::default(),
            partial_hints: RefCell::default(),
            #[cfg(feature = "query")]
            goal_query: None,
            indexing: Cell::new(false),
            open: open.collect(),
            cacheable: Cell::new(true),
            observed: RefCell::default(),
        }
    }

    fn overlay(&self, path: &Path) -> Option<&str> {
        if self.open.is_empty() {
            return None;
        }
        self.open.get(path).copied().or_else(|| {
            // Path dependencies often use ../lib. The leaf can exist only
            // in the editor even when the containing directory is on disk.
            let resolved = fs::canonicalize(path).ok().or_else(|| {
                Some(
                    fs::canonicalize(path.parent()?)
                        .ok()?
                        .join(path.file_name()?),
                )
            })?;
            self.open.get(resolved.as_path()).copied()
        })
    }

    pub fn identity(&self, path: &Path) -> io::Result<PathBuf> {
        fs::canonicalize(path).or_else(|e| {
            if self.overlay(path).is_some() {
                std::path::absolute(path)
            } else {
                Err(e)
            }
        })
    }

    fn observe(&self, path: &Path, state: Observed) {
        let mut deps = self.observed.borrow_mut();
        if matches!(state, Observed::File(_))
            && matches!(deps.0.get(path), Some(Observed::Text(..)))
        {
            return;
        }
        deps.0.insert(path.into(), state);
    }

    fn file(&self, path: &Path) -> bool {
        self.overlay(path).is_some() || path.is_file()
    }

    pub fn is_file(&self, path: &Path) -> bool {
        let exists = self.file(path);
        self.observe(path, Observed::File(exists));
        exists
    }

    fn directory(&self, path: &Path) -> bool {
        path.is_dir() || self.open.keys().any(|p| p.starts_with(path) && *p != path)
    }

    pub fn is_dir(&self, path: &Path) -> bool {
        let exists = self.directory(path);
        self.observe(path, Observed::Directory(exists));
        exists
    }

    fn contents(&self, path: &Path) -> io::Result<String> {
        self.overlay(path)
            .map_or_else(|| fs::read_to_string(path), |s| Ok(s.into()))
    }

    fn stamp(path: &Path, text: &str) -> Observed {
        Observed::Text(Sha256::digest(text).into(), fs::canonicalize(path).ok())
    }

    pub fn read(&self, path: &Path) -> io::Result<String> {
        let text = self.contents(path).inspect_err(|_| self.uncacheable())?;
        if self.indexing.get() || !self.open.is_empty() {
            self.observe(path, Self::stamp(path, &text));
        }
        Ok(text)
    }

    fn current(&self, deps: &Dependencies) -> bool {
        deps.0.iter().all(|(path, old)| match old {
            Observed::File(found) => self.file(path) == *found,
            Observed::Directory(found) => self.directory(path) == *found,
            Observed::Text(..) => self
                .contents(path)
                .is_ok_and(|s| Self::stamp(path, &s) == *old),
        })
    }

    pub fn uncacheable(&self) {
        self.cacheable.set(false);
    }

    #[cfg(feature = "lsp")]
    pub fn paths(&self) -> Vec<PathBuf> {
        let mut paths: Vec<_> = self.observed.borrow().0.keys().cloned().collect();
        paths.sort();
        paths
    }
}

// The CLI service never retains a project snapshot.
#[cfg(not(feature = "analysis"))]
pub(crate) struct Inputs<'a> {
    pub(crate) cache: &'a Cache,
}

#[cfg(not(feature = "analysis"))]
impl<'a> Inputs<'a> {
    pub fn disk(cache: &'a Cache) -> Self {
        Self { cache }
    }
    pub fn identity(&self, path: &Path) -> io::Result<PathBuf> {
        fs::canonicalize(path)
    }
    pub fn is_file(&self, path: &Path) -> bool {
        path.is_file()
    }
    pub fn is_dir(&self, path: &Path) -> bool {
        path.is_dir()
    }
    pub fn read(&self, path: &Path) -> io::Result<String> {
        fs::read_to_string(path)
    }
    pub fn uncacheable(&self) {}
}

impl Inputs<'_> {
    pub fn bundled(
        &self,
        path: &Path,
        text: &'static str,
        cfg: &Cfg,
    ) -> Result<Parsed<'static>, Diagnostic> {
        self.cache.bundled(path, text, cfg)
    }
}
