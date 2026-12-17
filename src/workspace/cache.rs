use super::budget::{Budget, MIB};
#[cfg(feature = "analysis")]
use super::{Dependencies, Inputs};
#[cfg(feature = "analysis")]
use crate::analysis::Index;
use crate::{cfg::Cfg, diagnostic::Diagnostic, modules::Parsed, parser};
use airr_proof_ir::{Pending, ProofOptions, Solution};
#[cfg(feature = "analysis")]
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    collections::HashMap,
    path::{Path, PathBuf},
    rc::Rc,
    sync::Arc,
    time::{Duration, Instant},
};

#[derive(Default)]
pub(crate) struct Cache {
    inner: RefCell<Store>,
    #[cfg(feature = "lsp")]
    next: std::cell::Cell<u64>,
}

#[derive(Default)]
struct Store {
    budget: Budget,
    limit: usize,
    bytes: usize,
    clock: u64,
    hits: u64,
    misses: u64,
    evictions: u64,
    invalidations: u64,
    reused: u64,
    checked: u64,
    proofs: HashMap<Rc<[u8]>, Entry<Arc<Pending>>>,
    proof_stats: ProofStats,
    last_proof_check: Option<serde_json::Value>,
    #[cfg(feature = "analysis")]
    indexes: HashMap<Key, Entry<Snapshot>>,
    syntax: HashMap<(PathBuf, bool, Vec<String>), Entry<Parsed<'static>>>,
}

#[derive(Clone, Copy, Default)]
struct ProofStats {
    reused: u64,
    built: u64,
    checks: u64,
    build_time: Duration,
    check_time: Duration,
}

#[cfg(feature = "analysis")]
#[derive(Clone, Hash, Eq, PartialEq)]
enum Key {
    Open(u64),
    Disk(PathBuf),
    Outline([u8; 32]),
}

#[cfg(feature = "analysis")]
struct Snapshot {
    source: [u8; 32],
    index: Rc<Index>,
    deps: Dependencies,
    memo: Option<Box<crate::check::hints::Memo>>,
}

struct Entry<T> {
    bytes: usize,
    accessed: u64,
    value: T,
}

impl Store {
    fn reserve(&mut self, size: usize) -> bool {
        if size > self.limit {
            return false;
        }
        if self.bytes + size > self.limit {
            let target = (self.limit * 4 / 5).min(self.limit - size);
            while self.bytes > target {
                let syntax = self.syntax.iter().min_by_key(|(_, e)| e.accessed);
                let proof = self.proofs.iter().min_by_key(|(_, e)| e.accessed);
                self.evictions += 1;
                #[cfg(feature = "analysis")]
                if let Some((id, entry)) = self.indexes.iter().min_by_key(|(_, e)| e.accessed)
                    && syntax.is_none_or(|(_, s)| entry.accessed < s.accessed)
                    && proof.is_none_or(|(_, p)| entry.accessed < p.accessed)
                {
                    self.bytes -= self.indexes.remove(&id.clone()).unwrap().bytes;
                    continue;
                }
                if let Some((id, entry)) = proof
                    && syntax.is_none_or(|(_, s)| entry.accessed < s.accessed)
                {
                    self.bytes -= self.proofs.remove(&id.clone()).unwrap().bytes;
                    continue;
                }
                let key = syntax.unwrap().0.clone();
                self.bytes -= self.syntax.remove(&key).unwrap().bytes;
            }
        }
        self.bytes += size;
        true
    }
}

impl Cache {
    pub fn configure(&self, mb: Option<usize>) {
        let mut store = self.inner.borrow_mut();
        store.limit = store.budget.limit(mb);
        store.reserve(0);
    }

    pub fn status(&self) -> serde_json::Value {
        let s = self.inner.borrow();
        #[cfg(feature = "analysis")]
        let indexes = s.indexes.len();
        #[cfg(not(feature = "analysis"))]
        let indexes = 0;
        serde_json::json!({"cacheSizeMB": s.limit / MIB, "cacheBytes":s.bytes,
            "indexes":indexes,"syntax":s.syntax.len(),"hits":s.hits,
            "misses":s.misses,"evictions":s.evictions,"invalidations":s.invalidations,
            "editorFunctionsReused":s.reused, "editorFunctionsChecked":s.checked,
            "proofEntries":s.proofs.len(), "proofTermsReused":s.proof_stats.reused,
            "proofTermsBuilt":s.proof_stats.built, "proofKernelChecks":s.proof_stats.checks,
            "proofBuildMicros":s.proof_stats.build_time.as_micros(),
            "proofCheckMicros":s.proof_stats.check_time.as_micros(),
            "lastProofCheck":s.last_proof_check})
    }

    /// Keep a per-check delta separate from editor, query and build traffic.
    #[cfg(target_os = "linux")]
    pub(crate) fn track_check<T>(&self, check: impl FnOnce() -> Option<T>) -> Option<T> {
        let before = self.inner.borrow().proof_stats;
        let result = check();
        let mut store = self.inner.borrow_mut();
        let after = store.proof_stats;
        store.last_proof_check = Some(serde_json::json!({
            "built": after.built - before.built,
            "reused": after.reused - before.reused,
            "kernelChecks": after.checks - before.checks,
            "buildMicros": (after.build_time - before.build_time).as_micros(),
            "checkMicros": (after.check_time - before.check_time).as_micros(),
            "fallback": result.is_none(),
        }));
        result
    }

    /// Compare the complete resolved input. Never hold a cache borrow while
    /// building a term or running a checker. A failed proof publishes nothing.
    pub(crate) fn solve_claim(
        &self,
        name: &str,
        options: ProofOptions,
        key: impl FnOnce() -> Option<Vec<u8>>,
        build: impl FnOnce() -> anyhow::Result<Pending>,
    ) -> anyhow::Result<Solution> {
        let limit = self.inner.borrow().limit;
        let key = (limit > 0).then(key).flatten().filter(|k| k.len() < limit);
        let hit = key.as_ref().and_then(|k| {
            let mut s = self.inner.borrow_mut();
            s.clock += 1;
            let accessed = s.clock;
            let entry = s.proofs.get_mut(k.as_slice())?;
            entry.accessed = accessed;
            let env = entry.value.clone();
            s.proof_stats.reused += 1;
            Some(env)
        });
        let fresh = hit.is_none();
        let env = match hit {
            Some(env) => env,
            None => {
                let start = Instant::now();
                let result = build();
                let mut s = self.inner.borrow_mut();
                s.proof_stats.build_time += start.elapsed();
                s.proof_stats.built += 1;
                Arc::new(result?)
            }
        };
        let start = Instant::now();
        let solved = env.clone().solve_shared_claim(name, options);
        let mut s = self.inner.borrow_mut();
        s.proof_stats.check_time += start.elapsed();
        s.proof_stats.checks += 1;
        let solved = solved?;
        if fresh && let Some(key) = key {
            let bytes = env.claim_bytes() + key.len() + 192;
            if s.reserve(bytes) {
                s.clock += 1;
                let accessed = s.clock;
                s.proofs.insert(
                    key.into(),
                    Entry {
                        bytes,
                        accessed,
                        value: env,
                    },
                );
            }
        }
        Ok(solved)
    }
}

#[cfg(feature = "analysis")]
impl Cache {
    #[cfg(feature = "lsp")]
    pub fn key(&self) -> u64 {
        self.next.set(self.next.get() + 1);
        self.next.get()
    }

    #[cfg(feature = "lsp")]
    pub fn remove(&self, id: u64) {
        let mut s = self.inner.borrow_mut();
        if let Some(e) = s.indexes.remove(&Key::Open(id)) {
            s.bytes -= e.bytes;
        }
    }

    pub fn outline(&self, text: &str) -> Rc<Index> {
        let hash = Sha256::digest(text).into();
        let key = Key::Outline(hash);
        let mut s = self.inner.borrow_mut();
        s.clock += 1;
        let accessed = s.clock;
        if let Some(entry) = s.indexes.get_mut(&key) {
            entry.accessed = accessed;
            let index = entry.value.index.clone();
            s.hits += 1;
            return index;
        }
        s.misses += 1;
        let index = Rc::new(Index::outline(text));
        let bytes = index.bytes() + 192;
        if s.reserve(bytes) {
            let value = Snapshot {
                source: hash,
                index: index.clone(),
                deps: Dependencies::default(),
                memo: None,
            };
            s.indexes.insert(
                key,
                Entry {
                    bytes,
                    accessed,
                    value,
                },
            );
        }
        index
    }

    pub fn index(&self, id: u64, path: &Path, text: &str, inputs: &Inputs<'_>) -> Rc<Index> {
        // Zero is reserved for on-demand analysis of closed files.
        let key = if id == 0 {
            Key::Disk(path.into())
        } else {
            Key::Open(id)
        };
        let hash = Sha256::digest(text).into();
        let mut s = self.inner.borrow_mut();
        s.clock += 1;
        let accessed = s.clock;
        let mut previous = None;
        if let Some(entry) = s.indexes.get_mut(&key) {
            if inputs.current(&entry.value.deps) {
                if entry.value.source == hash {
                    entry.accessed = accessed;
                    let index = entry.value.index.clone();
                    s.hits += 1;
                    return index;
                }
                previous = entry.value.memo.take();
            }
            s.invalidations += 1;
            s.bytes -= s.indexes.remove(&key).unwrap().bytes;
        }
        s.misses += 1;
        if id != 0 && s.limit > 0 {
            inputs
                .editor_memo
                .replace(Some(previous.unwrap_or_default()));
        }
        drop(s);
        inputs.indexing.set(true);
        let index = Rc::new(Index::new(path, text, inputs));
        let deps = inputs.observed.take();
        // A parse error can stop loading before a previous dependency was
        // observed. Never carry that old memo through an incomplete project.
        let memo = inputs.editor_memo.take().filter(|_| index.script.is_some());
        let bytes = index.bytes()
            + path.as_os_str().len()
            + 192
            + memo.as_ref().map_or(0, |m| m.bytes())
            + deps.0.capacity() * 160
            + deps.0.keys().map(|p| p.capacity()).sum::<usize>();
        let mut s = self.inner.borrow_mut();
        if let Some(m) = &memo {
            s.reused += m.reused;
            s.checked += m.checked;
        }
        if inputs.cacheable.get() && s.reserve(bytes) {
            s.indexes.insert(
                key,
                Entry {
                    bytes,
                    accessed,
                    value: Snapshot {
                        source: hash,
                        index: index.clone(),
                        deps,
                        memo,
                    },
                },
            );
        }
        index
    }
}

impl Cache {
    pub(super) fn bundled(
        &self,
        path: &Path,
        text: &'static str,
        cfg: &Cfg,
    ) -> Result<Parsed<'static>, Diagnostic> {
        // Only embedded, immutable sources can lend text for the process lifetime.
        // Keep parameter positions even when a CLI query warms the cache first.
        let key = (
            path.into(),
            cfg.enabled("debug_assertions", None, false),
            cfg.flags(),
        );
        let mut s = self.inner.borrow_mut();
        s.clock += 1;
        let accessed = s.clock;
        if let Some(entry) = s.syntax.get_mut(&key) {
            entry.accessed = accessed;
            let file = entry.value.clone();
            s.hits += 1;
            return Ok(file);
        }
        s.misses += 1;
        let mut cfg = cfg.clone();
        cfg.editor = cfg!(feature = "analysis");
        let file = parser::parse_from_line(text, 1, &cfg, false).map_err(|e| e.diagnostic)?;
        let share = Parsed::can_share(&file);
        let parsed = Parsed::from(file);
        // Charge an estimate for nested AST allocations, including tiny files.
        let bytes = 4096 + text.len() * 64 + key.2.iter().map(|f| f.capacity() + 32).sum::<usize>();
        if share && s.reserve(bytes) {
            s.syntax.insert(
                key,
                Entry {
                    bytes,
                    accessed,
                    value: parsed.clone(),
                },
            );
        }
        Ok(parsed)
    }
}
