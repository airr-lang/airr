//! Development parallelism only. Never change a kernel ledger in response
//! to machine load. Leave a fifth of physical RAM available to other work.

use std::sync::{Condvar, Mutex};

fn allowance(info: &str) -> Option<usize> {
    let bytes = |key| {
        info.lines().find_map(|line| {
            line.strip_prefix(key)?
                .split_whitespace()
                .next()?
                .parse::<usize>()
                .ok()?
                .checked_mul(1024)
        })
    };
    Some(bytes("MemAvailable:")?.saturating_sub(bytes("MemTotal:")? / 5))
}

fn capacity(info: &str, requested: usize, arena: usize) -> Option<usize> {
    let free = allowance(info)?;
    Some((free / arena.max(1)).clamp(1, requested))
}

pub(super) fn workers(requested: usize, arena: usize) -> usize {
    if requested <= 1 {
        return requested;
    }
    let cpus = std::thread::available_parallelism().map_or(1, usize::from);
    std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|info| capacity(&info, requested.min(cpus), arena))
        .unwrap_or(1)
}

// A worker holds one permit at a time. In particular it must release
// the two verification arenas before queueing any replay, even on error.
// Charges are scheduling estimates only. Each kernel ledger stays intact.
pub(super) struct Acceptance {
    pub batches: usize,
    pub replays: usize,
    pub allowance: usize,
    free: Mutex<usize>,
    ready: Condvar,
}

pub(super) struct Permit<'a> {
    pool: &'a Acceptance,
    bytes: usize,
}

impl Drop for Permit<'_> {
    fn drop(&mut self) {
        *self.pool.free.lock().unwrap() += self.bytes;
        self.pool.ready.notify_all();
    }
}

impl Acceptance {
    pub fn new(requested: usize, arena: usize) -> Self {
        let cpus = std::thread::available_parallelism().map_or(1, usize::from);
        let info = std::fs::read_to_string("/proc/meminfo").unwrap_or_default();
        Self::plan(&info, requested, cpus, arena)
    }

    fn plan(info: &str, requested: usize, cpus: usize, arena: usize) -> Self {
        let allowance = allowance(info).unwrap_or(0).max(1);
        let batches = (allowance / Self::overhead()).clamp(1, requested.min(cpus));
        let replays = (allowance / arena.max(Self::overhead()))
            .min(cpus / batches)
            .clamp(1, 4);
        Self {
            batches,
            replays,
            allowance,
            free: Mutex::new(allowance),
            ready: Condvar::new(),
        }
    }

    fn overhead() -> usize {
        2 * airr_proof_ir::LibraryBudget::default().arena_bytes
    }

    pub fn reserve(&self, arenas: usize) -> Permit<'_> {
        // A single large job can still run alone on a small machine.
        let bytes = arenas.max(Self::overhead()).min(self.allowance);
        let mut free = self
            .ready
            .wait_while(self.free.lock().unwrap(), |free| *free < bytes)
            .unwrap();
        *free -= bytes;
        Permit { pool: self, bytes }
    }
}
