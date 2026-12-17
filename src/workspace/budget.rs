//! One allowance for reclaimable objects, independent of live source buffers.
use std::{
    fs,
    path::Path,
    time::{Duration, Instant},
};

pub(crate) const MIB: usize = 1 << 20;

/// Physical RAM capped by the current cgroup and all its ancestors.
pub(crate) fn memory_capacity() -> Option<usize> {
    Memory::read().capacity
}

#[derive(Default)]
struct Memory {
    capacity: Option<usize>,
    remaining: Option<usize>, // lowest available percentage across all limits
}

impl Memory {
    fn record(&mut self, total: usize, free: Option<usize>) {
        self.capacity = Some(self.capacity.map_or(total, |m| m.min(total)));
        if let Some(free) = free {
            let percent = free.saturating_mul(100).checked_div(total).unwrap_or(0);
            self.remaining = Some(self.remaining.map_or(percent, |p| p.min(percent)));
        }
    }

    fn read() -> Self {
        let mut memory = Self::default();
        let info = fs::read_to_string("/proc/meminfo").unwrap_or_default();
        let kb = |name| {
            info.lines().find_map(|line| {
                line.strip_prefix(name)?
                    .split_whitespace()
                    .next()?
                    .parse::<usize>()
                    .ok()?
                    .checked_mul(1024)
            })
        };
        if let Some(total) = kb("MemTotal:") {
            memory.record(total, kb("MemAvailable:"));
        }
        let groups = fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
        if let Some(group) = groups.lines().find_map(|s| s.strip_prefix("0::/")) {
            for path in Path::new(group).ancestors() {
                let dir = Path::new("/sys/fs/cgroup").join(path);
                let read = |file: &str| {
                    fs::read_to_string(dir.join(file))
                        .ok()?
                        .trim()
                        .parse::<usize>()
                        .ok()
                };
                if let Some(limit) = read("memory.max") {
                    memory.record(
                        limit,
                        read("memory.current").map(|used| limit.saturating_sub(used)),
                    );
                }
            }
        }
        memory
    }

    fn budget(&self, requested: Option<usize>) -> usize {
        let mb = self.capacity.map(|n| n / MIB);
        (match requested {
            Some(size) => size.min(mb.map_or(64, |m| m / 8)),
            None => mb.map_or(64, |m| (m / 64).min(4096)),
        }) * MIB
    }
}

pub(super) struct Budget {
    memory: Memory,
    last: Instant,
    pressure: u8,
}

impl Default for Budget {
    fn default() -> Self {
        let mut budget = Self {
            memory: Memory::default(),
            last: Instant::now(),
            pressure: 0,
        };
        budget.update(Memory::read());
        budget
    }
}

impl Budget {
    fn update(&mut self, memory: Memory) {
        self.pressure = match memory.remaining {
            Some(0..=4) => 2,
            Some(5..=9) => self.pressure.max(1),
            Some(10..=14) => self.pressure,
            _ => self.pressure.saturating_sub(1),
        };
        self.memory = memory;
        self.last = Instant::now();
    }

    pub(super) fn limit(&mut self, requested: Option<usize>) -> usize {
        if self.last.elapsed() >= Duration::from_secs(2) {
            self.update(Memory::read());
        }
        let bytes = self.memory.budget(requested);
        match self.pressure {
            0 => bytes,
            1 => bytes / 2,
            _ => 0,
        }
    }
}
