use super::Cfg;
use airr_proof_ir::LibraryBudget;
use std::sync::LazyLock;

// Keep the same limit throughout a compiler process, independent of memory pressure.
static DEFAULT_MEMORY: LazyLock<usize> =
    LazyLock::new(|| default_memory(crate::workspace::memory_capacity()));

fn default_memory(capacity: Option<usize>) -> usize {
    const GIB: usize = 1 << 30;
    match capacity.unwrap_or_default() / GIB {
        128.. => 8 * GIB,
        64.. => 4 * GIB,
        32.. => 3 * GIB,
        _ => LibraryBudget::default().arena_bytes,
    }
}

fn depth(value: &str) -> Result<usize, String> {
    value
        .parse()
        .ok()
        .filter(|n| (1..=LibraryBudget::MAX_DEPTH).contains(n))
        .ok_or_else(|| {
            format!(
                "expected an integer between 1 and {}",
                LibraryBudget::MAX_DEPTH
            )
        })
}

fn memory(value: &str) -> Result<usize, String> {
    let (digits, scale) = [
        ("GiB", 1 << 30),
        ("MiB", 1 << 20),
        ("KiB", 1 << 10),
        ("B", 1),
    ]
    .into_iter()
    .find_map(|(unit, scale)| value.strip_suffix(unit).map(|n| (n, scale)))
    .unwrap_or((value, 1));
    digits
        .parse::<usize>()
        .ok()
        .and_then(|n| n.checked_mul(scale))
        .filter(|&n| n > 0)
        .ok_or_else(|| "expected a positive byte count or a size such as 512MiB or 12GiB".into())
}

impl Cfg {
    /// Only the invoking CLI can authorize a local executable. Never resolve a
    /// path supplied by a tactic, a package manifest or the process search path.
    pub(crate) fn proof_worker(&mut self, value: &str) -> Result<(), String> {
        if !cfg!(target_os = "linux") {
            return Err("proof workers require Linux".into());
        }
        let usage = "expected --proof-worker NAME@cpu=PATH or NAME@cuda:0=PATH";
        let (key, path) = value.split_once('=').ok_or(usage)?;
        let (name, device) = key.split_once('@').ok_or(usage)?;
        if name.is_empty()
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
            || !matches!(device, "cpu" | "cuda:0")
            || path.is_empty()
        {
            return Err(usage.into());
        }
        let path = std::path::absolute(path).map_err(|e| format!("proof worker {key}: {e}"))?;
        if self
            .proof_workers
            .insert((name.into(), device.into()), path)
            .is_some()
        {
            return Err(format!("duplicate proof worker {key}"));
        }
        Ok(())
    }

    pub(crate) fn set_proof_limit(&mut self, flag: &str, value: &str) -> Result<(), String> {
        let (slot, parsed) = match flag {
            "--proof-depth" => (&mut self.proof_depth, depth(value)),
            "--proof-memory" => (&mut self.proof_memory, memory(value)),
            _ => unreachable!(),
        };
        if slot.is_some() {
            return Err(format!("duplicate {flag}"));
        }
        *slot = Some(parsed.map_err(|e| format!("{flag}: {e}"))?);
        Ok(())
    }

    // Resolve only the consuming project's limits. Validate the entire manifest
    // even if a command-line override would hide a typo for this invocation.
    pub(crate) fn proof_budget(&self, root: &toml::Table) -> Result<LibraryBudget, String> {
        let mut budget = LibraryBudget {
            depth: LibraryBudget::MAX_DEPTH,
            ..Default::default()
        };
        let mut project_memory = None;
        if let Some(proof) = root.get("proof") {
            if let Some(n) = proof.get("depth") {
                let n = n.as_integer().ok_or("proof.depth must be an integer")?;
                budget.depth = depth(&n.to_string()).map_err(|e| format!("proof.depth: {e}"))?;
            }
            if let Some(n) = proof.get("memory") {
                let n = n
                    .as_str()
                    .ok_or("proof.memory must be a size string such as \"12GiB\"")?;
                project_memory = Some(memory(n).map_err(|e| format!("proof.memory: {e}"))?);
            }
        }
        budget.depth = self.proof_depth.unwrap_or(budget.depth);
        budget.arena_bytes = self
            .proof_memory
            .or(project_memory)
            .unwrap_or_else(|| *DEFAULT_MEMORY);
        Ok(budget)
    }
}
