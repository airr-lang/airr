use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs::File, io::Write, path::Path};

#[derive(Serialize, Deserialize)]
pub(super) struct Report {
    pub version: u32,
    pub jit: bool,
    pub machine: String,
    pub cpus: String,
    pub profile: String,
    pub cfg: Vec<String>,
    pub rustc: String,
    pub input: i64,
    pub cases: BTreeMap<String, Case>,
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Case {
    pub sources: String,
    pub checksum: i64,
    /// All samples in nanoseconds. Stage names describe non-overlapping AirR build phases.
    pub samples: BTreeMap<String, Vec<u64>>,
}

impl Case {
    pub fn record(&mut self, phase: &str, ns: u64) {
        self.samples
            .entry(phase.to_owned())
            .or_default()
            .push(ns.max(1));
    }

    pub fn print(&self, name: &str) {
        println!("\n{name}  checksum={}", self.checksum);
        println!(
            "  {:18} {:>12} {:>12} {:>12} {:>12} {:>9}",
            "phase", "AirR P50", "Rust P50", "AirR P95", "Rust P95", "P50 ratio"
        );
        for (phase, label, unit) in [("build", "build (ms)", 1e6), ("run", "warm call (us)", 1e3)] {
            let a = &self.samples[&format!("airr.{phase}")];
            let r = &self.samples[&format!("rust.{phase}")];
            let (ap, rp) = (quantile(a, 50), quantile(r, 50));
            println!(
                "  {label:18} {:12.3} {:12.3} {:12.3} {:12.3} {:8.2}x",
                ap / unit,
                rp / unit,
                quantile(a, 95) / unit,
                quantile(r, 95) / unit,
                ap / rp
            );
        }
        if let Some(build) = self.samples.get("jit.build") {
            let run = &self.samples["jit.run"];
            println!(
                "  JIT in-process build P50/P95 {:.3}/{:.3} ms; warm call P50/P95 {:.3}/{:.3} us",
                quantile(build, 50) / 1e6,
                quantile(build, 95) / 1e6,
                quantile(run, 50) / 1e3,
                quantile(run, 95) / 1e3
            );
        }
        print!("  AirR build P50 (ms)");
        for (stage, samples) in &self.samples {
            if let Some(stage) = stage.strip_prefix("airr.build.") {
                print!("  {stage}={:.3}", quantile(samples, 50) / 1e6);
            }
        }
        println!();
    }
}

fn quantile(samples: &[u64], p: usize) -> f64 {
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    sorted[(sorted.len() * p).div_ceil(100) - 1] as f64
}

impl Report {
    pub fn save(&self, path: &Path) -> Result<(), String> {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(parent).map_err(|e| e.to_string())?;
        serde_json::to_writer_pretty(&mut file, self).map_err(|e| e.to_string())?;
        file.write_all(b"\n").map_err(|e| e.to_string())?;
        file.persist(path).map_err(|e| e.to_string())?;
        Ok(())
    }

    pub fn load(path: &Path) -> Result<Self, String> {
        let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        serde_json::from_reader(file)
            .map_err(|e| format!("invalid baseline {}: {e}", path.display()))
    }

    pub fn compare(&self, old: &Self, threshold: f64, filtered: bool) -> Result<(), String> {
        if self.version != old.version
            || self.jit != old.jit
            || self.machine != old.machine
            || self.cpus != old.cpus
            || self.profile != old.profile
            || self.input != old.input
            || self.cfg != old.cfg
        {
            return Err(
                "baseline has a different format, modes, machine, CPU affinity, compiler profile, input or cfg"
                    .into(),
            );
        }
        if !filtered && !old.cases.keys().eq(self.cases.keys()) {
            return Err(
                "case list differs from baseline; select a common --case or save a new baseline"
                    .into(),
            );
        }
        if old.rustc != self.rustc {
            println!("toolchain changed: rustc {} -> {}", old.rustc, self.rustc);
        }
        let mut regressions = Vec::new();
        for (name, current) in &self.cases {
            let previous = old
                .cases
                .get(name)
                .ok_or_else(|| format!("{name}: missing baseline"))?;
            if previous.sources != current.sources || previous.checksum != current.checksum {
                return Err(format!(
                    "{name}: workload source or checksum differs from baseline"
                ));
            }
            for (phase, samples) in &current.samples {
                let prior = previous
                    .samples
                    .get(phase)
                    .filter(|s| !s.is_empty() && s.iter().all(|n| *n != 0))
                    .ok_or_else(|| {
                        format!("{name}: missing or invalid baseline samples for {phase}")
                    })?;
                let before = quantile(prior, 50);
                let after = quantile(samples, 50);
                let change = (after / before - 1.0) * 100.0;
                let primary = matches!(
                    phase.as_str(),
                    "airr.build" | "rust.build" | "airr.run" | "rust.run" | "jit.build" | "jit.run"
                );
                println!("  {name} {phase:22} {before:>12.0} -> {after:>12.0} ns  {change:+.1}%");
                if primary && change > threshold {
                    regressions.push(format!("{name} {phase} {change:+.1}%"));
                }
            }
        }
        if !regressions.is_empty() {
            return Err(format!(
                "regression above {threshold}%: {}",
                regressions.join(", ")
            ));
        }
        Ok(())
    }
}
