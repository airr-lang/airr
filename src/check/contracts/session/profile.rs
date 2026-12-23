use std::{cell::Cell, time::Instant};

#[derive(Default)]
pub(super) struct Profile {
    pub cases: airr_proof_ir::vc::CaseProfile,
    pub start: Option<Instant>,
    pub archive_bytes: u64,
    pub decode: u64,
    pub index: u64,
    pub emit: u64,
    pub target: u64,
    pub validate: u64,
    pub lookup: u64,
    pub search: u64,
    pub verify: Cell<u64>,
    pub aux: u64,
}

pub(crate) fn elapsed(t: Option<Instant>) -> u64 {
    t.map_or(0, |t| t.elapsed().as_nanos() as u64)
}

impl Profile {
    pub fn clock(&self) -> Option<Instant> {
        self.start.map(|_| Instant::now())
    }

    pub fn report(&self) {
        if let Some(start) = self.start {
            let total = start.elapsed().as_nanos() as u64;
            let verify = self.verify.get();
            let rest = total.saturating_sub(
                self.decode
                    + self.index
                    + self.emit
                    + self.target
                    + self.validate
                    + self.lookup
                    + self.search
                    + verify
                    + self.aux,
            );
            eprintln!(
                "VC profile {}",
                serde_json::json!({
                    "archive_bytes":self.archive_bytes, "session_ns":total, "decode_ns":self.decode,
                    "index_ns":self.index, "host_emit_ns":self.emit, "target_ns":self.target,
                    "validate_ns":self.validate, "lookup_ns":self.lookup, "search_ns":self.search,
                    "verify_ns":verify, "aux_ns":self.aux, "other_ns":rest, "cases": self.cases
                })
            );
        }
    }
}
