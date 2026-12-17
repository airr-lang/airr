//! Storage of lowered loops and calls. The compiler supplies the
//! complete move graph and effects. Certificates witness provenance and
//! liveness, never a new allocation, edge, or effect.
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
mod liveness;

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Origin {
    Local,
    Unknown,
    Move(usize),
    Join(Vec<usize>),
}

impl Origin {
    fn inputs(&self) -> &[usize] {
        match self {
            Self::Local | Self::Unknown => &[],
            Self::Move(v) => std::slice::from_ref(v),
            Self::Join(v) => v,
        }
    }
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Effect {
    Length(usize),
    Read { buffer: usize, checked: bool },
    // A runtime guard remains, but its failure contradicts the source VC.
    ProvenRead(usize),
    Swap(usize),
    ProvenSwap(usize),
    MayDiagnose,
    // Caller operations outside the charged scope still determine whether
    // the callee can consume a buffer without copying it.
    Observe(usize),
    Define,
    Move(usize),
    Transfer { from: usize, successor: usize },
    Copy,
    External,
    Other,
}

#[derive(Serialize)]
pub struct Region {
    pub header: usize,
    pub line: usize,
    pub blocks: Vec<usize>,
    pub edges: Vec<(usize, usize)>,
    // At every successor outside this SCC, including error paths.
    // Operations outside the loop do not contribute to its cost.
    pub exit_reads: BTreeMap<usize, Vec<usize>>,
    // Block, SSA definition (destination for a jump), operation.
    pub effects: Vec<(usize, usize, Effect)>,
}

#[derive(Serialize)]
pub struct Target {
    pub function: String,
    pub buffers: BTreeMap<usize, Origin>,
    pub shared: BTreeSet<usize>,
    pub regions: Vec<Region>,
}

#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    rooted: Vec<usize>,
    excluded: Vec<usize>,
    live: Vec<Option<Vec<Vec<usize>>>>,
    conclusions: Vec<Conclusion>,
}

#[derive(Serialize, Deserialize, Debug, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Conclusion {
    pub header: usize,
    pub swaps: usize,
    pub transfers: usize,
    // Error formatting can allocate unless guard failure is unreachable.
    // SSA sites in evaluation order within each block. A swap checks
    // its two indices separately, so its id occurs twice.
    pub diagnostic_sites: Vec<usize>,
    // Sites whose diagnostic path is still reachable or unknown, including
    // arithmetic guards that may branch outside the loop.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unresolved: Vec<usize>,
    pub external_calls: Vec<usize>,
    pub unknown: Option<(String, usize)>,
}

impl Target {
    // Search forwards from each allocation. Exclude every descendant
    // of an unrooted component, even at a join with a known local input.
    pub fn prove(&self) -> Result<Certificate> {
        let mut successors = BTreeMap::<usize, Vec<usize>>::new();
        for (&v, origin) in &self.buffers {
            for &parent in origin.inputs() {
                successors.entry(parent).or_default().push(v);
            }
        }
        let traverse = |roots: VecDeque<usize>| {
            let mut queue = roots;
            let mut visited = BTreeSet::new();
            let mut order = vec![];
            while let Some(v) = queue.pop_front() {
                if visited.insert(v) {
                    order.push(v);
                    if let Some(next) = successors.get(&v) {
                        queue.extend(next);
                    }
                }
            }
            (order, visited)
        };
        let (rooted, reached) = traverse(
            self.buffers
                .iter()
                .filter_map(|(&v, o)| matches!(o, Origin::Local).then_some(v))
                .collect(),
        );
        let (excluded, bad) = traverse(
            self.buffers
                .keys()
                .copied()
                .filter(|v| !reached.contains(v) || self.shared.contains(v))
                .collect(),
        );
        let conclusions = self.conclusions(&bad)?;
        let live = self
            .regions
            .iter()
            .zip(&conclusions)
            .map(|(r, c)| c.unknown.is_none().then(|| liveness::prove(r)).transpose())
            .collect::<Result<_>>()?;
        let proof = Certificate {
            rooted,
            excluded,
            live,
            conclusions,
        };
        self.verify(&proof)?;
        Ok(proof)
    }

    // Check an inductive reachability witness against predecessor edges.
    // A witness for each member prevents self-justifying cycles. Closure
    // in the other direction prevents silently dropping a predecessor.
    fn check_order(
        &self,
        order: &[usize],
        seed: impl Fn(usize, &Origin) -> bool,
    ) -> Result<BTreeSet<usize>> {
        ensure!(
            order.len() <= self.buffers.len(),
            "too many buffer witnesses"
        );
        let mut seen = BTreeSet::new();
        for &v in order {
            let Some(origin) = self.buffers.get(&v) else {
                anyhow::bail!("unknown buffer {v}")
            };
            ensure!(
                seed(v, origin) || origin.inputs().iter().any(|p| seen.contains(p)),
                "unjustified buffer {v}"
            );
            ensure!(seen.insert(v), "duplicate buffer {v}");
        }
        for (&v, origin) in &self.buffers {
            ensure!(
                origin.inputs().iter().all(|p| self.buffers.contains_key(p)),
                "missing origin for {v}"
            );
            if seed(v, origin) || origin.inputs().iter().any(|p| seen.contains(p)) {
                ensure!(seen.contains(&v), "incomplete buffer evidence at {v}");
            }
        }
        Ok(seen)
    }

    pub fn verify<'a>(&self, proof: &'a Certificate) -> Result<&'a [Conclusion]> {
        let rooted = self.check_order(&proof.rooted, |_, o| matches!(o, Origin::Local))?;
        let bad = self.check_order(&proof.excluded, |v, _| {
            !rooted.contains(&v) || self.shared.contains(&v)
        })?;
        ensure!(
            proof.conclusions == self.conclusions(&bad)?,
            "incorrect storage conclusion"
        );
        ensure!(
            proof.live.len() == self.regions.len(),
            "wrong liveness proof count"
        );
        for ((r, c), live) in self.regions.iter().zip(&proof.conclusions).zip(&proof.live) {
            ensure!(
                live.is_some() == c.unknown.is_none(),
                "missing or unexpected liveness proof"
            );
            if let Some(live) = live {
                liveness::verify(r, live)?;
            }
        }
        Ok(&proof.conclusions)
    }

    fn conclusions(&self, excluded: &BTreeSet<usize>) -> Result<Vec<Conclusion>> {
        let local = |v| self.buffers.contains_key(&v) && !excluded.contains(&v);
        let mut out = vec![];
        for region in &self.regions {
            let mut c = Conclusion {
                header: region.header,
                swaps: 0,
                transfers: 0,
                diagnostic_sites: vec![],
                unresolved: vec![],
                external_calls: vec![],
                unknown: None,
            };
            for &(_, id, ref effect) in &region.effects {
                let mut reject = |reason: &str| {
                    c.unknown.get_or_insert_with(|| (reason.into(), id));
                };
                match *effect {
                    Effect::Read { buffer, .. } | Effect::ProvenRead(buffer) => {
                        if !matches!(effect, Effect::Read { checked: false, .. }) {
                            c.diagnostic_sites.push(id);
                        }
                        if matches!(effect, Effect::Read { checked: true, .. }) {
                            c.unresolved.push(id);
                        }
                        if !local(buffer) {
                            reject("origin");
                        }
                    }
                    Effect::Length(buffer) => {
                        if !local(buffer) {
                            reject("origin");
                        }
                    }
                    Effect::Move(v) | Effect::Swap(v) | Effect::ProvenSwap(v) => {
                        ensure!(
                            matches!(self.buffers.get(&id),Some(Origin::Move(p)) if *p == v),
                            "move changed at {id}"
                        );
                        c.transfers += 1;
                        if matches!(effect, Effect::Swap(_) | Effect::ProvenSwap(_)) {
                            c.swaps += 1;
                            c.diagnostic_sites.extend([id, id]);
                        }
                        if matches!(effect, Effect::Swap(_)) {
                            c.unresolved.extend([id, id]);
                        }
                        if !local(id) {
                            reject("origin");
                        }
                    }
                    Effect::Transfer { from, .. } => {
                        c.transfers += 1;
                        if !local(from) || !local(id) {
                            reject("transfer");
                        } else {
                            ensure!(
                                matches!(self.buffers.get(&id),Some(Origin::Join(args)) if args.contains(&from)),
                                "transfer changed at {id}"
                            );
                        }
                    }
                    Effect::MayDiagnose => c.unresolved.push(id),
                    Effect::Observe(_) | Effect::Define => {}
                    Effect::Copy => reject("copy"),
                    Effect::External => {
                        c.external_calls.push(id);
                        reject("external");
                    }
                    Effect::Other => reject("operation"),
                }
            }
            out.push(c);
        }
        Ok(out)
    }
}
