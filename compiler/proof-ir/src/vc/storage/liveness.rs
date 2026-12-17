//! A move must be the last use of its input on every outgoing path.
//! Search propagates each live value backwards once per block. Replay
//! checks the equations locally, without running a fixed-point search.
use super::{BTreeMap, BTreeSet, Effect, Region, Result, VecDeque, ensure};

#[derive(Default)]
struct Block {
    successors: Vec<usize>,
    // A move both reads and defines. Caller instructions outside a
    // charged region can also define a fresh version without a move.
    reads: Vec<(Option<usize>, Option<usize>)>,
    assignments: BTreeMap<usize, usize>,
}

fn blocks(region: &Region) -> Result<BTreeMap<usize, Block>> {
    let mut blocks: BTreeMap<_, _> = region
        .blocks
        .iter()
        .map(|&b| (b, Block::default()))
        .collect();
    ensure!(
        blocks.len() == region.blocks.len() && blocks.contains_key(&region.header),
        "invalid storage region"
    );
    let mut exits = BTreeSet::new();
    for &(b, to) in &region.edges {
        if !blocks.contains_key(&to) {
            exits.insert(to);
        }
        let Some(block) = blocks.get_mut(&b) else {
            anyhow::bail!("unexpected source block")
        };
        block.successors.push(to);
    }
    ensure!(
        exits.iter().eq(region.exit_reads.keys()),
        "incomplete loop exits"
    );
    for &(b, id, ref action) in &region.effects {
        if let Effect::Transfer { from, successor } = *action {
            // Assignments on incoming edges run before the first iteration.
            ensure!(
                blocks.contains_key(&b) || blocks.contains_key(&successor),
                "unrelated incoming edge"
            );
            let block = blocks.entry(b).or_insert_with(|| Block {
                successors: vec![successor],
                ..Block::default()
            });
            ensure!(block.successors == [successor], "transfer on wrong edge");
            ensure!(
                block.assignments.insert(id, from).is_none(),
                "repeated assignment to {id}"
            );
        } else {
            let Some(block) = blocks.get_mut(&b) else {
                anyhow::bail!("unexpected operation block")
            };
            block.reads.push(match *action {
                Effect::Length(v)
                | Effect::Read { buffer: v, .. }
                | Effect::ProvenRead(v)
                | Effect::Observe(v) => (Some(v), None),
                Effect::Move(v) | Effect::Swap(v) | Effect::ProvenSwap(v) => (Some(v), Some(id)),
                Effect::Define => (None, Some(id)),
                Effect::MayDiagnose => continue,
                _ => anyhow::bail!("unsupported storage operation"),
            });
        }
    }
    Ok(blocks)
}

pub(super) fn prove(region: &Region) -> Result<Vec<Vec<usize>>> {
    let blocks = blocks(region)?;
    let mut incoming = BTreeMap::<usize, Vec<usize>>::new();
    let mut killed = BTreeSet::new();
    let mut pending = VecDeque::new();
    for &b in &region.blocks {
        let block = &blocks[&b];
        for &to in &block.successors {
            incoming.entry(to).or_default().push(b);
        }
        for &(src, output) in &block.reads {
            if let Some(src) = src
                && !killed.contains(&(b, src))
            {
                pending.push_back((b, src));
            }
            if let Some(v) = output {
                killed.insert((b, v));
            }
        }
        // Jump arguments are read simultaneously before any write.
        for &src in block.assignments.values() {
            if !killed.contains(&(b, src)) {
                pending.push_back((b, src));
            }
        }
        killed.extend(block.assignments.keys().map(|&v| (b, v)));
        for exit in &block.successors {
            if let Some(reads) = region.exit_reads.get(exit) {
                for &v in reads {
                    if !killed.contains(&(b, v)) {
                        pending.push_back((b, v));
                    }
                }
            }
        }
    }
    let mut live = BTreeMap::<usize, BTreeSet<usize>>::new();
    while let Some((b, v)) = pending.pop_front() {
        if live.entry(b).or_default().insert(v)
            && let Some(preds) = incoming.get(&b)
        {
            for &p in preds {
                if !killed.contains(&(p, v)) {
                    pending.push_back((p, v));
                }
            }
        }
    }
    Ok(region
        .blocks
        .iter()
        .map(|b| live.remove(b).unwrap_or_default().into_iter().collect())
        .collect())
}

pub(super) fn verify(region: &Region, proof: &[Vec<usize>]) -> Result<()> {
    ensure!(proof.len() == region.blocks.len(), "wrong live block count");
    let live: BTreeMap<_, _> = region.blocks.iter().copied().zip(proof).collect();
    let blocks = blocks(region)?;
    // A pure cycle admits spurious fixed points for names never used.
    let inputs: BTreeSet<_> = blocks
        .values()
        .flat_map(|block| {
            block
                .reads
                .iter()
                .filter_map(|&(src, _)| src)
                .chain(block.assignments.values().copied())
        })
        .chain(region.exit_reads.values().flatten().copied())
        .collect();
    ensure!(
        proof.iter().flatten().all(|v| inputs.contains(v)),
        "unknown live buffer"
    );
    for (b, block) in blocks {
        let mut needed = BTreeSet::new();
        for to in &block.successors {
            let Some(values) = live.get(to).copied().or_else(|| region.exit_reads.get(to)) else {
                anyhow::bail!("missing live buffers at exit {to}")
            };
            needed.extend(values.iter().copied());
        }
        // A backedge can exchange two locals. Kill all destinations
        // before consuming any source, and reject duplicating a source.
        for dest in block.assignments.keys() {
            needed.remove(dest);
        }
        for &src in block.assignments.values() {
            ensure!(
                needed.insert(src),
                "buffer {src} still live after jump from block {b}"
            );
        }
        for &(src, output) in block.reads.iter().rev() {
            if let Some(dest) = output {
                needed.remove(&dest);
                let Some(src) = src else { continue };
                ensure!(
                    !needed.contains(&src),
                    "buffer {src} still live after move at {dest}"
                );
            }
            needed.extend(src);
        }
        if let Some(input) = live.get(&b) {
            ensure!(
                needed.iter().eq(input.iter()),
                "invalid live buffers at block {b}"
            );
        }
    }
    Ok(())
}
