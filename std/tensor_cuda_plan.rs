//! Static dependencies shared by the checker, evidence replay and CUDA
//! recording. Version 0 names x, and node i writes version i + 1.
use super::TileMatrix;

/// Record the producer's event after writing `version`. Insert the wait
/// after both the producer and the previous use of the receiving stream
/// have been recorded, before its next operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphWait {
    pub version: usize,
    pub from: usize,
    pub to: usize,
    pub wait_after: usize,
}

/// Layout contract of one graph node, independent of its compiled kernel.
#[derive(Clone, Copy, Debug)]
pub enum GraphLayout {
    /// SIMT writes x or an intermediate created with x.clone().
    Binding,
    /// A unary TensorIR call preserves its input, including a transposed shape.
    Preserve,
    Tile(TileMatrix),
}

#[derive(Debug, PartialEq, Eq)]
pub struct GraphSchedule {
    pub streams: usize,
    pub waits: Vec<GraphWait>,
    /// Slot 0 is x. All other slots are private to the executable.
    pub slots: Vec<usize>,
}

impl GraphSchedule {
    pub fn build<'a>(
        nodes: impl Iterator<Item = (&'a [usize], usize, GraphLayout)>,
    ) -> Result<Self, &'static str> {
        let nodes: Vec<_> = nodes.collect();
        let count = nodes.len();
        if count < 2 {
            return Err("gpu.capture requires at least two device calls");
        }
        let mut readers = vec![vec![]; count];
        let mut streams = vec![0];
        // All operations before the first Tile preserve the original shape.
        let mut shapes = vec![nodes.iter().find_map(|n| match n.2 {
            GraphLayout::Tile(t) => Some(t.input_shape()),
            _ => None,
        })];
        for (i, &(reads, stream, layout)) in nodes.iter().enumerate() {
            if stream > count {
                return Err("CUDA Graph stream index out of range");
            }
            if !(1..=2).contains(&reads.len()) || reads.iter().any(|&v| v > i) {
                return Err("CUDA Graph read must follow its producer");
            }
            if reads.len() == 2 && reads[0] == reads[1] {
                return Err("CUDA Graph merge requires distinct inputs");
            }
            if i + 1 == count && reads.contains(&0) {
                return Err("CUDA Graph final write must not alias an input");
            }
            let input = shapes[reads[0]];
            for &v in reads {
                if shapes[v] != input {
                    return Err("CUDA Graph merge requires matching shapes");
                }
                readers[v].push(i + 1);
            }
            let output = match layout {
                GraphLayout::Tile(t) => {
                    if reads.len() != 1 || Some(t.input_shape()) != input {
                        return Err(
                            "CUDA Graph Tile shapes must match and restore the input shape",
                        );
                    }
                    Some(t.shape)
                }
                GraphLayout::Binding if input != shapes[0] => {
                    return Err("CUDA Graph SIMT requires the original binding shape after Tile");
                }
                GraphLayout::Preserve if reads.len() != 1 => {
                    return Err("CUDA Graph TensorIR requires a single input");
                }
                _ => input,
            };
            shapes.push(output);
            streams.push(stream);
        }
        if shapes[count] != shapes[0] {
            return Err("CUDA Graph must restore the input shape");
        }
        // Every version must contribute to the sole terminal write. This
        // also orders that write after every reader of the original x.
        if readers.iter().any(Vec::is_empty) {
            return Err("CUDA Graph has an unused result or a missing dependency");
        }

        let width = streams.iter().max().unwrap() + 1;
        let mut plan = Self {
            streams: width,
            waits: vec![],
            slots: vec![0],
        };
        let mut last = vec![0; width];
        // A vector clock holds the latest completed version on each stream
        // implied by stream order and the actual waits. Source order alone
        // cannot establish that an independent branch has finished reading.
        let mut clocks = vec![vec![0; width]];
        let mut occupants: Vec<usize> = vec![];
        for (i, &(reads, to, _)) in nodes.iter().enumerate() {
            let previous = last[to];
            let mut clock = clocks[previous].clone();
            let mut joined = to == 0 || previous != 0;
            let mut inputs = [0; 2];
            inputs[..reads.len()].copy_from_slice(reads);
            inputs[..reads.len()].sort_unstable_by(|a, b| b.cmp(a));
            for &version in &inputs[..reads.len()] {
                let from = streams[version];
                if joined && clock[from] >= version {
                    continue;
                }
                plan.waits.push(GraphWait {
                    version,
                    from,
                    to,
                    wait_after: version.max(previous),
                });
                for (seen, &published) in clock.iter_mut().zip(&clocks[version]) {
                    *seen = (*seen).max(published);
                }
                joined = true;
            }
            let write = i + 1;
            let slot = if write == count {
                0
            } else if let Some(index) = occupants.iter().position(|&old| {
                shapes[old] == shapes[write] && readers[old].iter().all(|&r| clock[streams[r]] >= r)
            }) {
                occupants[index] = write;
                index + 1
            } else {
                occupants.push(write);
                occupants.len()
            };
            plan.slots.push(slot);
            clock[to] = write;
            clocks.push(clock);
            last[to] = write;
        }
        if last[1..].contains(&0) {
            return Err("gpu.capture requires a launch to use every secondary stream");
        }
        if streams[count] != 0 {
            plan.waits.push(GraphWait {
                version: count,
                from: streams[count],
                to: 0,
                wait_after: count,
            });
        }
        // Keep evidence in recording order, including waits brought forward
        // to the producer's boundary on an otherwise idle stream.
        plan.waits.sort_by_key(|edge| edge.wait_after);
        Ok(plan)
    }
}
