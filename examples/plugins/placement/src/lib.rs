use airr_plugin::prelude::*;
use std::collections::BTreeSet;

pub fn register(registry: &mut Registry) -> Result<()> {
    registry.offload("local", split)
}

// Keep addition on the CPU to make both copy directions observable.
fn split(graph: &Graph<'_>) -> Result<Plan> {
    let nodes: Vec<_> = graph
        .nodes
        .iter()
        .map(|n| Placement {
            inputs: n.inputs.to_vec(),
            on_gpu: n.tensor_ir && n.name != "airr.tensor.add",
        })
        .collect();
    let cuda = |id: usize| id < graph.inputs || nodes[id - graph.inputs].on_gpu;
    let mut copies = BTreeSet::new();
    for node in &nodes {
        for &id in &node.inputs {
            if cuda(id) != node.on_gpu {
                copies.insert(id);
            }
        }
    }
    if !cuda(graph.output) {
        copies.insert(graph.output);
    }
    Ok(Plan {
        nodes,
        copies: copies.into_iter().collect(),
    })
}
