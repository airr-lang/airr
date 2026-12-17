//! The planner chooses the device for each node. It cannot change an
//! operation, reorder its operands, or change the graph's result.
use super::LINKED;
use crate::value::{TensorOp, TensorPartition, TensorProgram};
use airr_plugin::{Graph, Node, Plan, Result};
use std::collections::BTreeSet;

pub(crate) fn partition(
    name: &str,
    program: &TensorProgram,
    inputs: usize,
    ordinal: i32,
    explain: bool,
) -> Result<TensorPartition> {
    let planner = LINKED
        .get()
        .and_then(|r| r.planner(name))
        .ok_or_else(|| format!("unknown planner {name}"))?;
    let nodes = program
        .nodes
        .iter()
        .map(|n| {
            let op =
                n.op.definition()
                    .ok_or("expected a registered f32 operation")?;
            Ok(Node {
                inputs: &n.inputs,
                name: op.name,
                tensor_ir: matches!(n.op, TensorOp::Add | TensorOp::Matmul | TensorOp::Relu),
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let graph = Graph {
        inputs,
        nodes: &nodes,
        output: program.output,
        ordinal,
    };
    let plan = planner(&graph)?;
    let gpu = check(&graph, &plan)?;
    if explain {
        eprintln!(
            "plugins offload={name} cuda={ordinal} nodes={} gpu={gpu:?} copies={:?}",
            nodes.len(),
            plan.copies
        );
    }
    Ok(TensorPartition { ordinal, gpu })
}

fn check(graph: &Graph<'_>, plan: &Plan) -> Result<Vec<usize>> {
    if plan.nodes.len() != graph.nodes.len() {
        return Err("incomplete graph placement".into());
    }
    let mut device = vec![true; graph.inputs];
    let mut gpu = Vec::new();
    let mut copies = BTreeSet::new();
    for (i, (node, step)) in graph.nodes.iter().zip(&plan.nodes).enumerate() {
        if step.inputs != node.inputs {
            return Err(format!("operand signature mismatch at node {i}"));
        }
        if step.on_gpu {
            if !node.tensor_ir {
                return Err(format!("no TensorIR implementation for {}", node.name));
            }
            gpu.push(i);
        }
        for &input in node.inputs {
            if device[input] != step.on_gpu {
                copies.insert(input);
            }
        }
        device.push(step.on_gpu);
    }
    if !device[graph.output] {
        copies.insert(graph.output);
    }
    if plan.copies.len() != copies.len()
        || plan.copies.iter().copied().collect::<BTreeSet<_>>() != copies
    {
        return Err(format!("copy dependencies must cover {copies:?} exactly"));
    }
    Ok(gpu)
}
