//! Compile a fixed partition before submitting any work. The same executor
//! serves explicit fallback and the candidates of the latency policy.
use super::super::{CudaStream, cuda, ir};
use super::{
    Backend, Error, Executable, Graph, HloTarget, NumericRule, Operation, Tensor, TensorIr,
};
use std::{borrow::Cow, collections::BTreeSet, ops::Range, rc::Rc};

pub(super) fn supported(node: &Operation) -> bool {
    matches!(
        node.op.numeric,
        NumericRule::Add
            | NumericRule::Matmul
            | NumericRule::Relu
            | NumericRule::Transpose
            | NumericRule::ReluGrad
            | NumericRule::ReduceTo
            | NumericRule::ExpandTo
    )
}

pub(super) fn require_tensor_ir(graph: &Graph) -> Result<(), Error> {
    if let Some(node) = graph.nodes.iter().find(|node| !supported(node)) {
        return Err(Error::Backend(graph.describe(format!(
            "{}: no TensorIR implementation for {}",
            node.location, node.op.name
        ))));
    }
    Ok(())
}

struct Region {
    nodes: Range<usize>,
    feeds: Vec<usize>,
    gpu: Option<ir::Gpu>,
}

pub(super) struct Program {
    device: Rc<cuda::Device>,
    regions: Vec<Region>,
    mapped: Vec<bool>,
    retire: Vec<Vec<usize>>,
    // Explicit CUDA fallback always returns CUDA. A latency candidate is
    // specialized to the caller's input device and also returns there.
    input: Option<super::super::Device>,
}

impl Graph {
    // Trace backwards from the region result. An empty dot sums to +0 and
    // reads neither operand. Its producers can themselves have empty shapes,
    // which must not appear in the TensorIR entrypoint or its body.
    fn tensor_ir_hlo(
        &self,
        mut feeds: Vec<usize>,
        nodes: Range<usize>,
        output: usize,
    ) -> (Vec<usize>, Option<String>, Rc<[&'static str]>) {
        if self.specs[output].numel() == 0 {
            return (vec![], None, Rc::from([]));
        }
        let mut needed = BTreeSet::from([output]);
        let mut live = Vec::new();
        for i in nodes.rev() {
            if needed.remove(&(self.inputs + i)) {
                live.push(i);
                if !self.empty_contraction(i) {
                    let node = &self.nodes[i];
                    if matches!(
                        node.op.numeric,
                        NumericRule::ReduceTo | NumericRule::ExpandTo
                    ) {
                        // The second input supplies only the inferred shape.
                        needed.insert(node.inputs[0]);
                    } else {
                        needed.extend(node.inputs.iter().copied());
                    }
                }
            }
        }
        // Keep the original argument and transfer order for surviving values.
        feeds.retain(|id| needed.contains(id));
        let sites = live.iter().rev().map(|&i| self.nodes[i].location).collect();
        let hlo = self.emit_region(
            HloTarget::TensorIr,
            feeds.iter().copied(),
            live.into_iter().rev(),
            output,
        );
        (feeds, Some(hlo), sites)
    }

    pub(super) fn compile_tensor_ir(
        &self,
        ordinal: i32,
        feeds: Vec<usize>,
        nodes: Range<usize>,
        output: usize,
    ) -> Result<TensorIr, Error> {
        let (feeds, hlo, sites) = self.tensor_ir_hlo(feeds, nodes, output);
        let gpu = ir::Gpu::compile(ordinal, hlo.as_deref(), sites)?;
        Ok(TensorIr { feeds, gpu })
    }

    /// TensorIR has one result slot. Cut a GPU region earlier if another
    /// value escapes it. CPU regions can keep any number of intermediate values.
    fn regions(&self, on_gpu: &[bool]) -> Vec<Range<usize>> {
        let mut last = vec![0; self.specs.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            for &id in &node.inputs {
                last[id] = i;
            }
        }
        last[self.result] = self.nodes.len();
        let mut regions = Vec::new();
        let mut first = 0;
        while first < self.nodes.len() {
            let gpu = on_gpu[first];
            let mut end = first + 1;
            while end < self.nodes.len() && on_gpu[end] == gpu {
                end += 1;
            }
            let mut cut = end;
            let base = regions.len();
            if gpu {
                for i in (first..end - 1).rev() {
                    if last[self.inputs + i] >= cut {
                        regions.push(i + 1..cut);
                        cut = i + 1;
                    }
                }
            }
            regions.push(first..cut);
            regions[base..].reverse();
            first = end;
        }
        regions
    }

    fn feeds(&self, nodes: Range<usize>) -> Vec<usize> {
        let mut feeds = Vec::new();
        for node in &self.nodes[nodes.clone()] {
            for &id in &node.inputs {
                if id < self.inputs + nodes.start && !feeds.contains(&id) {
                    feeds.push(id);
                }
            }
        }
        feeds
    }

    // A CPU instruction borrows its inputs until it returns. A GPU region
    // takes its own references at submission, including cross-stream feeds.
    // Do not keep a second copy of either placement until graph exit.
    fn retirements(&self, regions: &[Region]) -> Vec<Vec<usize>> {
        let mut last: Vec<_> = (0..self.specs.len())
            .map(|id| id.checked_sub(self.inputs))
            .collect();
        for region in regions {
            if region.gpu.is_some() {
                for &id in &region.feeds {
                    last[id] = Some(region.nodes.end - 1);
                }
            } else {
                for i in region.nodes.clone() {
                    for &id in &self.nodes[i].inputs {
                        last[id] = Some(i);
                    }
                }
            }
        }
        last[self.result] = None;
        let mut retire = vec![vec![]; self.nodes.len()];
        for (id, after) in last.into_iter().enumerate() {
            if let Some(i) = after {
                retire[i].push(id);
            }
        }
        retire
    }

    // Map only intermediate values crossing devices. Existing graph inputs
    // retain their storage and the result must be accessible on the GPU.
    fn boundary_values(&self, on_gpu: &[bool]) -> Vec<bool> {
        let mut mapped = vec![false; self.specs.len()];
        for (index, node) in self.nodes.iter().enumerate() {
            for &id in &node.inputs {
                if id >= self.inputs && on_gpu[id - self.inputs] != on_gpu[index] {
                    mapped[id] = true;
                }
            }
        }
        if self.result >= self.inputs && !on_gpu[self.result - self.inputs] {
            mapped[self.result] = true;
        }
        mapped
    }

    pub fn cuda_with_cpu_fallback(&self, ordinal: i32) -> Result<Executable, Error> {
        self.selected("tensor_ir").fallback_plan(ordinal)
    }

    /// Execute a checked placement on the original f32 graph. Reconstruct
    /// regions, copies and lifetimes from the actual edges at runtime.
    #[doc(hidden)]
    pub fn cuda_partition(&self, ordinal: i32, gpu: &[usize]) -> Result<Executable, Error> {
        let mut placement = vec![false; self.nodes.len()];
        for &id in gpu {
            if id >= placement.len() || placement[id] || !supported(&self.nodes[id]) {
                return Err(Error::Backend(format!("invalid TensorIR placement at node {id}")));
            }
            placement[id] = true;
        }
        let device = cuda::Device::open(ordinal)?;
        self.partition(device, &placement, vec![false; self.specs.len()], None)
    }

    fn fallback_plan(&self, ordinal: i32) -> Result<Executable, Error> {
        let device = cuda::Device::open(ordinal)?;
        let on_gpu: Vec<_> = self.nodes.iter().map(supported).collect();
        let mapped = match std::env::var("AIRR_CUDA_FALLBACK_MEMORY").as_deref() {
            Ok("copy") | Err(std::env::VarError::NotPresent) => vec![false; self.specs.len()],
            Ok("mapped") if device.can_map_host()? => self.boundary_values(&on_gpu),
            Ok("mapped") => {
                return Err(Error::Backend(format!(
                    "cuda:{ordinal} cannot map host memory"
                )));
            }
            _ => {
                return Err(Error::Backend(
                    "AIRR_CUDA_FALLBACK_MEMORY must be copy or mapped".into(),
                ));
            }
        };
        self.partition(device, &on_gpu, mapped, None)
    }

    pub(super) fn partition(
        &self,
        device: Rc<cuda::Device>,
        on_gpu: &[bool],
        mapped: Vec<bool>,
        input: Option<super::super::Device>,
    ) -> Result<Executable, Error> {
        let mut regions = Vec::new();
        for nodes in self.regions(on_gpu) {
            let feeds = self.feeds(nodes.clone());
            let (feeds, gpu) = if on_gpu[nodes.start] {
                let output = self.inputs + nodes.end - 1;
                let program =
                    self.compile_tensor_ir(device.ordinal, feeds, nodes.clone(), output)?;
                (program.feeds, Some(program.gpu))
            } else {
                (feeds, None)
            };
            regions.push(Region { nodes, feeds, gpu });
        }
        Ok(Executable {
            graph: self.clone(),
            backend: Backend::Mixed(Rc::new(Program {
                device,
                retire: self.retirements(&regions),
                regions,
                mapped,
                input,
            })),
        })
    }
}

impl Program {
    pub(super) fn explain(&self, g: &Graph) -> String {
        use std::fmt::Write;
        let resident = self.input != Some(super::super::Device::Cpu);
        let mut text = match self.input {
            None => format!(
                "cuda:{} with resident inputs (CPU fallback enabled)",
                self.device.ordinal
            ),
            Some(device) => format!(
                "input/output {device}, CUDA target cuda:{}",
                self.device.ordinal
            ),
        };
        let mut host = vec![false; g.specs.len()];
        let mut gpu = vec![false; g.specs.len()];
        if resident {
            gpu[..g.inputs].fill(true);
        } else {
            host[..g.inputs].fill(true);
        }
        for region in &self.regions {
            let (available, direction, backend) = if region.gpu.is_some() {
                (&mut gpu, "HtoD", "tensor_ir")
            } else {
                (
                    &mut host,
                    "DtoH",
                    if self.input.is_some() {
                        "cpu native"
                    } else {
                        "cpu fallback"
                    },
                )
            };
            for &id in &region.feeds {
                if !available[id] {
                    write!(
                        text,
                        "\n{direction} v{id} {} bytes",
                        g.specs[id].numel() * size_of::<f32>()
                    )
                    .unwrap();
                    available[id] = true;
                }
            }
            let names = g.nodes[region.nodes.clone()]
                .iter()
                .map(|n| n.op.name)
                .collect::<Vec<_>>();
            write!(text, "\n{backend} [{}]", names.join(", ")).unwrap();
            available[g.inputs + region.nodes.start..g.inputs + region.nodes.end].fill(true);
            for id in g.inputs + region.nodes.start..g.inputs + region.nodes.end {
                if self.mapped[id] {
                    write!(
                        text,
                        "\nmapped v{id} {} bytes",
                        g.specs[id].numel() * size_of::<f32>()
                    )
                    .unwrap();
                    host[id] = true;
                    gpu[id] = true;
                }
            }
        }
        if !(if resident {
            gpu[g.result]
        } else {
            host[g.result]
        }) {
            write!(
                text,
                "\n{} v{} {} bytes",
                if resident { "HtoD" } else { "DtoH" },
                g.result,
                g.output().numel() * size_of::<f32>()
            )
            .unwrap();
        }
        text
    }

    pub(super) fn run(
        &self,
        g: &Graph,
        inputs: &[&Tensor<f32>],
        stream: Option<&CudaStream>,
    ) -> Result<Tensor<f32>, Error> {
        let ordinal = self.device.ordinal;
        let (_, resident) = cuda::placement(inputs, None, ordinal, stream)?;
        // Cache both placements by SSA value, so multiple uses across a
        // boundary share the same transfer. Validate shapes before this point.
        let mut host = vec![None; g.specs.len()];
        let mut gpu = vec![None; g.specs.len()];
        for (id, &x) in inputs.iter().enumerate() {
            if resident {
                gpu[id] = Some(x.clone());
            } else {
                host[id] = Some(Cow::Borrowed(x));
            }
        }
        for region in &self.regions {
            if let Some(kernel) = &region.gpu {
                for &id in &region.feeds {
                    if gpu[id].is_none() {
                        gpu[id] = Some(host[id].as_ref().unwrap().to_device(ordinal)?);
                    }
                }
                let args = region.feeds.iter().map(|&i| gpu[i].as_ref().unwrap());
                let result = g.inputs + region.nodes.end - 1;
                let spec = &g.specs[result];
                let dest = kernel.launch(args, spec, stream, self.mapped[result])?;
                gpu[result] = Some(dest.publish(spec, true)?);
                for &id in &self.retire[region.nodes.end - 1] {
                    host[id] = None;
                    gpu[id] = None;
                }
            } else {
                for &id in &region.feeds {
                    if !self.mapped[id] && host[id].is_none() {
                        host[id] = Some(Cow::Owned(gpu[id].as_ref().unwrap().to_cpu()?));
                    }
                }
                for i in region.nodes.clone() {
                    let node = &g.nodes[i];
                    let args: Vec<_> = node
                        .inputs
                        .iter()
                        .map(|&id| host[id].as_deref().or(gpu[id].as_ref()).unwrap())
                        .collect();
                    let plan = node.op.plan_from(&args, Tensor::cpu_operand)?;
                    let result = g.inputs + i;
                    if self.mapped[result] {
                        let current = self.device.enter()?;
                        gpu[result] = Some(current.stream(stream)?.execute_mapped(plan)?);
                    } else {
                        host[result] = Some(Cow::Owned(plan.execute()?));
                    }
                    for &id in &self.retire[i] {
                        host[id] = None;
                        gpu[id] = None;
                    }
                }
            }
        }
        if self.input == Some(super::super::Device::Cpu) {
            return match host[g.result].take() {
                Some(result) => Ok(result.into_owned()),
                None => gpu[g.result].as_ref().unwrap().to_cpu(),
            };
        }
        match gpu[g.result].take() {
            Some(result) => Ok(result),
            None => host[g.result].as_ref().unwrap().to_device(ordinal),
        }
    }
}
