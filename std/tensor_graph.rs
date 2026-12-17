//! Single-block f32 graph. Value numbers are inputs followed by node results.
//! Keep the logical graph until after shape inference so other transformations
//! can still see the original operands, axis mappings and source locations.
use super::{Error, NumericRule, Operator, Tensor, TensorSpec};
use std::fmt::Write;
use std::sync::Arc;
#[path = "tensor_diff.rs"]
mod diff;
#[path = "tensor_fp16_graph.rs"]
mod fp16;
pub use fp16::{Fp16Executable, Fp16Graph};
pub use diff::Derivative;
#[cfg(feature = "tensor-ir")]
#[path = "tensor_dispatch.rs"]
mod dispatch;
#[path = "tensor_registration.rs"]
mod registration;
#[cfg(feature = "tensor-ir")]
#[path = "tensor_schedule.rs"]
mod schedule;
#[path = "tensor_symbolic.rs"]
pub(super) mod symbolic;

type Spec = TensorSpec<f32>;

#[derive(Clone, Copy, PartialEq, Eq)]
enum HloTarget {
    Xla,
    Fp16Product,
    #[cfg(feature = "tensor-ir")]
    TensorIr,
}

#[derive(Clone, Copy)]
pub struct Node<'a> {
    pub op: &'static Operator,
    pub inputs: &'a [usize],
    pub location: &'static str,
}

// Transformed graphs own their operand lists. The public builder accepts
// borrowed lists so both generated Rust and run-time rewrites can use it.
#[derive(Clone)]
struct Operation {
    op: &'static Operator,
    inputs: Box<[usize]>,
    location: &'static str,
}

impl Operation {
    fn view(&self) -> Node<'_> {
        Node {
            op: self.op,
            inputs: &self.inputs,
            location: self.location,
        }
    }
}

#[derive(Clone)]
pub struct Graph {
    pub(super) inputs: usize,
    nodes: Arc<[Operation]>,
    specs: Vec<Spec>,
    pub(super) result: usize,
    registration: Option<std::sync::Arc<registration::Registration>>,
}

// Forwarded locals in the Rust host need a valid inert initial value.
impl Default for Graph {
    fn default() -> Self {
        Self {
            inputs: 1,
            nodes: Arc::default(),
            specs: vec![Spec::default()],
            result: 0,
            registration: None,
        }
    }
}

// The immutable operators, operand IDs and source locations are shared by
// every specialization of a trace. Only concrete specs and backend plans vary.
fn operations(nodes: &[Node]) -> Arc<[Operation]> {
    nodes
        .iter()
        .map(|n| Operation {
            op: n.op,
            inputs: n.inputs.into(),
            location: n.location,
        })
        .collect()
}

fn infer_specs<S>(
    mut specs: Vec<S>,
    nodes: &[Operation],
    result: usize,
    infer: impl Fn(&Operator, &[&S]) -> Result<S, Error>,
) -> Result<Vec<S>, Error> {
    if specs.is_empty() || result >= specs.len() + nodes.len() {
        return Err(Error::Shape("invalid tensor graph signature".into()));
    }
    specs.reserve(nodes.len());
    for node in nodes {
        if let NumericRule::SubtractScalar(rhs) = node.op.numeric
            && rhs as f32 as i128 != rhs as i128
        {
            return Err(Error::Overflow("inexact tensor scalar conversion"));
        }
        let args = node
            .inputs
            .iter()
            .map(|&id| {
                specs.get(id).ok_or_else(|| {
                    Error::Shape(format!("{}: invalid tensor operand {id}", node.location))
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let spec = infer(node.op, &args).map_err(|e| match e {
            Error::Shape(s) => Error::Shape(format!("{}: {s}", node.location)),
            _ => e,
        })?;
        specs.push(spec);
    }
    Ok(specs)
}

impl Graph {
    pub fn new(inputs: &[&Spec], nodes: &[Node], result: usize) -> Result<Self, Error> {
        Self::specialize(inputs, operations(nodes), result)
    }

    fn specialize(inputs: &[&Spec], nodes: Arc<[Operation]>, result: usize) -> Result<Self, Error> {
        let specs = infer_specs(
            inputs.iter().map(|&s| s.clone()).collect(),
            &nodes,
            result,
            Operator::infer,
        )?;
        Ok(Self {
            inputs: inputs.len(),
            nodes,
            specs,
            result,
            registration: None,
        })
    }

    pub fn output(&self) -> &Spec {
        &self.specs[self.result]
    }

    pub fn nodes(&self) -> Vec<Node<'_>> {
        self.nodes.iter().map(Operation::view).collect()
    }
    pub fn specs(&self) -> &[Spec] {
        &self.specs
    }

    pub fn stablehlo(&self) -> String {
        self.emit_region(
            HloTarget::Xla,
            0..self.inputs,
            0..self.nodes.len(),
            self.result,
        )
    }

    #[cfg(feature = "tensor-ir")]
    fn empty_contraction(&self, index: usize) -> bool {
        let node = &self.nodes[index];
        let x = &self.specs[node.inputs[0]];
        match node.op.numeric {
            NumericRule::Matmul => x.shape()[1] == 0,
            NumericRule::ReduceTo => x.numel() == 0,
            _ => false,
        }
    }

    fn emit_region(
        &self,
        target: HloTarget,
        feeds: impl Iterator<Item = usize>,
        nodes: impl Iterator<Item = usize>,
        output: usize,
    ) -> String {
        let ty = |i: usize| {
            let mut s = "tensor<".to_string();
            for n in self.specs[i].shape() {
                write!(s, "{n}x").unwrap();
            }
            s.push_str(if target == HloTarget::Fp16Product && i < 2 { "f16>" } else { "f32>" });
            s
        };
        let args = feeds
            .map(|i| format!("%v{i}: {}", ty(i)))
            .collect::<Vec<_>>()
            .join(", ");
        let result = ty(output);
        let mut text = format!("module {{\n  func.func @main({args}) -> {result} {{\n");
        for index in nodes {
            let node = &self.nodes[index];
            let id = self.inputs + index;
            let out = ty(id);
            let name = node
                .location
                .replace('\\', "\\5C")
                .replace('"', "\\22")
                .replace('\n', "\\0A")
                .replace('\r', "\\0D");
            let loc = format!("loc(\"{name}\")");
            match (node.op.numeric, node.inputs.as_ref()) {
                #[cfg(feature = "tensor-ir")]
                (NumericRule::Matmul | NumericRule::ReduceTo, _)
                    if target == HloTarget::TensorIr && self.empty_contraction(index) =>
                {
                    writeln!(
                        text,
                        "    %v{id} = stablehlo.constant dense<0.0> : {out} {loc}"
                    )
                    .unwrap();
                }
                (NumericRule::Matmul, [a, b]) => {
                    writeln!(text, "    %v{id} = stablehlo.dot_general %v{a}, %v{b}, contracting_dims = [1] x [0], precision = [HIGHEST, HIGHEST] : ({}, {}) -> {out} {loc}", ty(*a), ty(*b)).unwrap();
                }
                (NumericRule::Transpose, [x]) => {
                    writeln!(text, "    %v{id} = stablehlo.transpose %v{x}, dims = [1, 0] : ({}) -> {out} {loc}", ty(*x)).unwrap();
                }
                (NumericRule::ReluGrad, [x, seed]) => {
                    let mask = out.replace("f32>", "i1>");
                    writeln!(
                        text,
                        "    %z{id} = stablehlo.constant dense<0.0> : {out} {loc}"
                    )
                    .unwrap();
                    writeln!(text, "    %p{id} = stablehlo.compare GT, %v{x}, %z{id}, FLOAT : ({out}, {out}) -> {mask} {loc}").unwrap();
                    writeln!(text, "    %v{id} = stablehlo.select %p{id}, %v{seed}, %z{id} : {mask}, {out} {loc}").unwrap();
                }
                (NumericRule::ExpandTo, [x, _]) => {
                    let rank = self.specs[id].ndim();
                    let axes: Vec<_> = (rank - self.specs[*x].ndim()..rank).collect();
                    writeln!(text, "    %v{id} = stablehlo.broadcast_in_dim %v{x}, dims = {axes:?} : ({}) -> {out} {loc}", ty(*x)).unwrap();
                }
                (NumericRule::ReduceTo, [x, _]) => {
                    let source = &self.specs[*x];
                    let map = self.specs[id]
                        .broadcast_axes(source.shape())
                        .expect("validated reduction");
                    let mut reduced = String::from("tensor<");
                    let mut axes = Vec::new();
                    for (i, axis) in map.iter().enumerate() {
                        if axis.is_none() {
                            axes.push(i);
                        } else {
                            write!(reduced, "{}x", source.shape()[i]).unwrap();
                        }
                    }
                    reduced.push_str("f32>");
                    let result = if reduced == out {
                        format!("%v{id}")
                    } else {
                        format!("%sum{id}")
                    };
                    writeln!(
                        text,
                        "    %z{id} = stablehlo.constant dense<0.0> : tensor<f32> {loc}"
                    )
                    .unwrap();
                    writeln!(text, "    {result} = stablehlo.reduce(%v{x} init: %z{id}) applies stablehlo.add across dimensions = {axes:?} : ({}, tensor<f32>) -> {reduced} {loc}", ty(*x)).unwrap();
                    if reduced != out {
                        writeln!(
                            text,
                            "    %v{id} = stablehlo.reshape {result} : ({reduced}) -> {out} {loc}"
                        )
                        .unwrap();
                    }
                }
                (NumericRule::Add | NumericRule::Multiply, [a, b]) => {
                    let operation = if node.op.numeric == NumericRule::Add {
                        "add"
                    } else {
                        "multiply"
                    };
                    let mut broadcast = |input: usize, side: char| {
                        if self.specs[input].shape() == self.specs[id].shape() {
                            return format!("%v{input}");
                        }
                        let rank = self.specs[id].ndim();
                        let axes: Vec<_> = (rank - self.specs[input].ndim()..rank).collect();
                        let value = format!("%b{id}{side}");
                        writeln!(text, "    {value} = stablehlo.broadcast_in_dim %v{input}, dims = {axes:?} : ({}) -> {out} {loc}", ty(input)).unwrap();
                        value
                    };
                    let lhs = broadcast(*a, 'l');
                    let rhs = broadcast(*b, 'r');
                    writeln!(
                        text,
                        "    %v{id} = stablehlo.{operation} {lhs}, {rhs} : {out} {loc}"
                    )
                    .unwrap();
                }
                (NumericRule::SubtractScalar(rhs), [x]) => {
                    writeln!(
                        text,
                        "    %c{id} = stablehlo.constant dense<{rhs}.0> : {out} {loc}"
                    )
                    .unwrap();
                    writeln!(
                        text,
                        "    %v{id} = stablehlo.subtract %v{x}, %c{id} : {out} {loc}"
                    )
                    .unwrap();
                }
                (NumericRule::Relu, [x]) => {
                    writeln!(
                        text,
                        "    %z{id} = stablehlo.constant dense<0.0> : {out} {loc}"
                    )
                    .unwrap();
                    // CUDA Tile maxf propagates NaN and selects positive zero
                    // for mixed signs. Its lowering does not accept bitcast.
                    if target != HloTarget::Xla {
                        writeln!(
                            text,
                            "    %v{id} = stablehlo.maximum %v{x}, %z{id} : {out} {loc}"
                        )
                        .unwrap();
                        continue;
                    }
                    // This XLA CPU folds abs(maximum(x, 0)) back to maximum,
                    // which can retain -0.0. Clear the sign bit explicitly
                    // after the maximum. All numeric results are nonnegative.
                    let bits = out.replace("f32>", "i32>");
                    writeln!(
                        text,
                        "    %m{id} = stablehlo.maximum %v{x}, %z{id} : {out} {loc}"
                    )
                    .unwrap();
                    writeln!(
                        text,
                        "    %i{id} = stablehlo.bitcast_convert %m{id} : ({out}) -> {bits} {loc}"
                    )
                    .unwrap();
                    writeln!(
                        text,
                        "    %mask{id} = stablehlo.constant dense<2147483647> : {bits} {loc}"
                    )
                    .unwrap();
                    writeln!(
                        text,
                        "    %pos{id} = stablehlo.and %i{id}, %mask{id} : {bits} {loc}"
                    )
                    .unwrap();
                    writeln!(
                        text,
                        "    %v{id} = stablehlo.bitcast_convert %pos{id} : ({bits}) -> {out} {loc}"
                    )
                    .unwrap();
                }
                _ => unreachable!("graph checked during construction"),
            }
        }
        write!(text, "    return %v{output} : {result}\n  }}\n}}").unwrap();
        text
    }

    pub fn native(&self) -> Executable {
        Executable {
            graph: self.selected("cpu").clone(),
            backend: Backend::Native,
        }
    }

    #[cfg(feature = "pjrt")]
    pub fn xla(&self) -> Result<Executable, Error> {
        self.pjrt(super::pjrt::Target::Cpu)
    }

    #[cfg(feature = "pjrt")]
    pub fn xla_cuda(&self, ordinal: i32) -> Result<Executable, Error> {
        self.pjrt(super::pjrt::Target::Cuda(ordinal))
    }

    #[cfg(feature = "pjrt")]
    pub fn xla_tpu(&self, ordinal: i32) -> Result<Executable, Error> {
        self.pjrt(super::pjrt::Target::Tpu(ordinal))
    }

    #[cfg(feature = "pjrt")]
    fn pjrt(&self, target: super::pjrt::Target) -> Result<Executable, Error> {
        let graph = self.selected("xla");
        let program = super::pjrt::Program::compile(&graph.stablehlo(), target)?;
        Ok(Executable {
            graph: graph.clone(),
            backend: Backend::Xla(std::rc::Rc::new(program)),
        })
    }

    #[cfg(feature = "tensor-ir")]
    pub fn tensor_ir(&self, ordinal: i32) -> Result<Executable, Error> {
        let graph = self.selected("tensor_ir");
        schedule::require_tensor_ir(graph)?;
        let program = graph.compile_tensor_ir(
            ordinal,
            (0..graph.inputs).collect(),
            0..graph.nodes.len(),
            graph.result,
        )?;
        Ok(Executable {
            graph: graph.clone(),
            backend: Backend::TensorIr(std::rc::Rc::new(program)),
        })
    }
}

#[cfg(feature = "tensor-ir")]
struct TensorIr {
    feeds: Vec<usize>,
    gpu: super::ir::Gpu,
}

#[cfg(feature = "tensor-ir")]
impl TensorIr {
    fn run(
        &self,
        inputs: &[&Tensor<f32>],
        output: &Spec,
        stream: Option<&super::CudaStream>,
    ) -> Result<Tensor<f32>, Error> {
        // Check the whole public signature even if the kernel only writes a constant.
        let (_, resident) = super::cuda::placement(inputs, None, self.gpu.ordinal(), stream)?;
        let args = self.feeds.iter().map(|&id| inputs[id]);
        self.gpu
            .launch(args, output, stream, false)?
            .publish(output, resident)
    }
}

/// Cloning an AirR local shares the compiled program and its owning handles.
#[derive(Clone, Default)]
enum Backend {
    #[default]
    Native,
    #[cfg(feature = "pjrt")]
    Xla(std::rc::Rc<super::pjrt::Program>),
    #[cfg(feature = "tensor-ir")]
    TensorIr(std::rc::Rc<TensorIr>),
    #[cfg(feature = "tensor-ir")]
    Mixed(std::rc::Rc<schedule::Program>),
    #[cfg(feature = "tensor-ir")]
    Dispatch(std::rc::Rc<dispatch::Dispatch>),
}

#[derive(Clone, Default)]
pub struct Executable {
    graph: Graph,
    backend: Backend,
}

impl Executable {
    pub fn explain(&self) -> String {
        let text = self.description();
        #[cfg(feature = "tensor-ir")]
        if matches!(self.backend, Backend::Dispatch(_) | Backend::Mixed(_)) {
            return text;
        }
        format!("{text} (manual)")
    }

    fn description(&self) -> String {
        let text = self.plan_description();
        #[cfg(feature = "tensor-ir")]
        if matches!(self.backend, Backend::Dispatch(_)) {
            return text;
        }
        self.graph.describe(text)
    }

    fn plan_description(&self) -> String {
        let target = match &self.backend {
            Backend::Native => "cpu native".to_owned(),
            #[cfg(feature = "pjrt")]
            Backend::Xla(program) => program.description.clone(),
            #[cfg(feature = "tensor-ir")]
            Backend::TensorIr(program) => format!("cuda:{} tensor_ir", program.gpu.ordinal()),
            #[cfg(feature = "tensor-ir")]
            Backend::Mixed(program) => return program.explain(&self.graph),
            #[cfg(feature = "tensor-ir")]
            Backend::Dispatch(dispatch) => return dispatch.explain(),
        };
        let ops = self
            .graph
            .nodes
            .iter()
            .map(|node| node.op.name)
            .collect::<Vec<_>>()
            .join(", ");
        format!("{target} [{ops}]")
    }

    #[cfg(all(feature = "tensor-ir", feature = "simt"))]
    pub(super) fn capture_kernel(&self, x: &Tensor<f32>) -> Result<&super::ir::Gpu, Error> {
        self.validate(&[x])?;
        let Backend::TensorIr(program) = &self.backend else {
            return Err(Error::Backend(
                "CUDA Graph requires an explicit TensorIR executable".into(),
            ));
        };
        if program.feeds != [0] || x.numel() == 0 || self.graph.output() != x.spec() {
            return Err(Error::Shape(
                "CUDA Graph requires a nonempty unary TensorIR schedule preserving shape".into(),
            ));
        }
        Ok(&program.gpu)
    }

    fn validate(&self, inputs: &[&Tensor<f32>]) -> Result<(), Error> {
        let g = &self.graph;
        if inputs.len() != g.inputs || inputs.is_empty() {
            return Err(Error::Shape(format!(
                "graph expects {} arguments",
                g.inputs
            )));
        }
        for (i, x) in inputs.iter().enumerate() {
            if x.spec() != &g.specs[i] {
                return Err(Error::Shape(g.describe(format!(
                    "graph input {i} expects {:?}, received {:?}",
                    g.specs[i].shape(),
                    x.shape()
                ))));
            }
        }
        Ok(())
    }

    #[cfg(feature = "cuda-driver")]
    pub fn run_on(
        &self,
        inputs: &[&Tensor<f32>],
        stream: &super::CudaStream,
    ) -> Result<Tensor<f32>, Error> {
        self.validate(inputs)?;
        #[cfg(feature = "tensor-ir")]
        match &self.backend {
            Backend::TensorIr(program) => {
                return program.run(inputs, self.graph.output(), Some(stream));
            }
            Backend::Mixed(program) => return program.run(&self.graph, inputs, Some(stream)),
            Backend::Dispatch(dispatch) => return dispatch.run(&self.graph, inputs, Some(stream)),
            _ => (),
        }
        let _ = stream;
        Err(Error::Backend(
            "CPU executable cannot use a CUDA stream".into(),
        ))
    }

    pub fn run(&self, inputs: &[&Tensor<f32>]) -> Result<Tensor<f32>, Error> {
        self.validate(inputs)?;
        let g = &self.graph;
        match &self.backend {
            #[cfg(feature = "tensor-ir")]
            Backend::TensorIr(program) => return program.run(inputs, g.output(), None),
            #[cfg(feature = "tensor-ir")]
            Backend::Mixed(program) => return program.run(g, inputs, None),
            #[cfg(feature = "tensor-ir")]
            Backend::Dispatch(dispatch) => return dispatch.run(g, inputs, None),
            _ => (),
        }
        for input in inputs {
            input.host_slice()?;
        }
        #[cfg(feature = "pjrt")]
        if let Backend::Xla(program) = &self.backend {
            return program.run(inputs, g.output());
        }
        let mut values: Vec<Tensor<f32>> = Vec::with_capacity(g.nodes.len());
        for node in g.nodes.iter() {
            let args = node
                .inputs
                .iter()
                .map(|&i| {
                    if i < g.inputs {
                        inputs[i]
                    } else {
                        &values[i - g.inputs]
                    }
                })
                .collect::<Vec<_>>();
            let value = node.op.execute(&args)?;
            values.push(value);
        }
        if g.result < g.inputs {
            Ok(inputs[g.result].clone())
        } else {
            Ok(values.swap_remove(g.result - g.inputs))
        }
    }
}
