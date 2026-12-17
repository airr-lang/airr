//! Named dimensions live only in the traced signature. The device compiler,
//! allocator and concrete operators always receive fully checked dimensions.
use super::super::{Device, Element, ShapeRule, TensorSpec, lru::Cache};
use super::{
    Error, Executable, Graph, Node, Operation, Operator, Spec, Tensor, infer_specs, operations,
};
use std::sync::Arc;
use std::{cell::Cell, collections::BTreeMap, fmt, marker::PhantomData, rc::Rc};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Dimension {
    Fixed(i64),
    Named(String),
    /// The length is determined by the producer. An upper bound is not
    /// itself a length and does not imply equality with another such axis.
    Data {
        upper: Option<i64>,
    },
    // A broadcast between independent dimensions can choose either extent.
    // The concrete operator rejects incompatible pairs on specialization.
    Broadcast(Vec<String>),
}

impl fmt::Display for Dimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixed(n) => n.fmt(f),
            Self::Named(s) => s.fmt(f),
            Self::Data { .. } => f.write_str("?"),
            Self::Broadcast(names) => write!(f, "broadcast({})", names.join(", ")),
        }
    }
}

impl Default for Dimension {
    fn default() -> Self {
        Self::Fixed(0)
    }
}

impl Dimension {
    pub fn data(upper: i64) -> Result<Self, Error> {
        if upper < 0 {
            return Err(Error::Shape(format!(
                "negative data dimension upper bound {upper}"
            )));
        }
        Ok(Self::Data { upper: Some(upper) })
    }

    fn broadcast(&self, rhs: &Self) -> Result<Self, Error> {
        use Dimension::*;
        match (self, rhs) {
            (a, b) if a == b => Ok(a.clone()),
            (Fixed(1), b) => Ok(b.clone()),
            (a, Fixed(1)) => Ok(a.clone()),
            (Fixed(a), Fixed(b)) => Err(Error::Shape(format!(
                "cannot broadcast fixed extents {a} and {b}"
            ))),
            (Fixed(n), _) | (_, Fixed(n)) => Ok(Fixed(*n)),
            (Data { upper: Some(a) }, Data { upper: Some(b) }) => Ok(Data {
                upper: Some((*a).max(*b)),
            }),
            (Data { .. }, _) | (_, Data { .. }) => Ok(Data { upper: None }),
            (a, b) => {
                let mut names = vec![];
                for d in [a, b] {
                    match d {
                        Named(s) => names.push(s.clone()),
                        Broadcast(xs) => names.extend_from_slice(xs),
                        Fixed(_) | Data { .. } => unreachable!(),
                    }
                }
                names.sort();
                names.dedup();
                Ok(Broadcast(names))
            }
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolicShape(Vec<Dimension>);

impl SymbolicShape {
    pub fn axis(&self, i: i64) -> Result<Dimension, Error> {
        self.0
            .get(i as usize)
            .cloned()
            .ok_or_else(|| Error::Shape(format!("axis {i} outside rank {}", self.0.len())))
    }
    pub fn spec<T: Element>(&self) -> Result<SymbolicSpec<T>, Error> {
        SymbolicSpec::new(self.0.clone())
    }
}

impl fmt::Display for SymbolicShape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "[{}]",
            self.0
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolicSpec<T> {
    dims: Vec<Dimension>,
    element: PhantomData<T>,
}

impl<T> Default for SymbolicSpec<T> {
    fn default() -> Self {
        Self {
            dims: vec![],
            element: PhantomData,
        }
    }
}

impl<T: Element> From<&TensorSpec<T>> for SymbolicSpec<T> {
    fn from(x: &TensorSpec<T>) -> Self {
        Self {
            dims: x.shape().iter().copied().map(Dimension::Fixed).collect(),
            element: PhantomData,
        }
    }
}
impl<T: Element> From<&SymbolicSpec<T>> for SymbolicSpec<T> {
    fn from(x: &Self) -> Self {
        x.clone()
    }
}

impl<T: Element> SymbolicSpec<T> {
    pub fn new(dims: Vec<Dimension>) -> Result<Self, Error> {
        for (axis, d) in dims.iter().enumerate() {
            match d {
                Dimension::Fixed(n) if *n < 0 => {
                    return Err(Error::Shape(format!("axis {axis} has negative length {n}")));
                }
                Dimension::Named(s) if s.trim().is_empty() => {
                    return Err(Error::Shape(format!("empty dimension name at axis {axis}")));
                }
                Dimension::Data { upper: Some(n) } if *n < 0 => {
                    return Err(Error::Shape(format!(
                        "negative data dimension upper bound {n}"
                    )));
                }
                Dimension::Broadcast(_) => {
                    return Err(Error::Shape(
                        "a broadcast expression cannot bind an input dimension".into(),
                    ));
                }
                _ => (),
            }
        }
        Ok(Self {
            dims,
            element: PhantomData,
        })
    }
    pub fn dimensions(&self) -> &[Dimension] {
        &self.dims
    }
    pub fn shape(&self) -> SymbolicShape {
        SymbolicShape(self.dims.clone())
    }
    pub fn ndim(&self) -> usize {
        self.dims.len()
    }
    pub fn dtype(&self) -> &'static str {
        T::DTYPE
    }

    fn bind<'a>(
        &'a self,
        name: &str,
        actual: &TensorSpec<T>,
        bindings: &mut BTreeMap<&'a str, i64>,
    ) -> Result<(), Error> {
        if self.ndim() != actual.ndim() {
            return Err(Error::Shape(format!(
                "graph input {name} expects rank {}, received rank {} with shape {:?}",
                self.ndim(),
                actual.ndim(),
                actual.shape()
            )));
        }
        for (axis, (dim, &value)) in self.dims.iter().zip(actual.shape()).enumerate() {
            let expected = match dim {
                Dimension::Fixed(n) => *n,
                Dimension::Named(s) => *bindings.entry(s.as_str()).or_insert(value),
                Dimension::Broadcast(_) => {
                    return Err(Error::Shape(
                        "a derived broadcast cannot bind a graph input".into(),
                    ));
                }
                Dimension::Data { upper } => {
                    if let Some(bound) = upper
                        && value > *bound
                    {
                        return Err(Error::Shape(format!(
                            "graph input {name} axis {axis} exceeds upper bound {bound}, received {value}"
                        )));
                    }
                    continue;
                }
            };
            if expected != value {
                let label = match dim {
                    Dimension::Named(s) => format!("{s} = "),
                    _ => String::new(),
                };
                return Err(Error::Shape(format!(
                    "graph input {name} axis {axis} expects {label}{expected}, received {value}"
                )));
            }
        }
        Ok(())
    }
}

impl<T: Element> fmt::Display for SymbolicSpec<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TensorSpec<{}>({})", T::DTYPE, self.shape())
    }
}

impl Operator {
    pub fn infer_symbolic<T: Element>(
        &self,
        args: &[&SymbolicSpec<T>],
    ) -> Result<SymbolicSpec<T>, Error> {
        use Dimension::Fixed;
        if T::STORAGE_ONLY {
            return Err(super::super::precision::explicit_conversion());
        }
        let dims = match (self.shape, args) {
            (ShapeRule::Preserve, [x]) => return Ok((*x).clone()),
            (ShapeRule::Broadcast, [a, b]) => {
                let mut dims = vec![Fixed(1); a.ndim().max(b.ndim())];
                for spec in [a, b] {
                    for (dst, d) in dims.iter_mut().rev().zip(spec.dims.iter().rev()) {
                        *dst = dst.broadcast(d)?;
                    }
                }
                dims
            }
            (ShapeRule::MatrixProduct, [a, b]) => match (a.dimensions(), b.dimensions()) {
                ([m, k], [p, n]) if !matches!((k,p),(Fixed(x),Fixed(y)) if x!=y) => {
                    vec![m.clone(), n.clone()]
                }
                _ => {
                    return Err(Error::Shape(format!(
                        "matmul requires [M, K] and [K, N], received {a} and {b}"
                    )));
                }
            },
            (ShapeRule::Transpose, [a]) if a.ndim() == 2 => {
                vec![a.dims[1].clone(), a.dims[0].clone()]
            }
            _ => {
                return Err(Error::Shape(format!(
                    "invalid symbolic operands for {}",
                    self.name
                )));
            }
        };
        Ok(SymbolicSpec {
            dims,
            element: PhantomData,
        })
    }
}

#[derive(Default)]
struct Signature {
    inputs: Vec<(&'static str, SymbolicSpec<f32>)>,
    nodes: Arc<[Operation]>,
    result: usize,
    output: SymbolicSpec<f32>,
}

#[derive(Clone, Default)]
pub struct SymbolicGraph(Rc<Signature>);

impl SymbolicGraph {
    pub fn new(
        inputs: Vec<(&'static str, SymbolicSpec<f32>)>,
        nodes: &[Node],
        result: usize,
    ) -> Result<Self, Error> {
        for (name, spec) in &inputs {
            if spec
                .dims
                .iter()
                .any(|d| matches!(d, Dimension::Broadcast(_)))
            {
                return Err(Error::Shape(format!(
                    "graph input {name} cannot bind a broadcast expression"
                )));
            }
        }
        let nodes = operations(nodes);
        let mut specs = infer_specs(
            inputs.iter().map(|(_, s)| s.clone()).collect(),
            &nodes,
            result,
            Operator::infer_symbolic,
        )?;
        Ok(Self(Rc::new(Signature {
            inputs,
            nodes,
            result,
            output: specs.swap_remove(result),
        })))
    }

    pub fn output(&self) -> &SymbolicSpec<f32> {
        &self.0.output
    }

    fn validate(&self, inputs: &[&Tensor<f32>]) -> Result<(), Error> {
        if inputs.len() != self.0.inputs.len() || inputs.is_empty() {
            return Err(Error::Shape(format!(
                "graph expects {} arguments",
                self.0.inputs.len()
            )));
        }
        // Each call starts a new substitution. Repeated names are equalities
        // across all axes and operands, even if an operator could broadcast.
        let mut bindings = BTreeMap::new();
        for ((name, spec), x) in self.0.inputs.iter().zip(inputs) {
            spec.bind(name, x.spec(), &mut bindings)?;
        }
        Ok(())
    }

    pub fn jit(&self, backend: SymbolicBackend) -> Result<SymbolicExecutable, Error> {
        #[cfg(feature = "tensor-ir")]
        if matches!(backend, SymbolicBackend::TensorIr(_))
            && let Some(node) = self.0.nodes.iter().find(|n| !super::schedule::supported(n))
        {
            return Err(Error::Backend(format!(
                "{}: no TensorIR implementation for {}",
                node.location, node.op.name
            )));
        }
        Ok(SymbolicExecutable(Rc::new(Plans {
            graph: self.clone(),
            backend,
            ..Plans::default()
        })))
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub enum SymbolicBackend {
    #[default]
    Native,
    #[cfg(feature = "pjrt")]
    Xla,
    #[cfg(feature = "pjrt")]
    XlaCuda(i32),
    #[cfg(feature = "pjrt")]
    XlaTpu(i32),
    #[cfg(feature = "tensor-ir")]
    TensorIr(i32),
    #[cfg(feature = "tensor-ir")]
    CudaWithCpuFallback(i32),
    #[cfg(feature = "tensor-ir")]
    Input,
    #[cfg(feature = "tensor-ir")]
    Latency,
}

#[derive(PartialEq, Eq)]
struct Key {
    shapes: Vec<Vec<i64>>,
    input: Device,
    ordinal: i32,
}

#[derive(Default)]
struct Plans {
    graph: SymbolicGraph,
    backend: SymbolicBackend,
    cache: Cache<Key, Executable>,
    specializations: Cell<usize>,
    calls: Cell<usize>,
    last: std::cell::RefCell<Option<Rc<Executable>>>,
}

#[derive(Clone, Default)]
pub struct SymbolicExecutable(Rc<Plans>);

#[cfg(feature = "cuda-driver")]
type Stream = super::super::CudaStream;
#[cfg(not(feature = "cuda-driver"))]
type Stream = ();

impl SymbolicExecutable {
    pub fn specializations(&self) -> usize {
        self.0.specializations.get()
    }
    pub fn calls(&self) -> usize {
        self.0.calls.get()
    }
    pub fn explain(&self) -> String {
        let g = &self.0.graph.0;
        let inputs = g
            .inputs
            .iter()
            .map(|(name, spec)| format!("{name}={spec}"))
            .collect::<Vec<_>>()
            .join(", ");
        let selected = self.0.last.borrow();
        let plan = selected.as_ref().map_or_else(
            || format!("{:?}, waiting for first inputs", self.0.backend),
            |f| f.explain(),
        );
        format!(
            "symbolic ({inputs}) -> {}\n{plan}\nspecializations={} calls={}",
            g.output,
            self.specializations(),
            self.calls()
        )
    }

    pub fn run(&self, inputs: &[&Tensor<f32>]) -> Result<Tensor<f32>, Error> {
        self.execute(inputs, None)
    }

    #[cfg(feature = "cuda-driver")]
    pub fn run_on(&self, inputs: &[&Tensor<f32>], stream: &Stream) -> Result<Tensor<f32>, Error> {
        self.execute(inputs, Some(stream))
    }

    fn execute(
        &self,
        inputs: &[&Tensor<f32>],
        stream: Option<&Stream>,
    ) -> Result<Tensor<f32>, Error> {
        use SymbolicBackend::*;
        let plans = &self.0;
        plans.graph.validate(inputs)?;
        let input = inputs[0].device();
        let ordinal = match plans.backend {
            #[cfg(feature = "tensor-ir")]
            TensorIr(id) | CudaWithCpuFallback(id) => {
                super::super::cuda::placement(inputs, None, id, stream)?.0
            }
            #[cfg(feature = "tensor-ir")]
            Input | Latency => super::super::cuda::placement(inputs, None, -1, stream)?.0,
            _ => {
                if stream.is_some() || inputs.iter().any(|x| x.device() != Device::Cpu) {
                    return Err(Error::Backend(
                        "CPU and PJRT executables require host inputs and no CUDA stream".into(),
                    ));
                }
                -1
            }
        };
        // One cache per traced program and backend. All inputs are dense f32,
        // so their shapes plus placement determine the specialization. Never
        // capture an allocation address, stream or actual tensor in a plan.
        let key = Key {
            shapes: inputs.iter().map(|x| x.shape().to_vec()).collect(),
            input,
            ordinal,
        };
        let exec = plans.cache.get(key, || {
            let g = &plans.graph.0;
            let specs: Vec<&Spec> = inputs.iter().map(|x| x.spec()).collect();

            // This infers every intermediate and checks all deferred shape
            // relations before invoking a compiler or submitting any work.
            let graph = Graph::specialize(&specs, g.nodes.clone(), g.result)?;
            let built = match plans.backend {
                Native => graph.native(),
                #[cfg(feature = "pjrt")]
                Xla => graph.xla()?,
                #[cfg(feature = "pjrt")]
                XlaCuda(id) => graph.xla_cuda(id)?,
                #[cfg(feature = "pjrt")]
                XlaTpu(id) => graph.xla_tpu(id)?,
                #[cfg(feature = "tensor-ir")]
                TensorIr(id) => graph.tensor_ir(id)?,
                #[cfg(feature = "tensor-ir")]
                CudaWithCpuFallback(id) => graph.cuda_with_cpu_fallback(id)?,
                #[cfg(feature = "tensor-ir")]
                Input => graph.on_input(),
                #[cfg(feature = "tensor-ir")]
                Latency => graph.latency(),
            };
            plans
                .specializations
                .set(plans.specializations.get().saturating_add(1));
            Ok(built)
        })?;
        let result = match stream {
            #[cfg(feature = "cuda-driver")]
            Some(s) => exec.run_on(inputs, s)?,
            _ => exec.run(inputs)?,
        };
        plans.last.replace(Some(exec));
        plans.calls.set(plans.calls.get().saturating_add(1));
        Ok(result)
    }
}
