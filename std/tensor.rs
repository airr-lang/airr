//! Dense tensors. A spec contains no allocation or device handle. The same
//! operator checks specs before CPU evaluation or lowering to a device graph.

/// Resolve tools on the machine running the kernel, including for exported hosts.
#[doc(hidden)]
pub fn llvm_bin() -> &'static str {
    static BIN: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
        let prefix =
            std::env::var("MLIR_SYS_230_PREFIX").unwrap_or_else(|_| "/usr/lib/llvm-23".into());
        format!("{prefix}/bin")
    });
    &BIN
}

#[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
#[path = "tensor_cache.rs"]
mod cache;
#[cfg(feature = "cuda-driver")]
#[path = "tensor_cuda.rs"]
mod cuda;
#[cfg(feature = "simt")]
pub use cuda::CudaGraph;
#[cfg(feature = "simt")]
#[doc(hidden)]
pub use cuda::{GraphNode, GraphOp};
#[path = "tensor_cuda_plan.rs"]
mod cuda_plan;
#[doc(hidden)]
pub use cuda_plan::{GraphLayout, GraphSchedule};
#[cfg(feature = "cuda-driver")]
pub use cuda::{
    CudaFailure, CudaMemoryInfo, CudaSite, CudaStream, cuda_smoke, item_async, to_cpu_async,
    with_cuda_site,
};

#[cfg(not(feature = "cuda-driver"))]
#[doc(hidden)]
pub fn with_cuda_site<T>(_: &'static str, _: usize, run: impl FnOnce() -> T) -> T {
    run()
}
#[cfg(feature = "checkpoint")]
#[path = "tensor_checkpoint.rs"]
pub mod checkpoint;
#[path = "tensor_graph.rs"]
mod graph;
#[path = "tensor_precision.rs"]
mod precision;
#[path = "tensor_tile_expr.rs"]
mod tile_expr;
#[doc(hidden)]
pub use tile_expr::{TileElement, TileMath, TileScope, TileStep, TileType, tile_types};
#[path = "tensor_tile_dense.rs"]
mod tile_dense;
#[path = "tensor_tile_scan.rs"]
mod tile_scan;
#[path = "tensor_tile_vector.rs"]
mod tile_vector;
#[doc(hidden)]
pub use tile_vector::TileVector;
#[doc(hidden)]
pub use tile_scan::{ScanLevel, TileScan};
#[path = "tensor_tile_matrix.rs"]
mod tile_matrix;
#[path = "tensor_tile_reduce.rs"]
mod tile_reduce;
#[path = "tensor_tile_product.rs"]
mod tile_product;
pub use tile_product::TileProduct;
#[doc(hidden)]
pub use tile_product::{TileGroup, TileGrouping};
#[doc(hidden)]
pub use tile_reduce::ReductionStage;
pub use tile_reduce::{FoldStep, TileFold, TileReduction};
pub use tile_matrix::{TileBounds, TileMapping, TileMatrix};
#[doc(hidden)]
pub use tile_matrix::{TileExpr, TileIndex, tile_lookup};
#[path = "tensor_rng.rs"]
pub mod rng;
pub use precision::{Bf16, Float16, Fp16};
#[doc(hidden)]
pub use precision::{Narrowing, SmallFloat};
#[cfg(feature = "cutile")]
#[path = "tensor_tile.rs"]
mod tile;
#[cfg(feature = "cutile")]
pub use tile::{launch_tile, launch_tile_matrix, launch_tile_product, launch_tile_reduction, launch_tile_on};
#[cfg(feature = "cutile")]
#[doc(hidden)]
pub use tile::{
    TileBuffers, TileScalars, launch_tile_dense, launch_tile_vector, launch_tile_pointwise,
    launch_tile_scan, launch_tile_grouped, launch_tile_counted,
};
#[cfg(feature = "simt")]
#[path = "tensor_simt.rs"]
mod simt;
#[cfg(feature = "simt")]
pub use simt::{
    GraphKernel, SimtArg, SimtBinding, SimtDomain, SimtLaunch, SimtOutput, launch_simt,
    launch_cute, launch_simt_mixed,
};
/// Bits shared by NVVM code generation and the SIMT launch status reader.
#[doc(hidden)]
#[repr(i64)]
pub enum SimtOverflow {
    WarpPrefix = 1,
    BlockPrefix = 2,
    WarpSum = 4,
    BlockSum = 8,
}
#[cfg(feature = "tensor-ir")]
#[path = "tensor_ir.rs"]
mod ir;
#[path = "tensor_layout.rs"]
mod layout;
#[path = "tensor_thread_layout.rs"]
mod thread_layout;
pub use thread_layout::ThreadLayout;
#[path = "tensor_lru.rs"]
mod lru;
#[path = "tensor_view.rs"]
mod view;
pub use view::TileView;
#[doc(hidden)]
pub use view::ViewMap;
pub use graph::{Derivative, Executable, Fp16Executable, Fp16Graph, Graph, Node};
pub use graph::symbolic::{
    Dimension, SymbolicBackend, SymbolicExecutable, SymbolicGraph, SymbolicShape, SymbolicSpec,
};
#[cfg(feature = "pjrt")]
#[path = "tensor_pjrt.rs"]
mod pjrt;
pub use layout::{Access, Device, Layout, TensorView};
use std::marker::PhantomData;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Shape(String),
    Overflow(&'static str),
    Allocation,
    Backend(String),
    #[cfg(feature = "cuda-driver")]
    Cuda(Box<CudaFailure>),
}

impl Error {
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Shape(_) => "ShapeError",
            Self::Overflow(_) => "OverflowError",
            Self::Allocation => "AllocationError",
            Self::Backend(_) => "BackendError",
            #[cfg(feature = "cuda-driver")]
            Self::Cuda(_) => "BackendError",
        }
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape(s) => f.write_str(s),
            Self::Overflow(what) => write!(f, "{what} overflow"),
            Self::Allocation => f.write_str("cannot allocate tensor storage"),
            Self::Backend(detail) => f.write_str(detail),
            #[cfg(feature = "cuda-driver")]
            Self::Cuda(detail) => detail.fmt(f),
        }
    }
}

impl std::error::Error for Error {}

#[cfg(any(
    feature = "pjrt",
    feature = "tensor-ir",
    feature = "cutile",
    feature = "simt"
))]
fn tool(
    path: impl AsRef<std::path::Path>,
    flags: &[&str],
    input: &[u8],
) -> Result<std::process::Output, Error> {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let name = path.as_ref().display();
    let mut child = Command::new(path.as_ref())
        .args(flags)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| Error::Backend(format!("{name}: {e}. Check PATH")))?;
    let mut stdin = child.stdin.take().unwrap();
    // Read output while writing, including when a diagnostic fills stderr.
    std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(input));
        let result = child
            .wait_with_output()
            .map_err(|e| Error::Backend(format!("{name}: {e}")))?;
        let written = writer
            .join()
            .map_err(|_| Error::Backend(format!("{name}: writing input")))?;
        if !result.status.success() {
            return Err(Error::Backend(format!(
                "{name} {}: {}",
                result.status,
                String::from_utf8_lossy(&result.stderr)
            )));
        }
        written.map_err(|e| Error::Backend(format!("{name}: {e}")))?;
        Ok(result)
    })
}

mod sealed {
    pub trait Scalar {}
}

pub trait Element: sealed::Scalar + Copy + Default + PartialOrd {
    const DTYPE: &'static str;
    const DIFFERENTIABLE: bool;
    const STORAGE_ONLY: bool = false;
    fn add(self, rhs: Self) -> Result<Self, Error>;
    fn subtract_scalar(self, rhs: i64) -> Result<Self, Error>;
    fn product(self, rhs: Self) -> Result<Self, Error>;
}

macro_rules! integers {
    ($($t:ty),*) => {$(
        impl sealed::Scalar for $t {}
        impl Element for $t {
            const DTYPE: &'static str = stringify!($t);
            const DIFFERENTIABLE: bool = false;
            fn add(self, rhs: Self) -> Result<Self, Error> {
                self.checked_add(rhs).ok_or(Error::Overflow("tensor addition"))
            }
            fn subtract_scalar(self, rhs: i64) -> Result<Self, Error> {
                Self::try_from(self as i128 - rhs as i128).map_err(|_| Error::Overflow("tensor subtraction"))
            }
            fn product(self, rhs: Self) -> Result<Self, Error> {
                self.checked_mul(rhs).ok_or(Error::Overflow("tensor multiplication"))
            }
        }
    )*};
}
integers!(i64, i32, usize, u8);

macro_rules! floats {
    ($($t:ty),*) => {$(
        impl sealed::Scalar for $t {}
        impl Element for $t {
            const DTYPE: &'static str = stringify!($t);
            const DIFFERENTIABLE: bool = true;
            fn add(self, rhs: Self) -> Result<Self, Error> { Ok(self + rhs) }
            fn subtract_scalar(self, rhs: i64) -> Result<Self, Error> {
                if rhs as Self as i128 != rhs as i128 {
                    return Err(Error::Overflow("inexact tensor scalar conversion"));
                }
                Ok(self - rhs as Self)
            }
            fn product(self, rhs: Self) -> Result<Self, Error> { Ok(self * rhs) }
        }
    )*};
}
floats!(f32, f64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorSpec<T> {
    layout: Layout,
    element: PhantomData<T>,
}

impl<T: Element> TensorSpec<T> {
    pub fn new(shape: &[i64]) -> Result<Self, Error> {
        Ok(Self {
            layout: Layout::dense::<T>(shape)?,
            element: PhantomData,
        })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }
    pub fn shape(&self) -> &[i64] {
        self.layout.shape()
    }
    pub fn strides(&self) -> &[i64] {
        self.layout.strides()
    }
    pub fn dtype(&self) -> &'static str {
        T::DTYPE
    }
    pub fn ndim(&self) -> usize {
        self.shape().len()
    }
    pub fn numel(&self) -> usize {
        self.layout.numel()
    }

    /// Map each output axis to an input axis. A missing axis is replicated
    /// for sharding and reduced in reverse mode. Infer this without storage,
    /// since even an unexpanded dense axis can have zero stride on empty data.
    pub fn broadcast_axes(&self, output: &[i64]) -> Result<Vec<Option<usize>>, Error> {
        let invalid = || Error::Shape(format!("cannot broadcast {:?} to {output:?}", self.shape()));
        let pad = output.len().checked_sub(self.ndim()).ok_or_else(invalid)?;
        let mut axes = vec![None; output.len()];
        if output.iter().any(|&n| n < 0) {
            return Err(invalid());
        }
        for (i, &n) in self.shape().iter().enumerate() {
            if n == output[i + pad] {
                axes[i + pad] = Some(i);
            } else if n != 1 {
                return Err(invalid());
            }
        }
        Ok(axes)
    }

    fn buffer(&self) -> Result<Vec<T>, Error> {
        let mut data = Vec::new();
        data.try_reserve_exact(self.numel())
            .map_err(|_| Error::Allocation)?;
        Ok(data)
    }

    pub fn filled(self, value: T) -> Result<Tensor<T>, Error> {
        let mut data = self.buffer()?;
        data.resize(self.numel(), value);
        self.bind(data)
    }

    fn check_length(&self, len: usize) -> Result<(), Error> {
        if len != self.numel() {
            return Err(Error::Shape(format!(
                "shape {:?} expects {} elements, received {}",
                self.shape(),
                self.numel(),
                len
            )));
        }
        Ok(())
    }

    pub fn bind(self, data: Vec<T>) -> Result<Tensor<T>, Error> {
        self.check_length(data.len())?;
        Ok(Tensor {
            spec: self,
            data: Storage::Host(data.into()),
        })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Tensor<T> {
    spec: TensorSpec<T>,
    data: Storage<T>,
}

#[derive(Clone, Debug, PartialEq)]
enum Storage<T> {
    Host(std::sync::Arc<Vec<T>>),
    #[cfg(feature = "cuda-driver")]
    Cuda(cuda::Buffer),
}

/// CPU execution uses the same prefix as the guarded device stores.
/// Check every input before starting workers or copying the destination.
#[cfg(feature = "parallel")]
#[doc(hidden)]
pub fn parallel_f32(
    inputs: &[&Tensor<f32>],
    original: &Tensor<f32>,
    dim: i64,
    task: impl Fn(&[&[f32]], usize) -> f32 + Sync,
) -> Result<Tensor<f32>, Error> {
    use rayon::prelude::*;
    let n = usize::try_from(dim)
        .map_err(|_| Error::Shape("parallel dimension must be nonnegative".into()))?;
    for t in inputs.iter().copied().chain([original]) {
        if t.numel() < n || !(t.ndim() == 1 || t.ndim() == 2 && t.numel() == n) {
            return Err(Error::Shape(format!(
                "parallel.launch requires a flat buffer with at least {n} elements or a full matrix, got {:?}", t.shape()
            )));
        }
    }
    let data = inputs.iter().map(|t| t.host_slice()).collect::<Result<Vec<_>, _>>()?;
    original.host_slice()?;
    let mut output = original.clone();
    if n > 0 {
        let prefix = &mut output.host_mut()?[..n];
        crate::parallel::pool().map_err(Error::Backend)?.install(|| {
            prefix.par_iter_mut().enumerate().for_each(|(i, x)| *x = task(&data, i));
        });
    }
    Ok(output)
}

impl<T: Element> Tensor<T> {
    pub fn from_vec(data: Vec<T>, shape: &[i64]) -> Result<Self, Error> {
        TensorSpec::new(shape)?.bind(data)
    }

    /// Input length is checked before reserving or converting the output.
    pub fn from_slice<U: Copy>(
        data: &[U],
        shape: &[i64],
        convert: impl Fn(U) -> Result<T, Error>,
    ) -> Result<Self, Error> {
        let spec = TensorSpec::new(shape)?;
        spec.check_length(data.len())?;
        let mut values = spec.buffer()?;
        for &value in data {
            values.push(convert(value)?);
        }
        spec.bind(values)
    }

    pub fn spec(&self) -> &TensorSpec<T> {
        &self.spec
    }
    pub fn shape(&self) -> &[i64] {
        self.spec.shape()
    }
    pub fn strides(&self) -> &[i64] {
        self.spec.strides()
    }
    pub fn numel(&self) -> usize {
        self.spec.numel()
    }
    pub fn ndim(&self) -> usize {
        self.spec.ndim()
    }
    pub fn dtype(&self) -> &'static str {
        self.spec.dtype()
    }
    pub fn device(&self) -> Device {
        match &self.data {
            Storage::Host(_) => Device::Cpu,
            #[cfg(feature = "cuda-driver")]
            Storage::Cuda(buffer) => Device::Cuda(buffer.ordinal() as u32),
        }
    }
    /// Borrow CPU storage. Device transfers are always explicit.
    pub fn host_slice(&self) -> Result<&[T], Error> {
        match &self.data {
            Storage::Host(data) => Ok(data),
            #[cfg(feature = "cuda-driver")]
            Storage::Cuda(_) => Err(Error::Backend(format!(
                "{} tensor requires to_cpu before host access",
                self.device()
            ))),
        }
    }

    fn host_mut(&mut self) -> Result<&mut [T], Error> {
        match &mut self.data {
            Storage::Host(data) => Ok(std::sync::Arc::make_mut(data).as_mut_slice()),
            #[cfg(feature = "cuda-driver")]
            Storage::Cuda(_) => Err(Error::Backend(
                "device tensor requires to_cpu before host access".into(),
            )),
        }
    }

    /// CPU-only convenience for existing native callers. Use host_slice()
    /// for a checked borrow when placement is unknown.
    pub fn as_slice(&self) -> &[T] {
        self.host_slice().expect("as_slice requires CPU storage")
    }
    pub fn to_cpu(&self) -> Result<Self, Error> {
        match &self.data {
            Storage::Host(_) => Ok(self.clone()),
            #[cfg(feature = "cuda-driver")]
            Storage::Cuda(buffer) => buffer.read(&self.spec),
        }
    }
    pub fn view(&self) -> Result<TensorView<'_, T>, Error> {
        TensorView::read(self.host_slice()?, self.spec.layout.clone())
    }
    pub fn view_mut(&mut self) -> Result<TensorView<'_, T>, Error> {
        let layout = self.spec.layout.clone();
        TensorView::write(self.host_mut()?, layout)
    }

    pub fn broadcast_to(&self, shape: &[i64]) -> Result<TensorView<'_, T>, Error> {
        self.broadcast_view(self.host_slice()?, shape)
    }

    fn broadcast_view<'a>(&self, data: &'a [T], shape: &[i64]) -> Result<TensorView<'a, T>, Error> {
        let strides: Vec<_> = self
            .spec
            .broadcast_axes(shape)?
            .into_iter()
            .map(|axis| axis.map_or(0, |i| self.strides()[i]))
            .collect();
        TensorView::read(data, Layout::strided::<T>(shape, &strides, 0)?)
    }
}

// The control-flow emitter needs a valid initial value for forwarded locals.
impl<T: Element> Default for TensorSpec<T> {
    fn default() -> Self {
        Self::new(&[0]).expect("empty layout")
    }
}
impl<T: Element> Default for Tensor<T> {
    fn default() -> Self {
        Self {
            spec: TensorSpec::default(),
            data: Storage::Host(Default::default()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeRule {
    Preserve,
    Broadcast,
    MatrixProduct,
    Transpose,
    Same,
    ReduceTo,
    ExpandTo,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumericRule {
    /// Checked integer addition or one floating-point addition in T.
    Add,
    Multiply,
    SubtractScalar(i64),
    /// Propagate NaN, map both signed zeros to positive zero.
    Relu,
    /// Contract dimension 1 of the left matrix with dimension 0 of the right.
    Matmul,
    Transpose,
    ReluGrad,
    ReduceTo,
    ExpandTo,
}

/// Reads cover the input domains, with broadcast axes mapped to zero.
/// Each operation fully writes a fresh dense output of the same element type.
/// Differentiation and sharding rules can be keyed by (name, version).
#[non_exhaustive]
#[derive(Clone, Copy)]
pub struct Operator {
    pub name: &'static str,
    pub version: u32,
    pub inputs: &'static [Access],
    pub output: Access,
    pub shape: ShapeRule,
    pub numeric: NumericRule,
    pub save_for_backward: &'static [usize],
}

pub const ADD: Operator = Operator {
    name: "airr.tensor.add",
    version: 1,
    inputs: &[Access::Read, Access::Read],
    output: Access::Write,
    shape: ShapeRule::Broadcast,
    numeric: NumericRule::Add,
    save_for_backward: &[],
};
pub const MULTIPLY: Operator = Operator {
    name: "airr.tensor.multiply",
    numeric: NumericRule::Multiply,
    save_for_backward: &[0, 1],
    ..ADD
};
pub const fn subtract_scalar(rhs: i64) -> Operator {
    Operator {
        name: "airr.tensor.subtract_scalar",
        numeric: NumericRule::SubtractScalar(rhs),
        save_for_backward: &[],
        ..RELU
    }
}
pub const RELU: Operator = Operator {
    name: "airr.tensor.relu",
    version: 1,
    inputs: &[Access::Read],
    output: Access::Write,
    shape: ShapeRule::Preserve,
    numeric: NumericRule::Relu,
    save_for_backward: &[0],
};
pub const MATMUL: Operator = Operator {
    name: "airr.linalg.matmul",
    version: 1,
    inputs: &[Access::Read, Access::Read],
    output: Access::Write,
    shape: ShapeRule::MatrixProduct,
    numeric: NumericRule::Matmul,
    save_for_backward: &[0, 1],
};

const TRANSPOSE: Operator = Operator {
    name: "airr.linalg.transpose",
    shape: ShapeRule::Transpose,
    numeric: NumericRule::Transpose,
    save_for_backward: &[],
    ..RELU
};
const RELU_GRAD: Operator = Operator {
    name: "airr.tensor.relu_grad",
    shape: ShapeRule::Same,
    numeric: NumericRule::ReluGrad,
    ..ADD
};
const REDUCE_TO: Operator = Operator {
    name: "airr.tensor.reduce_to",
    shape: ShapeRule::ReduceTo,
    numeric: NumericRule::ReduceTo,
    ..ADD
};
const EXPAND_TO: Operator = Operator {
    name: "airr.tensor.expand_to",
    shape: ShapeRule::ExpandTo,
    numeric: NumericRule::ExpandTo,
    ..ADD
};

/// Execution placement is separate from the logical tensor and storage.
/// A stream token is scoped to the target device, never a raw CUDA handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Execution {
    pub device: Device,
    pub backend: &'static str,
    pub stream: Option<u64>,
}

/// A checked invocation borrows every read until execution finishes. A
/// backend can inspect the same access maps without inspecting the values.
pub struct Plan<'a, T> {
    operator: &'a Operator,
    specs: Vec<&'a TensorSpec<T>>,
    inputs: Vec<TensorView<'a, T>>,
    output: TensorSpec<T>,
    execution: Execution,
}

impl Operator {
    /// These operations preserve the common input type. This rule
    /// also applies to the compiler's nominal Tensor and TensorSpec types.
    pub fn result_type<'a, T: PartialEq>(&self, types: &'a [T]) -> Option<&'a T> {
        let first = types.first()?;
        (types.len() == self.inputs.len() && types.iter().all(|t| t == first)).then_some(first)
    }

    pub fn infer<T: Element>(&self, inputs: &[&TensorSpec<T>]) -> Result<TensorSpec<T>, Error> {
        if T::STORAGE_ONLY
            && !matches!(self.numeric, NumericRule::Transpose | NumericRule::ExpandTo)
        {
            return Err(precision::explicit_conversion());
        }
        match (self.shape, inputs) {
            (ShapeRule::Preserve, [x]) => Ok((*x).clone()),
            (ShapeRule::Transpose, [x]) => match x.shape() {
                [m, n] => TensorSpec::new(&[*n, *m]),
                _ => Err(Error::Shape("transpose requires a matrix".into())),
            },
            (ShapeRule::Same, [x, y]) if x == y => Ok((*x).clone()),
            (ShapeRule::ReduceTo, [x, target]) => {
                target.broadcast_axes(x.shape())?;
                Ok((*target).clone())
            }
            (ShapeRule::ExpandTo, [x, target]) => {
                x.broadcast_axes(target.shape())?;
                Ok((*target).clone())
            }
            (ShapeRule::MatrixProduct, [a, b]) => match (a.shape(), b.shape()) {
                ([m, k], [other, n]) if k == other => TensorSpec::new(&[*m, *n]),
                _ => Err(Error::Shape(format!(
                    "matmul requires [M, K] and [K, N] with matching contraction axes, received {:?} and {:?}",
                    a.shape(),
                    b.shape()
                ))),
            },
            (ShapeRule::Broadcast, [a, b]) => {
                let mut shape = vec![1; a.ndim().max(b.ndim())];
                for spec in [a, b] {
                    for (dst, &n) in shape.iter_mut().rev().zip(spec.shape().iter().rev()) {
                        if *dst == 1 {
                            *dst = n;
                        } else if n != 1 && n != *dst {
                            return Err(Error::Shape(format!(
                                "cannot broadcast {:?} and {:?}",
                                a.shape(),
                                b.shape()
                            )));
                        }
                    }
                }
                TensorSpec::new(&shape)
            }
            _ => Err(Error::Shape(format!(
                "{} expects {} inputs",
                self.name,
                self.inputs.len()
            ))),
        }
    }

    pub fn plan<'a, T: Element>(&'a self, inputs: &[&'a Tensor<T>]) -> Result<Plan<'a, T>, Error> {
        self.plan_from(inputs, Tensor::host_slice)
    }

    fn plan_from<'a, T: Element>(
        &'a self,
        inputs: &[&'a Tensor<T>],
        read: impl Fn(&'a Tensor<T>) -> Result<&'a [T], Error>,
    ) -> Result<Plan<'a, T>, Error> {
        let specs: Vec<_> = inputs.iter().map(|x| x.spec()).collect();
        let output = self.infer(&specs)?;
        let execution = Execution {
            device: Device::Cpu,
            backend: "native",
            stream: None,
        };
        let inputs = inputs
            .iter()
            .map(|x| {
                if !matches!(self.shape, ShapeRule::Broadcast | ShapeRule::ExpandTo)
                    || x.shape() == output.shape()
                {
                    TensorView::read(read(x)?, x.spec.layout.clone())
                } else {
                    x.broadcast_view(read(x)?, output.shape())
                }
            })
            .collect::<Result<_, _>>()?;
        Ok(Plan {
            operator: self,
            specs,
            inputs,
            output,
            execution,
        })
    }

    pub fn execute<T: Element>(&self, inputs: &[&Tensor<T>]) -> Result<Tensor<T>, Error> {
        self.plan(inputs)?.execute()
    }
}

impl<T: Element> Plan<'_, T> {
    pub fn execution(&self) -> Execution {
        self.execution
    }
    pub fn operator(&self) -> &Operator {
        self.operator
    }
    pub fn output(&self) -> &TensorSpec<T> {
        &self.output
    }
    /// Logical inputs before broadcasting. Matmul retains both input domains.
    pub fn input_specs(&self) -> &[&TensorSpec<T>] {
        &self.specs
    }
    pub fn inputs(&self) -> &[TensorView<'_, T>] {
        &self.inputs
    }

    pub fn execute(self) -> Result<Tensor<T>, Error> {
        let mut data = self.output.buffer()?;
        self.evaluate(|value| data.push(value))?;
        self.output.bind(data)
    }

    // Both ordinary vectors and CUDA-mapped outputs use the same arithmetic.
    fn evaluate(&self, mut write: impl FnMut(T)) -> Result<(), Error> {
        let spec = &self.output;
        match (self.operator.numeric, &self.inputs[..]) {
            (NumericRule::Transpose, [x]) => {
                let rows = spec.shape()[0] as usize;
                let cols = spec.shape()[1] as usize;
                for i in 0..spec.numel() {
                    write(x.data()[i % cols * rows + i / cols]);
                }
            }
            (NumericRule::ReluGrad, [x, seed]) => {
                for (&v, &g) in x.data().iter().zip(seed.data()) {
                    write(if v > T::default() { g } else { T::default() });
                }
            }
            (NumericRule::ExpandTo, [x, _]) => {
                for i in 0..spec.numel() {
                    write(x.get(i).ok_or(Error::Overflow("tangent index"))?);
                }
            }
            (NumericRule::ReduceTo, [x, _]) => {
                let shape = x.layout().shape();
                let axes = spec.broadcast_axes(shape)?;
                let mut sums = spec.buffer()?;
                sums.resize(spec.numel(), T::default());
                for (mut i, &value) in x.data().iter().enumerate() {
                    let mut out = 0;
                    for (&n, axis) in shape.iter().zip(&axes).rev() {
                        if let Some(axis) = axis {
                            out += (i % n as usize) * spec.strides()[*axis] as usize;
                        }
                        i /= n as usize;
                    }
                    sums[out] = sums[out].add(value)?;
                }
                sums.into_iter().for_each(write);
            }
            (NumericRule::Matmul, [a, b]) => {
                let k = a.layout().shape()[1] as usize;
                let n = spec.shape()[1] as usize;
                // A flat output loop also skips empty outputs with huge M.
                for i in 0..spec.numel() {
                    let mut sum = T::default();
                    for j in 0..k {
                        let x = a.data()[i / n * k + j];
                        let y = b.data()[j * n + i % n];
                        sum = sum.add(x.product(y)?)?;
                    }
                    write(sum);
                }
            }
            (NumericRule::Add | NumericRule::Multiply, [a, b]) => {
                let apply = if self.operator.numeric == NumericRule::Add {
                    T::add
                } else {
                    T::product
                };
                if a.layout() == spec.layout() && b.layout() == spec.layout() {
                    for (&x, &y) in a.data().iter().zip(b.data()) {
                        write(apply(x, y)?);
                    }
                } else {
                    for i in 0..spec.numel() {
                        let x = a.get(i).ok_or(Error::Overflow("left index"))?;
                        let y = b.get(i).ok_or(Error::Overflow("right index"))?;
                        write(apply(x, y)?);
                    }
                }
            }
            (NumericRule::SubtractScalar(rhs), [x]) => {
                for &value in x.data() {
                    write(value.subtract_scalar(rhs)?);
                }
            }
            (NumericRule::Relu, [x]) => {
                let zero = T::default();
                for &v in x.data() {
                    write(if v <= zero { zero } else { v });
                }
            }
            _ => {
                return Err(Error::Shape(format!(
                    "invalid operands for {}",
                    self.operator.name
                )));
            }
        }
        Ok(())
    }
}

pub fn dimensions(shape: &[usize]) -> Result<Vec<i64>, Error> {
    shape
        .iter()
        .map(|&n| i64::try_from(n).map_err(|_| Error::Overflow("axis length")))
        .collect()
}

impl std::fmt::Display for Device {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Cpu => f.write_str("cpu"),
            Self::Cuda(i) => write!(f, "cuda:{i}"),
        }
    }
}

impl<T: Element> std::fmt::Display for TensorSpec<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "TensorSpec<{}>({:?})", self.dtype(), self.shape())
    }
}

impl<T: Element + std::fmt::Debug> std::fmt::Display for Tensor<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.device() != Device::Cpu {
            return write!(
                f,
                "Tensor<{}>({:?}, device={})",
                self.dtype(),
                self.shape(),
                self.device()
            );
        }
        let data = self.as_slice();
        if data.is_empty() {
            return f.write_str("[]");
        }
        let shape = self.spec.shape();
        for (i, value) in data.iter().enumerate() {
            if i != 0 {
                f.write_str(", ")?;
            }
            for (&n, &step) in shape.iter().zip(self.spec.strides()) {
                if (i as i64) % (step * n) == 0 {
                    f.write_str("[")?;
                }
            }
            write!(f, "{value:?}")?;
            for (&n, &step) in shape.iter().zip(self.spec.strides()) {
                if (i as i64 + 1) % (step * n) == 0 {
                    f.write_str("]")?;
                }
            }
        }
        Ok(())
    }
}
