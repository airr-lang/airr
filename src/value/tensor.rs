use super::{Element, Layout, RecordType, RustNumber, Ty};
#[cfg(feature = "compiler")]
use pliron::derive::format;
use std::sync::Arc;

fn storage_type(name: &str) -> Ty {
    Ty::Struct(RecordType(Arc::new(Layout {
        module: "<builtin>".into(),
        name: name.into(),
        arguments: vec![],
        fields: vec![],
    })))
}

pub(super) static BF16: std::sync::LazyLock<Ty> = std::sync::LazyLock::new(|| storage_type("BF16"));
pub(super) static FP16: std::sync::LazyLock<Ty> = std::sync::LazyLock::new(|| storage_type("FP16"));

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TensorKind {
    Symbolic,
    View,
    Value,
    Spec,
}

impl TensorKind {
    pub fn name(self) -> &'static str {
        match self {
            Self::View => "TileView",
            Self::Value => "Tensor",
            Self::Spec => "TensorSpec",
            Self::Symbolic => "SymbolicSpec",
        }
    }

    pub fn ty(self, element: Ty) -> Result<Ty, String> {
        if !element.tensor_element()
            && !element.has_inference()
            && element.parameter_name().is_none()
        {
            return Err(format!(
                "unsupported {} element type {element:?}",
                self.name()
            ));
        }
        Ok(Ty::Struct(RecordType(Arc::new(Layout {
            module: "<builtin>".into(),
            name: self.name().into(),
            arguments: vec![element],
            fields: vec![],
        }))))
    }
}

static MBARRIER: std::sync::LazyLock<Ty> = std::sync::LazyLock::new(|| storage_type("MBarrier"));
static MBARRIER_TOKEN: std::sync::LazyLock<Ty> =
    std::sync::LazyLock::new(|| storage_type("MBarrierToken"));

impl Ty {
    pub fn is_mbarrier(&self) -> bool {
        self == &*MBARRIER
    }
    pub fn is_mbarrier_token(&self) -> bool {
        self == &*MBARRIER_TOKEN
    }
    pub fn float16(&self) -> Option<&'static str> {
        let Self::Struct(s) = self else { return None };
        if s.0.module != "<builtin>" {
            return None;
        }
        match s.0.name.as_str() {
            "BF16" => Some("bf16"),
            "FP16" => Some("f16"),
            _ => None,
        }
    }

    pub fn is_cuda_graph(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>" && s.0.name == "CudaGraph")
    }

    pub fn is_tensor_layout(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>" && s.0.name == "TensorLayout")
    }

    pub fn is_thread_layout(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>" && s.0.name == "ThreadLayout")
    }

    pub fn cute_kind(&self) -> Option<&str> {
        let Self::Struct(s) = self else { return None };
        (s.0.module == "<builtin>" && matches!(s.0.name.as_str(),
            "TiledCopy" | "CopyLane" | "CopySource" | "CopyDestination"
            | "MmaAtom" | "TiledMma" | "MmaLane" | "MmaA" | "MmaB" | "MmaC"))
            .then_some(s.0.name.as_str())
    }

    pub fn is_cuda_stream(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>" && s.0.name == "CudaStream")
    }

    /// Graphs and their compiled handles retain the input signature in IR.
    pub fn graph_inputs(&self, compiled: bool) -> Option<&[Ty]> {
        let Self::Struct(s) = self else { return None };
        let matches_kind = match s.0.name.as_str() {
            "TensorGraph" | "SymbolicGraph" | "Fp16Graph" => !compiled,
            "TensorExecutable" | "SymbolicExecutable" | "Fp16Executable" => compiled,
            _ => false,
        };
        (s.0.module == "<builtin>" && matches_kind).then_some(&s.0.arguments)
    }

    pub fn is_symbolic_graph(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>"
            && matches!(s.0.name.as_str(), "SymbolicGraph" | "SymbolicExecutable"))
    }

    pub fn is_fp16_graph(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>"
            && matches!(s.0.name.as_str(), "Fp16Graph" | "Fp16Executable"))
    }

    pub fn is_symbolic_shape(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>" && s.0.name == "SymbolicShape")
    }
    pub fn is_dimension(&self) -> bool {
        matches!(self, Self::Struct(s) if s.0.module == "<builtin>" && s.0.name == "TensorDimension")
    }
    pub fn spec_element(&self) -> Option<&Ty> {
        match self.tensor_parts() {
            Some((TensorKind::Spec | TensorKind::Symbolic, item)) => Some(item),
            _ => None,
        }
    }

    pub fn is_symbolic_spec(&self) -> bool {
        matches!(self.tensor_parts(), Some((TensorKind::Symbolic, _)))
    }

    pub fn tensor_parts(&self) -> Option<(TensorKind, &Ty)> {
        let Self::Struct(s) = self else { return None };
        let [item] = &s.0.arguments[..] else {
            return None;
        };
        if s.0.module != "<builtin>" {
            return None;
        }
        Some((
            match s.0.name.as_str() {
                "Tensor" => TensorKind::Value,
                "TensorSpec" => TensorKind::Spec,
                "SymbolicSpec" => TensorKind::Symbolic,
                "TileView" => TensorKind::View,
                _ => return None,
            },
            item,
        ))
    }

    pub fn tensor_element(&self) -> bool {
        self.float16().is_some()
            || matches!(
                self,
                Self::F64
                    | Self::I64
                    | Self::Usize
                    | Self::U8
                    | Self::RustNumber(RustNumber::F32 | RustNumber::I32)
            )
    }

    pub fn tensor_input(&self) -> (Ty, Vec<usize>) {
        if let Some(item) = self.vector_element() {
            return (item, Vec::new());
        }
        let mut item = self;
        let mut shape = vec![];
        while let Some((inner, n)) = item.array_parts() {
            shape.push(n);
            item = inner;
        }
        (item.clone(), shape)
    }
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $op `,` `[` vec($inputs, CharSpace(`,`)) `]` `,` $location `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TensorNode {
    pub op: TensorOp,
    pub inputs: Vec<usize>,
    pub location: String,
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` `[` vec($nodes, CharSpace(`,`)) `]` `,` $output `,` `[` vec($input_names, CharSpace(`,`)) `]` `)`"
    )
)]
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TensorProgram {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub input_names: Vec<String>,
    pub nodes: Vec<TensorNode>,
    pub output: usize,
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $ordinal `,` `[` vec($gpu, CharSpace(`,`)) `]` `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TensorPartition {
    pub ordinal: i32,
    pub gpu: Vec<usize>,
}

/// Host arguments and device value versions have separate namespaces.
/// Node i reads prior versions and writes version i + 1.
#[cfg_attr(
    feature = "compiler",
    format(
        "`(` $op `,` `[` vec($args, CharSpace(`,`)) `]` `,` `[` vec($reads, CharSpace(`,`)) `]` `,` $stream `,` $location `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct CaptureNode {
    pub op: TensorOp,
    pub args: Vec<usize>,
    pub reads: Vec<usize>,
    pub stream: usize,
    pub location: String,
}

impl CaptureNode {
    pub fn backend(&self) -> &'static str {
        match self.op {
            TensorOp::Simt(..) => "simt",
            TensorOp::LaunchMatrix(..) => "tile",
            TensorOp::Execute => "tensor_ir",
            _ => unreachable!("checked CUDA Graph operation"),
        }
    }
}

#[cfg_attr(feature = "compiler", format("`[` vec($nodes, CharSpace(`,`)) `]`"))]
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct CapturePlan {
    pub nodes: Vec<CaptureNode>,
}

impl CapturePlan {
    pub fn schedule(&self) -> Result<airr_host_std::tensor::GraphSchedule, &'static str> {
        use airr_host_std::tensor::{GraphLayout, GraphSchedule};
        GraphSchedule::build(self.nodes.iter().map(|n| {
            let layout = match n.op {
                TensorOp::LaunchMatrix(sig, _) => GraphLayout::Tile(sig.plan()),
                TensorOp::Execute => GraphLayout::Preserve,
                _ => GraphLayout::Binding,
            };
            (n.reads.as_slice(), n.stream, layout)
        }))
    }

    fn accepts(&self, args: &[Ty]) -> bool {
        let Ok(schedule) = self.schedule() else {
            return false;
        };
        let mut next = 1;
        for node in &self.nodes {
            let arity = node.reads.len();
            let end = next + node.args.len();
            let Some(parameters) = args.get(next..end) else {
                return false;
            };
            if !node.args.iter().copied().eq(next..end) {
                return false;
            }
            next = end;
            match (&node.op, parameters) {
                (TensorOp::Simt(_, _, sig), [Ty::I64, Ty::I64, Ty::I64])
                    if sig.graph_abi(arity) => {}
                (TensorOp::LaunchMatrix(..), []) if arity == 1 => {}
                (TensorOp::Execute, [f])
                    if arity == 1
                        && !f.is_symbolic_graph()
                        && f.graph_inputs(true).is_some_and(|args| args.len() == 1) => {}
                _ => return false,
            }
        }
        args.len() - next == schedule.streams - 1 && args[next..].iter().all(Ty::is_cuda_stream)
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum TensorBackend {
    Native,
    Xla,
    TensorIr(i32),
    CudaWithCpuFallback(i32),
    Input,
    Latency,
    XlaCuda(i32),
    XlaTpu(i32),
}

/// One writer per logical element, physical warp or block. A local
/// subscript permits masked writes within a single physical block.
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum SimtDomain {
    Element,
    Warp,
    Block,
    Local,
}

/// The entry ABI contains one device pointer per span, output last.
#[cfg_attr(feature = "compiler", format(
    "`(` $grid_x `,` $grid_y `,` $width `,` `[` vec($spans, CharSpace(`,`)) `]` `,` $cubin `)`"
))]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct CuteSignature {
    pub grid_x: usize,
    pub grid_y: usize,
    pub width: usize,
    pub spans: Vec<usize>,
    pub cubin: String,
}

/// One straight-line scalar calculation per logical index. Input slots
/// follow the AirR function parameters, arithmetic refers to prior nodes.
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum ParallelStep {
    Input(usize),
    Bits(u32),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
}

#[cfg_attr(feature = "compiler", format(
    "`(` `[` vec($steps, CharSpace(`,`)) `]` `,` $result `,` $output `)`"
))]
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct ParallelPlan {
    pub steps: Vec<ParallelStep>,
    pub result: usize,
    pub output: usize,
}

impl ParallelPlan {
    pub fn check_types(params: &[Ty], output: usize) -> Result<Ty, String> {
        let float = Ty::RustNumber(RustNumber::F32);
        let tensor = TensorKind::Value.ty(float.clone())?;
        if params.get(output) != Some(&tensor)
            || params.iter().any(|ty| ty != &tensor && ty != &float)
        {
            return Err("parallel.launch requires dense f32 tensors and f32 scalars".into());
        }
        Ok(tensor)
    }

    pub fn check(&self, params: &[Ty]) -> Result<Ty, String> {
        use ParallelStep::*;
        if self.result >= self.steps.len()
            || self.steps.iter().enumerate().any(|(i, s)| match s {
                Input(p) => *p == self.output || *p >= params.len(),
                Bits(_) => false,
                Add(x, y) | Sub(x, y) | Mul(x, y) => *x >= i || *y >= i,
            })
        {
            return Err("invalid parallel data flow".into());
        }
        Self::check_types(params, self.output)
    }
}

/// Indexes in the original function ABI, before the launch options.
#[cfg_attr(
    feature = "compiler",
    format(
        "`(` `[` vec($outputs, CharSpace(`,`)) `]` `,` `[` vec($views, CharSpace(`,`)) `]` `,` `[` vec($extents, CharSpace(`,`)) `]` `,` $block_width `,` `[` vec($domains, CharSpace(`,`)) `]` `,` $check_overflow `,` $shared_min `,` $shared_max `,` $definition `)`"
    )
)]
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct SimtSignature {
    /// Host attribution for the shared airr_simt entry symbol.
    #[serde(default)]
    pub definition: String,
    pub outputs: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub views: Vec<usize>,
    pub extents: Vec<usize>,
    pub block_width: usize,
    pub domains: Vec<SimtDomain>,
    pub check_overflow: bool,
    /// Bounds for the optional trailing shared_bytes argument. Both are zero
    /// when all allocations are static.
    pub shared_min: usize,
    pub shared_max: usize,
}

impl SimtSignature {
    /// Dense f32 inputs, one output, and a single prefix length. The
    /// compiler and the IR type checker must agree on the pointer count.
    pub fn graph_abi(&self, reads: usize) -> bool {
        (1..=2).contains(&reads)
            && self.outputs == [reads]
            && self.extents == [reads + 1]
            && self.domains == [SimtDomain::Element]
            && self.views.is_empty()
            && !self.check_overflow
            && self.shared_max == 0
            && self.block_width != 0
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum TileInput {
    Matrix,
    Scale(usize),
    Gather(usize, usize),
    Take(usize, usize, usize),
    ScatterSum(usize, usize, usize),
    Segment(usize, usize, usize),
    Transposed,
    Vector(usize),
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` $rows `,` $cols `,` $height `,` $width `,` $input_stride `,` $output_stride `,` $input_offset `,` $output_offset `,` $input `)`"
    )
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TileSignature {
    pub rows: usize,
    pub cols: usize,
    pub height: usize,
    pub width: usize,
    pub input_stride: usize,
    pub output_stride: usize,
    pub input_offset: usize,
    pub output_offset: usize,
    pub input: TileInput,
}

#[cfg_attr(
    feature = "compiler",
    format("`(` `[` vec($rows, CharSpace(`,`)) `]` `,` `[` vec($cols, CharSpace(`,`)) `]` `)`")
)]
#[derive(Default, Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TileIndices {
    pub rows: Vec<usize>,
    pub cols: Vec<usize>,
}

impl TileIndices {
    pub fn tables(&self) -> airr_host_std::tensor::TileIndex<'_> {
        [&self.rows, &self.cols]
    }
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` `[` vec($inputs, CharSpace(`,`)) `]` `,` `[` vec($indices, CharSpace(`,`)) `]` `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TileViews {
    pub inputs: Vec<TileSignature>,
    pub indices: Vec<TileIndices>,
}

impl TileViews {
    pub fn index_buffers(&self) -> usize {
        self.inputs
            .iter()
            .map(|view| view.plan().index_axes().count())
            .sum()
    }
}

// The typed block program is independent of host tensor graph operators.
// Keep the translation exhaustive so a new frontend operation always needs
// a corresponding code generator.
macro_rules! tile_functions {
    ($($name:ident),*) => {
        #[cfg_attr(feature = "compiler", format)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
        pub enum TileFn {
            Bits(u32),
            For(i32, i32),
            ForBound(i32),
            IfBlock(usize, i64),
            IfBlockBound(usize),
            Sum(usize),
            Maximum(usize),
            Mean(usize),
            Extract(usize, usize, usize, usize),
            Cat(usize),
            Prefix(usize, usize),
            Scan(usize, bool),
            Coord(usize),
            Keep(usize),
            Reshape(usize, usize),
            $($name),*
        }
        impl TileFn {
            pub fn lower(self) -> airr_host_std::tensor::TileMath {
                use airr_host_std::tensor::TileMath as T;
                match self {
                    Self::Bits(n) => T::Bits(n),
                    Self::For(start, end) => T::For(start, Some(end)),
                    Self::ForBound(start) => T::For(start, None),
                    Self::IfBlock(axis, limit) => T::IfBlock(axis, Some(limit)),
                    Self::IfBlockBound(axis) => T::IfBlock(axis, None),
                    Self::Sum(axis) => T::Sum(axis),
                    Self::Maximum(axis) => T::Maximum(axis),
                    Self::Mean(axis) => T::Mean(axis),
                    Self::Extract(i, j, h, w) => T::Extract(i, j, h, w),
                    Self::Cat(axis) => T::Cat(axis),
                    Self::Prefix(axis, n) => T::Prefix(axis, n),
                    Self::Scan(axis, reverse) => T::Scan(axis, reverse),
                    Self::Coord(axis) => T::Coord(axis),
                    Self::Keep(n) => T::Keep(n),
                    Self::Reshape(h, w) => T::Reshape(h, w),
                    $(Self::$name => T::$name),*
                }
            }
        }
    };
}
tile_functions!(
    Limit,
    Iteration,
    Next,
    Else,
    EndIf,
    Add,
    Sub,
    Mul,
    Div,
    Neg,
    Abs,
    Ceil,
    Floor,
    Min,
    Max,
    Exp,
    Exp2,
    Log,
    Log2,
    Sqrt,
    Rsqrt,
    Sin,
    Cos,
    Tanh,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    Where,
    And,
    Or,
    Not,
    Valid,
    RoundBF16,
    RoundFP16,
    RoundE4M3FN,
    RoundE5M2,
    RoundE2M1FN,
    Widen,
    Transpose
);

#[cfg_attr(
    feature = "compiler",
    format("`(` $op `,` `[` vec($inputs, CharSpace(`,`)) `]` `,` $location `)`")
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TileNode {
    pub op: TileFn,
    pub inputs: Vec<usize>,
    pub location: String,
}

#[cfg_attr(
    feature = "compiler",
    format("`(` `[` vec($nodes, CharSpace(`,`)) `]` `,` $output `)`")
)]
#[derive(Clone, Default, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TileProgram {
    pub nodes: Vec<TileNode>,
    pub output: usize,
}

impl TileProgram {
    pub fn needs_limit(&self) -> bool {
        self.nodes.iter().any(|n| n.op.lower().needs_limit())
    }
    pub fn needs_key(&self) -> bool {
        self.nodes.iter().any(|v| matches!(v.op, TileFn::Keep(_)))
    }
    pub fn steps(&self) -> Vec<airr_host_std::tensor::TileStep<'_>> {
        self.nodes
            .iter()
            .map(|n| airr_host_std::tensor::TileStep {
                op: n.op.lower(),
                inputs: &n.inputs,
            })
            .collect()
    }
}

impl TileSignature {
    pub fn plan(self) -> airr_host_std::tensor::TileMatrix {
        airr_host_std::tensor::TileMatrix {
            shape: [self.rows, self.cols],
            block: [self.height, self.width],
            input_stride: self.input_stride,
            output_stride: self.output_stride,
            input_offset: self.input_offset,
            output_offset: self.output_offset,
            input: {
                use airr_host_std::tensor::TileMapping as T;
                match self.input {
                    TileInput::Matrix => T::Matrix,
                    TileInput::Transposed => T::Transposed,
                    TileInput::Vector(a) => T::Vector(a),
                    TileInput::Scale(a) => T::Scale(a),
                    TileInput::Gather(m, n) => T::Gather(m, n),
                    TileInput::Take(m, n, axes) => T::Take(m, n, axes),
                    TileInput::ScatterSum(m, n, axis) => T::ScatterSum(m, n, axis),
                    TileInput::Segment(a, s, n) => T::Segment(a, s, n),
                }
            },
        }
    }
}

#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum Fold {
    Sum,
    Max,
    Mean,
}

#[cfg_attr(
    feature = "compiler",
    format("`(` $op `,` $axis `,` $rows `,` $cols `,` $width `,` $chunk `)`")
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Reduction {
    pub op: Fold,
    pub axis: usize,
    pub rows: usize,
    pub cols: usize,
    pub width: usize,
    pub chunk: usize,
}

impl Reduction {
    pub fn plan(self) -> airr_host_std::tensor::TileReduction {
        use airr_host_std::tensor::{TileFold, TileReduction};
        TileReduction {
            shape: [self.rows, self.cols],
            axis: self.axis,
            width: self.width,
            chunk: self.chunk,
            op: match self.op {
                Fold::Sum => TileFold::Sum,
                Fold::Max => TileFold::Max,
                Fold::Mean => TileFold::Mean,
            },
        }
    }
}

#[cfg_attr(
    feature = "compiler",
    format(
        "`(` `[` vec($groups, CharSpace(`,`)) `]` `,` `[` vec($batch, CharSpace(`,`)) `]` `,` $m `,` $n `,` $k `,` $bound_k `,` $height `,` $width `,` $chunk `,` $mma `,` $output `,` $post `)`"
    )
)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Product {
    #[serde(default, skip_serializing_if="Vec::is_empty")]
    pub groups: Vec<usize>,
    pub batch: Vec<usize>,
    pub m: usize,
    pub n: usize,
    pub k: usize,
    pub bound_k: bool,
    pub height: usize,
    pub width: usize,
    pub chunk: usize,
    pub mma: bool,
    pub output: Ty,
    pub post: TileProgram,
}

impl Product {
    pub fn plan<'a>(
        &'a self,
        steps: &'a [airr_host_std::tensor::TileStep<'a>],
    ) -> airr_host_std::tensor::TileProduct<'a> {
        airr_host_std::tensor::TileProduct {
            groups: &self.groups,
            batch: &self.batch,
            post: airr_host_std::tensor::TileExpr {
                nodes: steps,
                result: self.post.output,
                indices: &[],
            },
            m: self.m,
            n: self.n,
            k: self.k,
            block: [self.height, self.width, self.chunk],
            mma: self.mma,
        }
    }
}

/// Runtime lengths are supplied by the scalar operand following the ids.
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum TileBins {
    Fixed(i64),
    Runtime,
}

/// Typed operations survive checking and inlining. The result type selects
/// specification-only inference or execution of the same operator.
#[cfg_attr(feature = "compiler", format)]
#[derive(Clone, Debug, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub enum TensorOp {
    LayoutMake,
    LayoutSize,
    LayoutCosize,
    LayoutOffset,
    LayoutByteOffset,
    ViewMapping,
    View,
    ViewTranspose,
    ViewSlice,
    ViewTile,
    ViewReshape,
    ViewPack,
    ViewGet,
    ViewCopy,
    New(Ty),
    Spec(Ty),
    SymbolicSpec(Ty),
    DataDim,
    ShapeAxis,
    Fill(Ty, bool),
    Add,
    Multiply,
    SubtractScalar(i64),
    Matmul,
    MatmulF32,
    Relu,
    Trace(TensorProgram),
    Launch(TensorProgram, usize, i32),
    LaunchMatrix(TileSignature, i32),
    LaunchTiles(TileProgram, TileViews, i32),
    LaunchDenseTiles(TileProgram, usize, usize, usize, i32),
    TileMath(TileFn),
    TileLoadFill(usize, usize, u32),
    TileGather(TileIndices),
    TileTake(usize),
    TileScatterSum(usize),
    TileIndices,
    LaunchIndices(usize, i32),
    TileLastIndex,
    LaunchLastIndex(TileBins, usize, i32),
    TileHistogram,
    LaunchHistogram(TileBins, usize, i32),
    TileBroadcast(usize),
    TileBlockScale(usize),
    TileDropout(usize),
    TileScatter(TileIndices),
    TileLoad,
    TileLoadMatrix(usize, usize),
    TilePermute,
    TileReduce(Fold, usize, usize),
    LaunchScan(usize, bool, usize, usize, i32),
    LaunchReduction(Reduction, i32),
    LaunchBoundReduction(Fold, usize, usize, usize, bool, i32),
    TileProduct(bool, usize),
    LaunchProduct(Product, i32),
    LaunchGroupedProduct(Product, i32),
    LaunchCountedProduct(Product, i32),
    TileStore,
    TileId,
    Simt(String, i32, SimtSignature),
    Parallel(ParallelPlan),
    ParallelGrid(usize),
    ParallelIndex,
    Shared(Ty, usize),
    Barrier,
    CopyAsync,
    CommitGroup,
    WaitGroup(usize),
    MBarrier(usize),
    MArrive,
    MTest,
    MWait,
    WarpSize,
    WarpId,
    LaneId,
    WarpSum,
    BlockSum,
    BlockPrefix(bool),
    BlockBroadcast(u32),
    WarpPrefix(bool),
    // A zero mask selects all physically present lanes. Explicit masks
    // are nonzero and identify the same subset in each warp.
    WarpBroadcast(u32, u32),
    ShuffleUp(u32, u32),
    ShuffleDown(u32, u32),
    ShuffleXor(u32, u32),
    SyncWarp(u32),
    SimtLiteral(u32),
    SimtWiden,
    SimtRound(Ty),
    SimtMin,
    IndexAdd,
    IndexSub,
    IndexMul,
    CudaStream(i32),
    CudaCapture(CapturePlan, i32),
    CudaReplay,
    CudaRebind,
    CudaMemoryInfo,
    CudaPoolLimit,
    RandomKey,
    RandomBits,
    Register,
    Implementation,
    Vjp(bool),
    Jvp,
    WithVjp(bool),
    WithJvp,
    ShardRows,
    ShardK,
    WithRowShard,
    SaveCheckpoint,
    LoadCheckpoint,
    ToDevice(i32),
    ToCpu,
    ToCpuAsync,
    ItemAsync,
    GlobalIdx(usize),
    BlockIdx(usize),
    BlockDim(usize),
    ThreadIdx(usize),
    SimtLoad,
    SimtStore,
    Output,
    StableHlo,
    Explain,
    Jit(TensorBackend),
    JitPartition(TensorPartition),
    Execute,
    Clone,
    Signature,
    Shape,
    Strides,
    Dtype,
    Device,
    Ndim,
    Numel,
    AsVector,
    LayoutMakeTv,
    ViewWrite,
    TileWrite,
    TiledCopy,
    CopyLane,
    PartitionSrc,
    PartitionDst,
    FragmentCopy,
    LaunchCute(CuteSignature, i32),
    MmaAtom,
    TiledMma,
    MmaLane,
    PartitionA,
    PartitionB,
    PartitionC,
    FragmentMma,
}

fn checkpoint_record(ty: &Ty) -> bool {
    let Ty::Struct(record) = ty else { return false };
    record.0.module != "<builtin>"
        && record.rust_path().is_none()
        && !record.is_array()
        && !record.0.fields.is_empty()
        && record.0.fields.iter().all(|field| {
            matches!(
                field.ty,
                Ty::I64 | Ty::F64 | Ty::RustNumber(RustNumber::F32)
            ) || matches!(
                field.ty.tensor_parts(),
                Some((
                    TensorKind::Value,
                    Ty::I64 | Ty::F64 | Ty::RustNumber(RustNumber::F32)
                ))
            ) || checkpoint_record(&field.ty)
        })
}

impl TensorOp {
    pub fn trace_inputs(specs: &[Ty]) -> Result<Vec<Ty>, String> {
        let f32 = Ty::RustNumber(RustNumber::F32);
        let mixed = matches!(specs, [a,b,..] if a == b
            && matches!(a.tensor_parts(), Some((TensorKind::Spec, t)) if t.float16() == Some("f16")))
            && !specs.iter().any(Ty::is_symbolic_spec);
        let rest = if mixed { &specs[2..] } else { specs };
        if specs.is_empty() || rest.iter().any(|s| s.spec_element() != Some(&f32)) {
            return Err("trace requires TensorSpec<f32> inputs, optionally preceded by two concrete FP16 matrices".into());
        }
        specs.iter().map(|s| TensorKind::Value.ty(s.spec_element().unwrap().clone())).collect()
    }

    pub fn query(name: &str) -> Option<Self> {
        Some(match name {
            "shape" => Self::Shape,
            "strides" => Self::Strides,
            "dtype" => Self::Dtype,
            "device" => Self::Device,
            "output" => Self::Output,
            "ndim" => Self::Ndim,
            "numel" => Self::Numel,
            _ => return None,
        })
    }

    pub fn definition(&self) -> Option<airr_host_std::tensor::Operator> {
        use airr_host_std::tensor::{ADD, MATMUL, MULTIPLY, RELU, subtract_scalar};
        match self {
            Self::Add => Some(ADD),
            Self::Multiply => Some(MULTIPLY),
            Self::SubtractScalar(rhs) => Some(subtract_scalar(*rhs)),
            Self::Matmul => Some(MATMUL),
            Self::Relu => Some(RELU),
            _ => None,
        }
    }

    /// Validate the device ABI before specializing the body and again when
    /// checking the resulting host instruction.
    pub fn simt_result_type(args: &[Ty], sig: &SimtSignature) -> Result<Ty, String> {
        let args = if sig.shared_max != 0 {
            let [rest @ .., Ty::I64] = args else {
                return Err("gpu.launch requires i64 shared_bytes".into());
            };
            rest
        } else {
            args
        };
        let [params @ .., grid, block] = args else {
            return Err("missing launch dimensions".into());
        };
        let rank = |ty: &Ty| match ty {
            Ty::I64 => Some(1),
            _ => ty
                .array_parts()
                .and_then(|(item, n)| (item == &Ty::I64 && (2..=3).contains(&n)).then_some(n)),
        };
        if rank(grid).is_none()
            || rank(grid) != rank(block)
            || (!sig.extents.is_empty() && rank(grid) != Some(sig.extents.len()))
            || sig.extents.iter().any(|&i| params.get(i) != Some(&Ty::I64))
        {
            return Err(
                "gpu.launch requires i64 length and matching grid_dim, block_dim (i64, [i64; 2] or [i64; 3])"
                    .into(),
            );
        }
        let outputs = sig
            .outputs
            .iter()
            .map(|&i| params.get(i).cloned())
            .collect::<Option<Vec<_>>>()
            .ok_or("invalid SIMT output")?;
        let views = params.iter().enumerate().filter_map(|(i, ty)| {
            matches!(ty.tensor_parts(), Some((TensorKind::View, _))).then_some(i)
        });
        if views.ne(sig.views.iter().copied()) || sig.views.iter().any(|i| sig.outputs.contains(i))
        {
            return Err(
                "gpu.launch requires read-only view inputs, use layout.copy for strided writes"
                    .into(),
            );
        }
        let buffer = |ty: &Ty| {
            matches!(ty.tensor_parts(), Some((TensorKind::Value | TensorKind::View, t))
                if matches!(t, Ty::I64 | Ty::RustNumber(RustNumber::F32)) || t.float16().is_some())
        };
        if outputs.iter().any(|ty| !buffer(ty))
            || params
                .iter()
                .any(|ty| !buffer(ty) && !matches!(ty, Ty::I64 | Ty::RustNumber(RustNumber::F32)))
        {
            return Err(
                "gpu.launch requires i64, f32, BF16 or FP16 buffers and i64 or f32 scalars".into(),
            );
        }
        Ok(match outputs.as_slice() {
            [] => Ty::Null,
            [out] => out.clone(),
            _ => Ty::Struct(RecordType::tuple(outputs)),
        })
    }

    pub fn result_type(&self, inputs: &[Ty]) -> Result<Ty, String> {
        let inputs = match (self, inputs) {
            (
                Self::Simt(..)
                | Self::LaunchCute(..)
                | Self::Launch(..)
                | Self::LaunchMatrix(..)
                | Self::LaunchTiles(..)
                | Self::LaunchDenseTiles(..)
                | Self::LaunchIndices(..)
                | Self::LaunchHistogram(..)
                | Self::LaunchLastIndex(..)
                | Self::LaunchScan(..)
                | Self::LaunchReduction(..)
                | Self::LaunchBoundReduction(..)
                | Self::LaunchProduct(..)
                | Self::LaunchGroupedProduct(..)
                | Self::LaunchCountedProduct(..)
                | Self::Execute,
                [args @ .., stream],
            ) if stream.is_cuda_stream() => args,
            _ => inputs,
        };
        let graph = |name: &str, arguments: Vec<Ty>| {
            Ty::Struct(RecordType(Arc::new(Layout {
                module: "<builtin>".into(),
                name: name.into(),
                arguments,
                fields: vec![],
            })))
        };
        let shape = |ty: &Ty| {
            matches!(ty, Ty::Vector(Element::I64 | Element::Usize))
                || ty
                    .array_parts()
                    .is_some_and(|(el, _)| matches!(el, Ty::I64 | Ty::Usize))
        };
        let axes = |ty: &Ty| {
            matches!(ty, Ty::I64 | Ty::Vector(Element::I64))
                || ty.array_parts().is_some_and(|(el, _)| *el == Ty::I64)
                || ty
                    .tuple_fields()
                    .is_some_and(|ts| ts.iter().all(|t| *t == Ty::I64))
        };
        let view = |t: &Ty| matches!(t.tensor_parts(), Some((TensorKind::View, _)));
        match (self, inputs) {
            (Self::LayoutMake, [s, t] | [s, t, Ty::I64]) if axes(s) && axes(t) => {
                return Ok(storage_type("TensorLayout"));
            }
            (Self::LayoutMakeTv, [t, v]) if t.is_tensor_layout() && v.is_tensor_layout() => {
                return Ok(storage_type("ThreadLayout"));
            }
            (Self::TiledCopy, [tv]) if tv.is_thread_layout() => return Ok(storage_type("TiledCopy")),
            (Self::MmaAtom, [shape]) if axes(shape) => return Ok(storage_type("MmaAtom")),
            (Self::TiledMma, [atom]) if atom.cute_kind() == Some("MmaAtom") => return Ok(storage_type("TiledMma")),
            (Self::MmaLane, [plan, Ty::I64]) if plan.cute_kind() == Some("TiledMma") =>
                return Ok(storage_type("MmaLane")),
            (Self::PartitionA | Self::PartitionB | Self::PartitionC, [lane, x])
                if lane.cute_kind() == Some("MmaLane") && view(x) =>
                return Ok(storage_type(match self {
                    Self::PartitionA => "MmaA",
                    Self::PartitionB => "MmaB",
                    _ => "MmaC",
                })),
            (Self::FragmentMma, [lane, a, b, c]) if lane.cute_kind() == Some("MmaLane")
                && a.cute_kind() == Some("MmaA") && b.cute_kind() == Some("MmaB")
                && c.cute_kind() == Some("MmaC") => return Ok(Ty::Null),
            (Self::LaunchCute(sig, _), [a, b, c]) if sig.spans.len() == 3 && a == b &&
                matches!(a.tensor_parts(), Some((TensorKind::Value, t)) if t.float16() == Some("f16")) &&
                matches!(c.tensor_parts(), Some((TensorKind::Value, Ty::RustNumber(RustNumber::F32)))) =>
                return Ok(c.clone()),
            (Self::CopyLane, [plan, Ty::I64]) if plan.cute_kind() == Some("TiledCopy") =>
                return Ok(storage_type("CopyLane")),
            (Self::PartitionSrc | Self::PartitionDst, [lane, x])
                if lane.cute_kind() == Some("CopyLane") && view(x) =>
                return Ok(storage_type(if *self == Self::PartitionSrc { "CopySource" } else { "CopyDestination" })),
            (Self::FragmentCopy, [lane, src, dst])
                if lane.cute_kind() == Some("CopyLane") && src.cute_kind() == Some("CopySource")
                    && dst.cute_kind() == Some("CopyDestination") => return Ok(Ty::Null),
            (Self::LaunchCute(sig, _), [x, dst]) if sig.spans.len() == 2 && x == dst &&
                matches!(x.tensor_parts(), Some((TensorKind::Value, Ty::RustNumber(RustNumber::I32)))) =>
                return Ok(dst.clone()),
            (Self::LayoutOffset, [l, i]) if (l.is_tensor_layout() || l.is_thread_layout()) && axes(i) => return Ok(Ty::I64),
            (Self::LayoutSize, [l]) if l.is_thread_layout() => return Ok(Ty::I64),
            (Self::LayoutCosize | Self::LayoutSize | Self::LayoutByteOffset, [l])
                if l.is_tensor_layout() || view(l) =>
            {
                return Ok(Ty::I64);
            }
            (Self::View | Self::ViewWrite, [x, rest @ ..])
                if let Some((TensorKind::Value, item)) = x.tensor_parts()
                    && (rest.is_empty() || matches!(rest,[l] if l.is_tensor_layout())) =>
            {
                return TensorKind::View.ty(item.clone());
            }
            (Self::ViewMapping, [x]) if view(x) => return Ok(storage_type("TensorLayout")),
            (Self::ViewTranspose, [x]) if view(x) => return Ok(x.clone()),
            (Self::ViewSlice, [x, a, b] | [x, a, b, _])
                if view(x) && axes(a) && axes(b) && inputs[3..].iter().all(axes) =>
            {
                return Ok(x.clone());
            }
            (Self::ViewTile | Self::TileWrite, [x, a, b]) if view(x) && axes(a) && axes(b) => return Ok(x.clone()),
            (Self::ViewReshape, [x, s]) if view(x) && axes(s) => return Ok(x.clone()),
            (Self::ViewGet, [x, i])
                if let Some((TensorKind::View, item)) = x.tensor_parts()
                    && axes(i) =>
            {
                return Ok(item.clone());
            }
            (Self::ViewPack, [x]) if let Some((TensorKind::View, item)) = x.tensor_parts() => {
                return TensorKind::Value.ty(item.clone());
            }
            (Self::ViewCopy, [src, dst, target])
                if let Some((TensorKind::View, item)) = src.tensor_parts()
                    && dst.tensor_parts() == Some((TensorKind::Value, item))
                    && target.is_tensor_layout() =>
            {
                return Ok(dst.clone());
            }
            _ => (),
        }
        if inputs.iter().any(Ty::is_fp16_graph) && !matches!(self,
            Self::Output | Self::StableHlo | Self::Explain | Self::Execute
            | Self::Jit(TensorBackend::Native | TensorBackend::TensorIr(_))) {
            return Err("FP16 product graphs support native CPU and TensorIR without fallback".into());
        }
        if inputs.iter().any(Ty::is_symbolic_graph)
            && !matches!(
                self,
                Self::Output | Self::Jit(_) | Self::Execute | Self::Explain
            )
        {
            return Err(format!(
                "{self:?} requires a concrete graph signature, bind symbolic dimensions first"
            ));
        }
        if let Some(def) = self.definition() {
            if inputs.iter().any(Ty::is_symbolic_spec) {
                if let Some(t) = inputs.first().and_then(Ty::spec_element)
                    && t.float16().is_none()
                    && inputs.len() == def.inputs.len()
                    && inputs.iter().all(|x| x.spec_element() == Some(t))
                {
                    return TensorKind::Symbolic.ty(t.clone());
                }
                return Err(format!(
                    "{} expects same-type tensor specifications",
                    def.name
                ));
            }
            if inputs.iter().any(view) {
                return Err("tensor operators on views require layout.contiguous first".into());
            }
            if let Some(x) = def.result_type(inputs)
                && let Some((_, t)) = x.tensor_parts()
            {
                if t.float16().is_some() {
                    return Err(
                        "BF16 and FP16 require explicit widening or matmul with accum_dtype = f32"
                            .into(),
                    );
                }
                return Ok(x.clone());
            }
            return Err(format!(
                "{} expects {} same-type Tensor or TensorSpec inputs, received {inputs:?}",
                def.name,
                def.inputs.len()
            ));
        }
        match (self, inputs) {
            (Self::MatmulF32, [a, b])
                if a == b
                    && matches!(a.tensor_parts(), Some((TensorKind::Value,t)) if t.float16().is_some()) =>
            {
                TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))
            }
            (Self::SimtWiden, [t]) if t.float16().is_some() => Ok(Ty::RustNumber(RustNumber::F32)),
            (Self::SimtRound(t), [Ty::RustNumber(RustNumber::F32)]) if t.float16().is_some() => {
                Ok(t.clone())
            }
            (Self::CudaStream(_), []) => Ok(graph("CudaStream", vec![])),
            (Self::CudaCapture(plan, _), [x, ..])
                if plan.accepts(inputs)
                    && x.tensor_parts()
                        == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                Ok(graph("CudaGraph", vec![]))
            }
            (Self::CudaRebind, [g, old, new])
                if g.is_cuda_graph()
                    && old == new
                    && new.tensor_parts()
                        == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                Ok(g.clone())
            }
            (Self::CudaReplay, [g, x])
                if g.is_cuda_graph()
                    && x.tensor_parts()
                        == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                Ok(x.clone())
            }
            (Self::SaveCheckpoint | Self::LoadCheckpoint, [state, Ty::String]) => {
                if !checkpoint_record(state) {
                    return Err("training checkpoint requires a named record of i64, f32, f64 or dense tensors of those types".into());
                }
                Ok(if matches!(self, Self::SaveCheckpoint) {
                    Ty::Null
                } else {
                    state.clone()
                })
            }
            (Self::CudaMemoryInfo, [s]) if s.is_cuda_stream() => Ok(Ty::String),
            (Self::CudaPoolLimit, [s, Ty::I64]) if s.is_cuda_stream() => Ok(Ty::Null),
            (Self::RandomKey, [Ty::I64, Ty::I64, Ty::I64, Ty::I64])
            | (Self::RandomBits, [Ty::I64, Ty::I64, Ty::I64]) => Ok(Ty::I64),
            (
                Self::TileId
                | Self::GlobalIdx(_)
                | Self::BlockIdx(_)
                | Self::BlockDim(_)
                | Self::ThreadIdx(_),
                [],
            ) => Ok(Ty::I64),
            (Self::SimtLoad, [x, Ty::I64])
                if let Some((TensorKind::Value, item)) = x.tensor_parts() =>
            {
                Ok(item.clone())
            }
            (Self::SimtStore, [out, Ty::I64, value])
                if out.tensor_parts() == Some((TensorKind::Value, value)) =>
            {
                Ok(Ty::Null)
            }
            (Self::Simt(_, _, sig), args) => Self::simt_result_type(args, sig),
            (Self::Parallel(plan), [params @ .., Ty::I64]) => plan.check(params),
            (Self::ParallelGrid(1..=1024), [Ty::I64]) => Ok(Ty::I64),
            (Self::Shared(ty, _), []) => TensorKind::Value.ty(ty.clone()),
            (Self::CopyAsync, [dst, Ty::I64, src, Ty::I64, Ty::I64, rest @ ..])
                if (rest.is_empty() || matches!(rest,[bar, Ty::I64] if bar.is_mbarrier()))
                    && dst == src
                    && matches!(
                        src.tensor_parts(),
                        Some((TensorKind::Value, Ty::I64 | Ty::RustNumber(RustNumber::F32)))
                    ) =>
            {
                Ok(Ty::Null)
            }
            (Self::MBarrier(_), []) => Ok(MBARRIER.clone()),
            (Self::MArrive, [bar]) if bar.is_mbarrier() => Ok(MBARRIER_TOKEN.clone()),
            (Self::MTest | Self::MWait, [bar, token])
                if bar.is_mbarrier() && token.is_mbarrier_token() =>
            {
                Ok(if matches!(self, Self::MTest) {
                    Ty::Bool
                } else {
                    Ty::Null
                })
            }
            (Self::Barrier | Self::SyncWarp(_) | Self::CommitGroup | Self::WaitGroup(_), []) => {
                Ok(Ty::Null)
            }
            (Self::WarpSize | Self::WarpId | Self::LaneId, []) => Ok(Ty::I64),
            (
                Self::WarpSum
                | Self::BlockSum
                | Self::BlockPrefix(_)
                | Self::BlockBroadcast(_)
                | Self::WarpPrefix(_)
                | Self::WarpBroadcast(..)
                | Self::ShuffleUp(..)
                | Self::ShuffleDown(..)
                | Self::ShuffleXor(..),
                [ty @ (Ty::I64 | Ty::RustNumber(RustNumber::F32))],
            ) => Ok(ty.clone()),
            (Self::SimtLiteral(_), []) => Ok(Ty::RustNumber(RustNumber::F32)),
            (
                Self::SimtMin | Self::IndexAdd | Self::IndexSub | Self::IndexMul,
                [Ty::I64, Ty::I64],
            ) => Ok(Ty::I64),
            (Self::TileMath(_), xs)
                if xs
                    .iter()
                    .all(|t| t.tensor_parts().is_some() || matches!(t, Ty::I64 | Ty::F64)) =>
            {
                xs.iter()
                    .find(|t| t.tensor_parts().is_some())
                    .cloned()
                    .ok_or_else(|| "expected a Tile value".into())
            }
            (Self::TileLoadFill(..), [x] | [x, Ty::I64, Ty::I64]) if x.tensor_parts().is_some() => {
                Ok(x.clone())
            }
            (Self::TileId, [Ty::I64]) => Ok(Ty::I64),
            (Self::TileIndices | Self::LaunchIndices(..), [values])
                if values.tensor_parts()
                    == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                if let Self::LaunchIndices(width, _) = self {
                    airr_host_std::tensor::TileVector::Indices { width: *width }
                        .grid(&[0])
                        .map_err(|e| e.to_string())?;
                }
                TensorKind::Value.ty(Ty::I64)
            }
            (Self::TileLastIndex | Self::TileHistogram, [ids])
                if ids.tensor_parts() == Some((TensorKind::Value, &Ty::I64)) =>
            {
                if matches!(self, Self::TileLastIndex) {
                    Ok(ids.clone())
                } else {
                    TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))
                }
            }
            (
                Self::LaunchLastIndex(bins, width, _) | Self::LaunchHistogram(bins, width, _),
                [ids, bound @ ..],
            ) if ids.tensor_parts() == Some((TensorKind::Value, &Ty::I64))
                && matches!(
                    (bins, bound),
                    (TileBins::Fixed(_), []) | (TileBins::Runtime, [Ty::I64])
                ) =>
            {
                use airr_host_std::tensor::TileVector;
                let bins = match *bins {
                    TileBins::Fixed(n) => n,
                    TileBins::Runtime => 0,
                };
                let width = *width;
                let (plan, ty) = if matches!(self, Self::LaunchLastIndex(..)) {
                    (TileVector::LastIndex { bins, width }, Ty::I64)
                } else {
                    (
                        TileVector::Histogram { bins, width },
                        Ty::RustNumber(RustNumber::F32),
                    )
                };
                plan.grid(&[0]).map_err(|e| e.to_string())?;
                TensorKind::Value.ty(ty)
            }
            (Self::TileScatterSum(0 | 1), [x, ids])
                if x.tensor_parts()
                    == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32)))
                    && ids.tensor_parts() == Some((TensorKind::Value, &Ty::I64)) =>
            {
                Ok(x.clone())
            }
            (Self::TileTake(axes), [x, ids @ ..])
                if (1..=3).contains(axes)
                    && ids.len() == axes.count_ones() as usize
                    && x.tensor_parts()
                        == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32)))
                    && ids
                        .iter()
                        .all(|v| v.tensor_parts() == Some((TensorKind::Value, &Ty::I64))) =>
            {
                Ok(x.clone())
            }
            (
                Self::TileLoad
                | Self::TileGather(_)
                | Self::TileBroadcast(_)
                | Self::TileBlockScale(_)
                | Self::TileDropout(_)
                | Self::TilePermute
                | Self::TileReduce(..),
                [x],
            )
            | (Self::TileLoadMatrix(..), [x, Ty::I64, Ty::I64])
                if x.tensor_parts().is_some() =>
            {
                Ok(x.clone())
            }
            (Self::TileStore | Self::TileScatter(_), [out, x])
                if out == x && x.tensor_parts().is_some() =>
            {
                Ok(Ty::Null)
            }
            (
                Self::TileProduct(mma, _)
                | Self::LaunchProduct(Product { mma, .. }, _)
                | Self::LaunchGroupedProduct(Product { mma, .. }, _)
                | Self::LaunchCountedProduct(Product { mma, .. }, _),
                [a, b, bias, tail @ ..],
            ) if (match self {
                Self::LaunchCountedProduct(..) => matches!(tail, [counts] if counts == bias),
                Self::LaunchGroupedProduct(..) => {
                    matches!(tail, [table] if table.tensor_parts() == Some((TensorKind::Value, &Ty::I64)))
                }
                _ => tail.is_empty(),
            }) && a == b
                && matches!(a.tensor_parts(),Some((TensorKind::Value,t)) if t.float16().is_some() || !mma && *t==Ty::RustNumber(RustNumber::F32))
                && bias.tensor_parts()
                    == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                match self {
                    Self::LaunchProduct(sig, _)
                    | Self::LaunchGroupedProduct(sig, _)
                    | Self::LaunchCountedProduct(sig, _) => {
                        TensorKind::Value.ty(sig.output.clone())
                    }
                    _ => Ok(bias.clone()),
                }
            }
            (Self::LaunchBoundReduction(..), [x, dims @ ..])
                if matches!(dims.len(), 1 | 3)
                    && dims.iter().all(|d| matches!(d, Ty::I64 | Ty::Usize))
                    && x.tensor_parts()
                        == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                Ok(x.clone())
            }
            (Self::LaunchScan(axis, reverse, h, w, _), [x])
                if x.tensor_parts()
                    == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                airr_host_std::tensor::TileScan {
                    axis: *axis,
                    reverse: *reverse,
                    block: [*h, *w],
                }
                .levels(&[0, 0])
                .map_err(|e| e.to_string())?;
                Ok(x.clone())
            }
            (Self::LaunchReduction(..), [x])
                if x.tensor_parts()
                    == Some((TensorKind::Value, &Ty::RustNumber(RustNumber::F32))) =>
            {
                Ok(x.clone())
            }
            (Self::LaunchTiles(graph, ..) | Self::LaunchDenseTiles(graph, ..), xs) => {
                let xs = if graph.needs_limit() {
                    let [buffers @ .., Ty::I64] = xs else {
                        return Err("Tile control flow requires an i64 parameter".into());
                    };
                    buffers
                } else {
                    xs
                };
                let xs = if graph.needs_key() {
                    let [buffers @ .., Ty::I64] = xs else {
                        return Err("Tile random operations require an i64 rng_key".into());
                    };
                    buffers
                } else {
                    xs
                };
                let t = TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))?;
                if let Self::LaunchDenseTiles(_, reads, h, w, _) = self {
                    if xs.len() != *reads || xs.iter().any(|x| x != &t) {
                        return Err("dynamic Tile requires aligned Tensor<f32> operands".into());
                    }
                    airr_host_std::tensor::TileExpr {
                        nodes: &graph.steps(),
                        result: graph.output,
                        indices: &[],
                    }
                    .dense_types(*reads, [*h, *w])
                    .map_err(|e| e.to_string())?;
                    return Ok(t);
                }
                let Self::LaunchTiles(_, views, _) = self else {
                    unreachable!()
                };
                let reads = views.inputs.len();
                let count = views.index_buffers();
                let buffers = xs
                    .len()
                    .checked_sub(count)
                    .ok_or("missing Tile gather arguments")?;
                let (xs, indices) = xs.split_at(buffers);
                if indices
                    .iter()
                    .any(|v| v.tensor_parts() != Some((TensorKind::Value, &Ty::I64)))
                {
                    return Err("Tile gather requires i64 index tensors".into());
                }
                if reads == 0
                    || !(reads..=reads + 1).contains(&xs.len())
                    || xs.iter().any(|x| x != &t)
                {
                    return Err("invalid two-dimensional Tile program".into());
                }
                let plans = views.inputs.iter().map(|v| v.plan()).collect::<Vec<_>>();
                let plan = plans[0];
                if views.indices.len() != reads + 1 {
                    return Err("missing Tile index table".into());
                }
                let indices = views
                    .indices
                    .iter()
                    .map(TileIndices::tables)
                    .collect::<Vec<_>>();
                airr_host_std::tensor::TileExpr {
                    indices: &indices,
                    ..Default::default()
                }
                .check_indices(&plans)
                .map_err(|e| e.to_string())?;
                airr_host_std::tensor::tile_types(
                    plan.block,
                    plan.shape,
                    reads,
                    &graph.steps(),
                    graph.output,
                )
                .map_err(|e| e.to_string())?;
                Ok(t)
            }
            (Self::LaunchMatrix(..), xs) => {
                let t = TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))?;
                if !(1..=2).contains(&xs.len()) || xs.iter().any(|x| x != &t) {
                    return Err("matrix launch expects Tensor<f32> operands".into());
                }
                Ok(t)
            }
            (Self::Launch(program, _, _), xs) => {
                let t = TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))?;
                if xs.is_empty()
                    || xs.iter().any(|x| x != &t)
                    || program.output >= xs.len() + program.nodes.len()
                {
                    return Err("launch expects Tensor<f32> inputs and one output".into());
                }
                Ok(t)
            }
            (Self::Trace(program), specs) => {
                let signature = Self::trace_inputs(specs)?;
                let mixed = specs[0].spec_element().is_some_and(|t| t.float16().is_some());
                if mixed && (!program.nodes.first().is_some_and(|n| n.op == Self::MatmulF32 && n.inputs == [0,1])
                    || program.output < specs.len()) {
                    return Err("FP16 trace must begin with matmul(a, b, accum_dtype = f32)".into());
                }
                for (i, node) in program.nodes.iter().enumerate() {
                    if mixed && i == 0 { continue; }
                    if node
                        .op
                        .definition()
                        .is_none_or(|op| op.inputs.len() != node.inputs.len())
                        || node.inputs.iter().any(|&v| v >= specs.len() + i || (mixed && v < 2))
                        || (mixed && !matches!(node.op, Self::Add | Self::Relu))
                    {
                        return Err("invalid tensor graph operands".into());
                    }
                }
                if program.output >= specs.len() + program.nodes.len() {
                    return Err("invalid tensor graph result".into());
                }
                let symbolic = specs.iter().any(Ty::is_symbolic_spec);
                if symbolic && program.input_names.len() != specs.len() {
                    return Err("missing symbolic graph input names".into());
                }
                Ok(graph(
                    if mixed {
                        "Fp16Graph"
                    } else if symbolic {
                        "SymbolicGraph"
                    } else {
                        "TensorGraph"
                    },
                    signature,
                ))
            }
            (Self::Register, [Ty::String, g]) if g.graph_inputs(false).is_some() => Ok(g.clone()),
            (Self::ShardRows, [g, Ty::I64]) if g.graph_inputs(false).is_some() => Ok(g.clone()),
            (Self::ShardK, [g, Ty::I64, Ty::I64]) if g.graph_inputs(false).is_some() => {
                Ok(g.clone())
            }
            (Self::WithRowShard, [g, Ty::I64, local])
                if g.graph_inputs(false).is_some() && g == local =>
            {
                Ok(g.clone())
            }
            (Self::Vjp(_) | Self::Jvp, [g, Ty::I64])
                if let Some(inputs) = g.graph_inputs(false) =>
            {
                let mut args = inputs.to_vec();
                let extra = if matches!(self, Self::Vjp(true)) {
                    2
                } else {
                    1
                };
                args.resize(
                    args.len() + extra,
                    TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))?,
                );
                Ok(graph("TensorGraph", args))
            }
            (Self::WithVjp(_) | Self::WithJvp, [g, Ty::I64, rule])
                if let Some(inputs) = g.graph_inputs(false) =>
            {
                let n = inputs.len()
                    + if matches!(self, Self::WithVjp(true)) {
                        2
                    } else {
                        1
                    };
                if rule.graph_inputs(false).is_none_or(|args| args.len() != n) {
                    return Err(format!("custom derivative expects a graph with {n} inputs"));
                }
                Ok(g.clone())
            }
            (Self::Implementation, [g, Ty::String, other]) if g.graph_inputs(false).is_some() => {
                if g != other {
                    return Err(
                        "implementation must be a graph with the same input signature".into(),
                    );
                }
                Ok(g.clone())
            }
            (Self::Output, [g]) if g.graph_inputs(false).is_some() => {
                let kind = if g.is_symbolic_graph() {
                    TensorKind::Symbolic
                } else {
                    TensorKind::Spec
                };
                kind.ty(Ty::RustNumber(RustNumber::F32))
            }
            (Self::StableHlo, [g]) if g.graph_inputs(false).is_some() => Ok(Ty::String),
            (Self::Explain, [f]) if f.graph_inputs(true).is_some() => Ok(Ty::String),
            (Self::Jit(_) | Self::JitPartition(_), [g]) if let Some(args) = g.graph_inputs(false) => Ok(graph(
                if g.is_fp16_graph() {
                    "Fp16Executable"
                } else if g.is_symbolic_graph() {
                    "SymbolicExecutable"
                } else {
                    "TensorExecutable"
                },
                args.to_vec(),
            )),
            (Self::Execute, [f, args @ ..]) if let Some(expected) = f.graph_inputs(true) => {
                if args != expected {
                    return Err(format!(
                        "compiled tensor graph expects {expected:?}, received {args:?}"
                    ));
                }
                TensorKind::Value.ty(Ty::RustNumber(RustNumber::F32))
            }
            (Self::New(t), [data]) if let Some((TensorKind::Value, src)) = data.tensor_parts() => {
                let f32 = Ty::RustNumber(RustNumber::F32);
                if (src == &f32 && t.float16().is_some()) || (src.float16().is_some() && t == &f32)
                {
                    return TensorKind::Value.ty(t.clone());
                }
                Err(format!(
                    "unsupported tensor conversion from {src:?} to {t:?}, use f32 between storage formats"
                ))
            }
            (Self::New(t), [data, rest @ ..])
                if rest.is_empty() || rest.len() == 1 && shape(&rest[0]) =>
            {
                let (item, dims) = data.tensor_input();
                if !rest.is_empty() && dims.len() > 1 {
                    return Err("shape requires flat tensor data".into());
                }
                let float = |ty: &Ty| matches!(ty, Ty::F64 | Ty::RustNumber(RustNumber::F32));
                if !item.tensor_element()
                    || float(&item) && !float(t) && t.float16().is_none()
                    || item.float16().is_some() && &item != t
                {
                    return Err(format!(
                        "unsupported tensor conversion from {item:?} to {t:?}"
                    ));
                }
                TensorKind::Value.ty(t.clone())
            }
            (Self::ShapeAxis, [s, Ty::I64]) if s.is_symbolic_shape() => {
                Ok(storage_type("TensorDimension"))
            }
            (Self::DataDim, [Ty::I64]) => Ok(storage_type("TensorDimension")),
            (Self::Spec(t), [s]) if s.is_symbolic_shape() => TensorKind::Symbolic.ty(t.clone()),
            (Self::SymbolicSpec(t), axes)
                if axes.iter().any(|a| *a == Ty::String || a.is_dimension())
                    && axes.iter().all(|a| {
                        a.is_dimension() || matches!(a, Ty::String | Ty::I64 | Ty::Usize)
                    }) =>
            {
                TensorKind::Symbolic.ty(t.clone())
            }
            (Self::Spec(t), [s]) if shape(s) => TensorKind::Spec.ty(t.clone()),
            (Self::Fill(t, _), [s]) if shape(s) => TensorKind::Value.ty(t.clone()),
            (_, [x]) if let Some((kind, item)) = x.tensor_parts() => match self {
                Self::ToDevice(_) | Self::ToCpu if kind == TensorKind::Value => Ok(x.clone()),
                Self::ToCpuAsync | Self::ItemAsync if kind == TensorKind::Value => {
                    let (producer, result) = if matches!(self, Self::ItemAsync) {
                        ("airr_tensor_item", item)
                    } else {
                        ("airr_tensor_to_cpu", x)
                    };
                    Ok(Ty::future(
                        producer.into(),
                        result.clone(),
                        Default::default(),
                        false,
                    ))
                }
                Self::Clone => Ok(x.clone()),
                Self::Signature if kind == TensorKind::Value => TensorKind::Spec.ty(item.clone()),
                Self::Shape if kind == TensorKind::Symbolic => Ok(storage_type("SymbolicShape")),
                Self::Numel | Self::Strides if kind == TensorKind::Symbolic => {
                    Err("numel and strides require concrete dimensions".into())
                }
                Self::Shape | Self::Strides => Ok(Ty::Vector(Element::I64)),
                Self::Ndim | Self::Numel => Ok(Ty::I64),
                Self::Dtype => Ok(Ty::Type),
                Self::Device if matches!(kind, TensorKind::Value | TensorKind::View) => {
                    Ok(Ty::String)
                }
                Self::AsVector if kind == TensorKind::Value => Ty::vector_of(item)
                    .ok_or_else(|| format!("unsupported vector element {item:?}")),
                _ => Err(format!("{self:?} does not accept {x:?}")),
            },
            _ => Err(format!("{self:?} does not accept {inputs:?}")),
        }
    }
}
