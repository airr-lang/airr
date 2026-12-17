//! Compile verified CUDA Tile IR and submit vector, matrix and staged
//! reduction kernels with explicit device ownership and stream selection.
use super::{Error, Graph, Node, NumericRule, Tensor, TensorSpec, TileMatrix, cache, cuda, tool};
use std::{env, fmt::Write, path::PathBuf};

fn failure(message: impl std::fmt::Display) -> Error {
    Error::Backend(format!("CUDA Tile: {message}"))
}

impl Graph {
    fn tile_grid(&self, width: usize) -> Result<(i32, u32), Error> {
        if !width.is_power_of_two() || width > i32::MAX as usize {
            return Err(Error::Shape(
                "tile width must be a power of two fitting i32".into(),
            ));
        }
        let shape = self.output().shape();
        if shape.len() != 1
            || self
                .specs()
                .iter()
                .any(|s| s.shape() != shape || s.strides() != [1])
        {
            return Err(Error::Shape(
                "CUDA Tile expects equal length contiguous rank-one inputs".into(),
            ));
        }
        for node in self.nodes() {
            if node.op.numeric != NumericRule::Add {
                return Err(failure(format!(
                    "{}: expected pointwise addition",
                    node.location
                )));
            }
        }
        // i32 length plus a power-of-two width guarantees even the last
        // padded lane has a nonnegative index <= i32::MAX. CUDA offsets
        // count elements. TensorSpec has already checked the byte capacity.
        let n =
            i32::try_from(self.output().numel()).map_err(|_| Error::Overflow("Tile i32 length"))?;
        Ok((n, (n as u32).div_ceil(width as u32)))
    }

    pub fn tile_mlir(&self, width: usize) -> Result<String, Error> {
        self.tile_grid(width)?;
        let ptr = format!("tile<{width}xptr<f32>>");
        let int = format!("tile<{width}xi32>");
        let mask = format!("tile<{width}xi1>");
        let val = format!("tile<{width}xf32>");
        let mut text = String::from("cuda_tile.module @kernels {\n  entry @airr_tile(");
        for i in 0..=self.inputs {
            write!(text, "%p{i}: !cuda_tile.tile<ptr<f32>>, ").unwrap();
        }
        writeln!(
            text,
            "%n: !cuda_tile.tile<i32>) {{
    %block, %by, %bz = get_tile_block_id : tile<i32>
    %width = constant <i32: {width}> : tile<i32>
    %base = muli %block, %width : tile<i32>
    %start = reshape %base : tile<i32> -> tile<1xi32>
    %s = broadcast %start : tile<1xi32> -> {int}
    %lane = iota : {int}
    %i = addi %s, %lane : {int}
    %nr = reshape %n : tile<i32> -> tile<1xi32>
    %bound = broadcast %nr : tile<1xi32> -> {int}
    %mask = cmpi less_than %i, %bound, signed : {int} -> {mask}
    %zero = constant <i32: 0> : {int}
    %safe = select %mask, %i, %zero : {mask}, {int}
    %pad = constant <f32: 0.0> : {val}
    %t0 = make_token : token"
        )
        .unwrap();
        // Substitute a valid offset BEFORE pointer formation. The same
        // mask still guards all memory operations, including the final store.
        for i in 0..=self.inputs {
            writeln!(
                text,
                "    %r{i} = reshape %p{i} : tile<ptr<f32>> -> tile<1xptr<f32>>
    %b{i} = broadcast %r{i} : tile<1xptr<f32>> -> {ptr}
    %a{i} = offset %b{i}, %safe : {ptr}, {int} -> {ptr}"
            )
            .unwrap();
            if i < self.inputs {
                writeln!(text, "    %v{i}, %t{} = load_ptr_tko weak %a{i}, %mask, %pad token=%t{i} : {ptr}, {mask}, {val} -> {val}, token", i+1).unwrap();
            }
        }
        for (i, node) in self.nodes().iter().enumerate() {
            let [a, b] = node.inputs else {
                return Err(failure("invalid addition arity"));
            };
            writeln!(
                text,
                "    %v{} = addf %v{a}, %v{b} rounding<nearest_even> : {val}",
                self.inputs + i
            )
            .unwrap();
        }
        let out = self.inputs;
        writeln!(text, "    %done = store_ptr_tko weak %a{out}, %v{}, %mask token=%t{out} : {ptr}, {val}, {mask} -> token
    return
  }}
}}", self.result).unwrap();
        Ok(text)
    }
}

/// Keep the ABI and static width with the verified device image. The
/// element count is supplied separately and can change between launches.
pub(super) struct TileImage {
    pub sources: std::rc::Rc<[&'static str]>,
    pub bytes: cache::Image,
    pub width: u32,
    pub inputs: usize,
}

impl Graph {
    fn compile_tile(&self, width: usize) -> Result<TileImage, Error> {
        Ok(TileImage {
            sources: self.nodes().iter().map(|n| n.location).collect(),
            bytes: compile(&self.tile_mlir(width)?)?,
            width: width as u32,
            inputs: self.inputs,
        })
    }
}

pub(super) fn compile(mlir: &str) -> Result<cache::Image, Error> {
    let dir = env::var_os("AIRR_CUDA_TILE_BIN")
        .map(PathBuf::from)
        .or_else(|| {
            env::var_os("AIRR_TENSOR_IR_BUILD")
                .map(|p| PathBuf::from(p).join("_deps/tensor_ir_cuda_tile-build/bin"))
        })
        .unwrap_or_default();
    let opt = dir.join("cuda-tile-opt");
    let translate = dir.join("cuda-tile-translate");
    let writer = env::var_os("AIRR_CUTILE_WRITER").map(PathBuf::from);
    let kind = env::var("AIRR_CUTILE_IMAGE").unwrap_or_else(|_| "cubin".into());
    let mut tools = vec![opt.clone(), translate.clone()];
    tools.extend(writer.iter().cloned());
    if kind == "cubin" {
        tools.push("tileiras".into());
    }
    cache::image("tile-sm_121", &kind, &tools, mlir, || {
        build(mlir, &opt, &translate, writer, &kind)
    })
}

fn build(
    mlir: &str,
    opt: &std::path::Path,
    translate: &std::path::Path,
    writer: Option<PathBuf>,
    kind: &str,
) -> Result<Vec<u8>, Error> {
    let verify = |text: &[u8]| {
        tool(
            opt,
            &["--no-implicit-module", "--mlir-print-op-generic"],
            text,
        )
        .map(|r| r.stdout)
        .map_err(failure)
    };
    let checked = verify(mlir.as_bytes())?;
    let encoded = if let Some(path) = writer {
        if !path.is_absolute() {
            return Err(failure("AIRR_CUTILE_WRITER requires an absolute path"));
        }
        tool(path, &[], &checked)
    } else {
        tool(
            translate,
            &[
                "--mlir-to-cudatilebc",
                "--bytecode-version=13.4",
                "--no-implicit-module",
            ],
            &checked,
        )
    }
    .map_err(failure)?
    .stdout;
    if !encoded.starts_with(b"\x7fTileIR\x00\x0d\x04") {
        return Err(failure("expected CUDA Tile bytecode version 13.4"));
    }
    // Normalize names with the same MLIR printer on both sides. A writer
    // must preserve the entire checked signature, masks, tokens and rounding.
    let decoded = tool(
        translate,
        &["--cudatilebc-to-mlir", "--no-implicit-module"],
        &encoded,
    )
    .map_err(failure)?;
    if verify(&decoded.stdout)? != checked {
        return Err(failure(
            "bytecode round trip changed the checked CUDA Tile IR",
        ));
    }
    cache::dump_ir("cuda_tile", &decoded.stdout)?;
    match kind {
        "tilebc" => Ok(encoded),
        "cubin" => {
            let image = tool(
                "tileiras",
                &["--gpu-name=sm_121", "-o", "/dev/stdout", "/dev/stdin"],
                &encoded,
            )
            .map_err(failure)?
            .stdout;
            if !image.starts_with(b"\x7fELF") {
                return Err(failure("tileiras did not produce a CUBIN"));
            }
            cache::dump_artifact("cuda_tile.cubin", &image)?;
            Ok(image)
        }
        _ => Err(failure("AIRR_CUTILE_IMAGE must be cubin or tilebc")),
    }
}

fn image_mode(bytes: &[u8]) -> &'static str {
    if bytes.starts_with(b"\x7fTileIR") {
        "Tile 13.4 driver JIT (requires a compatible driver, use AIRR_CUTILE_IMAGE=cubin for tileiras)"
    } else {
        "sm_121 CUBIN"
    }
}

pub fn launch_tile(
    inputs: &[&Tensor<f32>],
    nodes: &[Node],
    result: usize,
    width: usize,
    ordinal: i32,
) -> Result<Tensor<f32>, Error> {
    launch_tile_on(inputs, nodes, result, width, ordinal, None)
}

pub fn launch_tile_on(
    inputs: &[&Tensor<f32>],
    nodes: &[Node],
    result: usize,
    width: usize,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<f32>, Error> {
    let (ordinal, resident) = cuda::placement(inputs, None, ordinal, selected)?;
    let specs: Vec<_> = inputs.iter().map(|x| x.spec()).collect();
    let graph = Graph::new(&specs, nodes, result)?;
    let (n, blocks) = graph.tile_grid(width)?;
    if blocks == 0 {
        return Ok(inputs[0].clone());
    }
    let image = graph.compile_tile(width)?;
    let device = cuda::Device::open(ordinal).map_err(|e| e.cuda_detail("CUDA Tile".into()))?;
    if device.capability != (12, 1) {
        return Err(failure(format!("cuda:{ordinal} requires compute 12.1")));
    }
    let current = device.enter()?;
    let stream = current.stream(selected)?;
    let buffers = inputs
        .iter()
        .map(|x| stream.bind(x))
        .collect::<Result<Vec<_>, _>>()?;
    let mut dest = stream.output(graph.output())?;
    stream
        .launch_tile(&image, blocks, n, &buffers, &mut dest)
        .map_err(|e| {
            let mode = image_mode(&image.bytes);
            e.cuda_detail(format!(
                "CUDA Tile: cuda:{ordinal} {mode}, grid={blocks}, n={n}"
            ))
        })?;
    dest.publish(graph.output(), resident)
}

pub fn launch_tile_matrix(
    input: &Tensor<f32>,
    initial: Option<&Tensor<f32>>,
    plan: TileMatrix,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<f32>, Error> {
    launch_tile_pointwise(
        TileBuffers {
            inputs: &[input],
            initial,
            indices: &[],
        },
        &[plan],
        super::TileExpr::default(),
        TileScalars::default(),
        ordinal,
        selected,
    )
}

#[doc(hidden)]
pub struct TileBuffers<'a> {
    pub inputs: &'a [&'a Tensor<f32>],
    pub indices: &'a [&'a Tensor<i64>],
    pub initial: Option<&'a Tensor<f32>>,
}

#[doc(hidden)]
#[derive(Clone, Copy, Default)]
pub struct TileScalars {
    pub rng_key: Option<i64>,
    pub limit: Option<i64>,
}

impl TileScalars {
    fn check(self, expr: super::TileExpr<'_>) -> Result<(), Error> {
        if expr.needs_limit() != self.limit.is_some() {
            return Err(Error::Shape("Tile scalar binding mismatch".into()));
        }
        if self.limit.is_some_and(|n| n.unsigned_abs() > 1 << 24) {
            return Err(Error::Shape(
                "Tile parameter outside exact f32 integer range".into(),
            ));
        }
        if expr.needs_key() != self.rng_key.is_some() {
            return Err(Error::Shape("Tile random key binding mismatch".into()));
        }
        Ok(())
    }
}

#[doc(hidden)]
pub fn launch_tile_dense(
    inputs: &[&Tensor<f32>],
    block: [usize; 2],
    expr: super::TileExpr<'_>,
    scalars: TileScalars,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<f32>, Error> {
    scalars.check(expr)?;
    let Some(first) = inputs.first() else {
        return Err(Error::Shape("dynamic Tile requires an input".into()));
    };
    let &[rows, cols] = first.shape() else {
        return Err(Error::Shape(
            "dynamic Tile requires rank-two matrices".into(),
        ));
    };
    if inputs.iter().any(|t| t.shape() != first.shape()) {
        return Err(Error::Shape(
            "dynamic Tile requires identical input shapes".into(),
        ));
    }
    let shape = [rows, cols];
    let plan = TileMatrix {
        shape: shape.map(|n| n as usize),
        block,
        input_stride: cols as usize,
        output_stride: cols as usize,
        input_offset: 0,
        output_offset: 0,
        input: super::TileMapping::Matrix,
    };
    let bounds = plan.bounds()?;
    let mlir = expr.dense_mlir(inputs.len(), block)?;
    for node in expr.nodes {
        if let super::TileMath::Coord(axis) = node.op
            && shape[axis] > 1 << 24
        {
            return Err(Error::Shape(
                "tile.coord requires an axis of at most 2^24 elements".into(),
            ));
        }
    }
    let (ordinal, resident) = cuda::placement(inputs, None, ordinal, selected)?;
    let spec = TensorSpec::new(&shape)?;
    if bounds.output_elements == 0 {
        let empty = spec.filled(0.)?;
        return if resident {
            empty.to_device(ordinal)
        } else {
            Ok(empty)
        };
    }
    launch_matrix_stages(
        TileBuffers {
            inputs,
            indices: &[],
            initial: None,
        },
        ordinal,
        resident,
        selected,
        &[MatrixStage {
            scan: None,
            grid: bounds.grid,
            scalars,
            shape: Some(shape),
            image: compile(&mlir)?,
            spec,
        }],
    )
}

#[doc(hidden)]
pub fn launch_tile_pointwise(
    buffers: TileBuffers<'_>,
    views: &[TileMatrix],
    expr: super::TileExpr<'_>,
    scalars: TileScalars,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<f32>, Error> {
    let TileBuffers {
        inputs,
        indices,
        initial,
    } = buffers;
    scalars.check(expr)?;
    if inputs.len() != views.len() || views.is_empty() {
        return Err(Error::Shape("Tile input/view count mismatch".into()));
    }
    let mut bindings = cuda::Bindings::new(selected)?;
    for input in inputs.iter().copied().chain(initial) {
        bindings.check(input)?;
    }
    let mut vectors = indices.iter();
    for view in views {
        for axis in view.index_axes() {
            let index = vectors
                .next()
                .ok_or_else(|| Error::Shape("missing Tile index vector".into()))?;
            bindings.check(index)?;
            if index.shape() != [view.index_length(axis) as i64] {
                if matches!(view.input, super::TileMapping::ScatterSum(..)) {
                    return Err(Error::Shape(
                        "Tile index vector length must match scatter source axis".into(),
                    ));
                }
                return Err(Error::Shape(
                    "Tile index vector length must match output axis".into(),
                ));
            }
        }
    }
    if vectors.next().is_some() {
        return Err(Error::Shape("extra Tile index vector".into()));
    }
    let (ordinal, resident) = cuda::launch_device(inputs[0].device(), ordinal, selected)?;
    for (input, view) in inputs.iter().zip(views) {
        let source = view.input_shape();
        let bounds = view.bounds()?;
        if let super::TileMapping::Vector(axis) = view.input {
            if input.shape() != [view.shape[axis] as i64] {
                return Err(Error::Shape(
                    "Tile broadcast vector length must match output axis".into(),
                ));
            }
            continue;
        }
        if input.numel() < bounds.input_elements
            || (view.input_offset == 0
                && view.input_stride == source[1]
                && input.shape() != source.map(|n| n as i64))
        {
            return Err(Error::Shape("Tile input shape or capacity mismatch".into()));
        }
    }
    let mlir = TileMatrix::pointwise(views, expr)?;
    let plan = views[0];
    let bounds = plan.bounds()?;
    let spec = if let Some(old) = initial {
        if old.numel() < bounds.output_elements {
            return Err(Error::Shape("short Tile initial output".into()));
        }
        old.spec().clone()
    } else {
        if plan.output_stride != plan.shape[1] || plan.output_offset != 0 {
            return Err(Error::Shape(
                "pitched Tile output requires initial storage".into(),
            ));
        }
        TensorSpec::new(&plan.shape.map(|n| n as i64))?
    };
    if bounds.output_elements == 0 {
        let empty = match initial {
            Some(old) => old.clone(),
            None => spec.filled(0.)?,
        };
        return if resident {
            empty.to_device(ordinal)
        } else {
            Ok(empty)
        };
    }
    launch_matrix_stages(
        buffers,
        ordinal,
        resident,
        selected,
        &[MatrixStage {
            scan: None,
            grid: bounds.grid,
            shape: None,
            scalars,
            image: compile(&mlir)?,
            spec,
        }],
    )
}

pub fn launch_tile_reduction(
    input: &Tensor<f32>,
    plan: super::TileReduction,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<f32>, Error> {
    let grid = plan.grid()?;
    let (ordinal, resident) = cuda::placement(&[input], None, ordinal, selected)?;
    if input.shape() != plan.shape.map(|v| v as i64) {
        return Err(Error::Shape("Tile reduction input shape mismatch".into()));
    }
    let spec = TensorSpec::new(&[plan.shape[1 - plan.axis] as i64])?;
    if grid[0] == 0 || plan.shape[plan.axis] == 0 {
        let empty = spec.filled(0.)?;
        return if resident {
            empty.to_device(ordinal)
        } else {
            Ok(empty)
        };
    }
    let mut stages = Vec::new();
    thread_local! {
        static PLANS: cache::Cache<super::TileReduction, Vec<super::ReductionStage>> =
            const { cache::Cache::new() };
    }
    let verified = PLANS.with(|plans| plans.get(plan, || plan.stages()))?;
    for &stage in verified.iter() {
        let output = if stage.parts == 1 {
            spec.clone()
        } else {
            TensorSpec::new(&[spec.shape()[0], stage.parts as i64])?
        };
        stages.push(MatrixStage {
            scan: None,
            grid: stage.grid,
            shape: None,
            scalars: TileScalars::default(),
            image: compile(&stage.mlir())?,
            spec: output,
        });
    }
    launch_matrix_stages(
        TileBuffers {
            inputs: &[input],
            initial: None,
            indices: &[],
        },
        ordinal,
        resident,
        selected,
        &stages,
    )
}

#[doc(hidden)]
pub fn launch_tile_scan(
    input: &Tensor<f32>,
    plan: super::TileScan,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<f32>, Error> {
    let levels = plan.levels(input.shape())?;
    let (ordinal, resident) = cuda::placement(&[input], None, ordinal, selected)?;
    let Some(first) = levels.first() else {
        let empty = TensorSpec::new(input.shape())?.filled(0.)?;
        return if resident {
            empty.to_device(ordinal)
        } else {
            Ok(empty)
        };
    };
    let [local, collect, distribute] = plan.mlir()?;
    let stage = |level: &super::ScanLevel, image, scan| -> Result<_, Error> {
        Ok(MatrixStage {
            scan,
            grid: level.grid,
            shape: Some(level.shape),
            scalars: TileScalars::default(),
            image,
            spec: TensorSpec::new(&level.shape)?,
        })
    };
    let mut stages = vec![stage(first, compile(&local)?, None)?];
    if levels.len() > 1 {
        let up = compile(&collect)?;
        let down = compile(&distribute)?;
        for pair in levels.windows(2) {
            stages.push(stage(
                &pair[1],
                up.clone(),
                Some(ScanEdge::Collect(pair[0].shape[plan.axis])),
            )?);
        }
        for pair in levels.windows(2).rev() {
            stages.push(stage(
                &pair[0],
                down.clone(),
                Some(ScanEdge::Distribute(pair[1].shape[plan.axis])),
            )?);
        }
    }
    launch_matrix_stages(
        TileBuffers {
            inputs: &[input],
            indices: &[],
            initial: None,
        },
        ordinal,
        resident,
        selected,
        &stages,
    )
}

// A collect retains its child's partials until the matching distribute.
// The extra ABI argument gives the adjacent level's length on the scan axis.
enum ScanEdge {
    Collect(i64),
    Distribute(i64),
}

struct MatrixStage {
    scan: Option<ScanEdge>,
    shape: Option<[i64; 2]>,
    scalars: TileScalars,
    grid: [u32; 3],
    image: cache::Image,
    spec: TensorSpec<f32>,
}

fn launch_matrix_stages(
    TileBuffers {
        inputs,
        indices,
        initial,
    }: TileBuffers<'_>,
    ordinal: i32,
    resident: bool,
    selected: Option<&cuda::CudaStream>,
    stages: &[MatrixStage],
) -> Result<Tensor<f32>, Error> {
    let device = cuda::Device::open(ordinal).map_err(|e| e.cuda_detail("CUDA Tile".into()))?;
    if device.capability != (12, 1) {
        return Err(failure(format!("cuda:{ordinal} requires compute 12.1")));
    }
    let current = device.enter()?;
    let stream = current.stream(selected)?;
    // Prepare the entire chain before the first upload or kernel. In
    // particular, a later module load must not fail after partial execution.
    let mut pending = Vec::with_capacity(stages.len());
    for stage in stages {
        let module = stream
            .load_kernel(&stage.image, c"airr_tile")
            .map_err(|e| {
                e.cuda_detail(format!(
                    "CUDA Tile: cuda:{ordinal} {}, grid={:?}",
                    image_mode(&stage.image),
                    stage.grid
                ))
            })?;
        pending.push((module, stream.output(&stage.spec)?));
    }
    let mut src = inputs
        .iter()
        .map(|x| stream.bind(x))
        .chain(indices.iter().map(|x| stream.bind(x)))
        .collect::<Result<Vec<_>, _>>()?;
    let mut tails = Vec::new();
    if let Some(old) = initial {
        tails.push((0, stream.bind(old)?, 0));
    }
    let mut partials = Vec::new();
    for (stage, (module, mut dst)) in stages.iter().zip(pending) {
        let neighbor = match stage.scan {
            Some(ScanEdge::Collect(n)) => {
                partials.push(src[0].clone());
                Some(n)
            }
            Some(ScanEdge::Distribute(n)) => {
                src.insert(0, partials.pop().expect("paired Tile scan levels"));
                Some(n)
            }
            None => None,
        };
        let mut slots = src
            .iter()
            .map(|v| cuda::KernelArg::Pointer(v.address()))
            .collect::<Vec<_>>();
        slots.push(cuda::KernelArg::Pointer(dst.address()));
        for value in [stage.scalars.rng_key, stage.scalars.limit]
            .into_iter()
            .flatten()
            .chain(stage.shape.into_iter().flatten())
            .chain(neighbor)
        {
            slots.push(cuda::KernelArg::I64(value));
        }
        // SAFETY: Each image takes the validated f32 inputs, then dense
        // i64 index vectors in read and axis order, a fresh destination,
        // then the optional i64 random key and limit in signature order.
        // Dynamic images append validated row and column counts. Each
        // scan edge also passes the adjacent length. A distribute reads
        // its own partials first, then its parent's completed scan.
        // Reduction stages read only the prior dense output.
        // Submission retains every allocation until completion.
        unsafe {
            stream.launch(cuda::KernelLaunch {
                sources: Default::default(),
                module,
                blocks: stage.grid,
                threads: [1, 1, 1],
                shared_bytes: 0,
                inputs: &src,
                outputs: std::slice::from_mut(&mut dst),
                slots: &mut slots,
                tails: &tails,
            })?;
        }
        tails.clear();
        src.clear();
        src.push(dst);
    }
    src.pop()
        .expect("nonempty Tile plan")
        .publish(&stages.last().expect("nonempty Tile plan").spec, resident)
}

#[doc(hidden)]
pub fn launch_tile_vector<T: super::Element, O: super::Element>(
    ids: &Tensor<T>,
    plan: super::TileVector,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<O>, Error> {
    if plan.types() != (T::DTYPE, O::DTYPE) {
        return Err(Error::Shape("Tile vector element type mismatch".into()));
    }
    let grid = plan.grid(ids.shape())?;
    let (ordinal, resident) = cuda::placement(&[ids], None, ordinal, selected)?;
    let (len, fill) = match plan {
        super::TileVector::Histogram { bins, .. } => (bins, Some(0)),
        super::TileVector::LastIndex { bins, .. } => (bins, Some(0xff)),
        super::TileVector::Indices { .. } => (ids.shape()[0], None),
    };
    let spec = TensorSpec::new(&[len])?;
    if grid[0] == 0 {
        let value = if matches!(plan, super::TileVector::LastIndex { .. }) {
            O::default().subtract_scalar(1)?
        } else {
            O::default()
        };
        let empty = spec.filled(value)?;
        return if resident {
            empty.to_device(ordinal)
        } else {
            Ok(empty)
        };
    }
    let image = compile(&plan.mlir()?)?;
    let device = cuda::Device::open(ordinal).map_err(|e| e.cuda_detail("CUDA Tile".into()))?;
    if device.capability != (12, 1) {
        return Err(failure(format!("cuda:{ordinal} requires compute 12.1")));
    }
    let current = device.enter()?;
    let stream = current.stream(selected)?;
    let module = stream.load_kernel(&image, c"airr_tile")?;
    let input = stream.bind(ids)?;
    let mut dst = stream.output(&spec)?;
    let mut slots = [
        cuda::KernelArg::Pointer(input.address()),
        cuda::KernelArg::Pointer(dst.address()),
        cuda::KernelArg::I64(ids.shape()[0]),
        cuda::KernelArg::I64(len),
    ];
    let launch = cuda::KernelLaunch {
        sources: Default::default(),
        module,
        blocks: grid,
        threads: [1, 1, 1],
        shared_bytes: 0,
        inputs: &[input],
        outputs: std::slice::from_mut(&mut dst),
        slots: &mut slots[..if fill.is_some() { 4 } else { 3 }],
        tails: &[],
    };
    // SAFETY: Sealed element types match (T*, O*, i64) and only the
    // two atomic kernels receive a fourth i64, the checked bin count.
    // grid checked both byte ranges. Atomic destinations start
    // at f32 zero or i64 -1. Conversion writes every output element.
    unsafe {
        if let Some(byte) = fill {
            stream.launch_filled(launch, byte)?;
        } else {
            stream.launch(launch)?;
        }
    }
    dst.publish(&spec, resident)
}

pub fn launch_tile_product<T: super::Element, O: super::Element>(
    a: &Tensor<T>,
    b: &Tensor<T>,
    bias: &Tensor<f32>,
    plan: super::TileProduct<'_>,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<O>, Error> {
    launch_product(a, b, bias, ProductGroups::Fixed, plan, ordinal, selected)
}

#[doc(hidden)]
pub fn launch_tile_grouped<T: super::Element, O: super::Element>(
    a: &Tensor<T>,
    b: &Tensor<T>,
    bias: &Tensor<f32>,
    groups: &Tensor<i64>,
    plan: super::TileProduct<'_>,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<O>, Error> {
    launch_product(
        a,
        b,
        bias,
        ProductGroups::Host(groups),
        plan,
        ordinal,
        selected,
    )
}

#[doc(hidden)]
pub fn launch_tile_counted<T: super::Element, O: super::Element>(
    a: &Tensor<T>,
    b: &Tensor<T>,
    bias: &Tensor<f32>,
    counts: &Tensor<f32>,
    plan: super::TileProduct<'_>,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<O>, Error> {
    launch_product(
        a,
        b,
        bias,
        ProductGroups::Counts(counts),
        plan,
        ordinal,
        selected,
    )
}

#[derive(Clone, Copy)]
enum ProductGroups<'a> {
    Fixed,
    Host(&'a Tensor<i64>),
    Counts(&'a Tensor<f32>),
}

fn launch_product<T: super::Element, O: super::Element>(
    a: &Tensor<T>,
    b: &Tensor<T>,
    bias: &Tensor<f32>,
    groups: ProductGroups<'_>,
    plan: super::TileProduct<'_>,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
) -> Result<Tensor<O>, Error> {
    let (grid, descriptors, ir) = match groups {
        ProductGroups::Fixed => {
            let grid = plan.grid()?;
            plan.check_shapes(a.shape(), b.shape(), bias.shape())?;
            (grid, None, plan.mlir(T::DTYPE, O::DTYPE)?)
        }
        ProductGroups::Host(table) => {
            let (grid, data) = plan.bind_groups(table, a.shape(), b.shape(), bias.shape())?;
            (
                grid,
                Some(data),
                plan.runtime_group_mlir(T::DTYPE, O::DTYPE)?,
            )
        }
        ProductGroups::Counts(counts) => {
            let grid = plan.count_grid(a.shape(), b.shape(), bias.shape(), counts.shape())?;
            (grid, None, plan.counted_mlir(T::DTYPE, O::DTYPE)?)
        }
    };
    let mut bindings = cuda::Bindings::new(selected)?;
    bindings.check(a)?;
    bindings.check(b)?;
    bindings.check(bias)?;
    if let ProductGroups::Counts(counts) = groups {
        bindings.check(counts)?;
    }
    let (ordinal, resident) = cuda::launch_device(a.device(), ordinal, selected)?;
    let spec = TensorSpec::<O>::new(bias.shape())?;
    if spec.numel() == 0 {
        let empty = spec.filled(O::default())?;
        return if resident {
            empty.to_device(ordinal)
        } else {
            Ok(empty)
        };
    }
    let image = compile(&ir)?;
    let device = cuda::Device::open(ordinal).map_err(|e| e.cuda_detail("CUDA Tile".into()))?;
    if device.capability != (12, 1) {
        return Err(failure(format!("cuda:{ordinal} requires compute 12.1")));
    }
    let current = device.enter()?;
    let stream = current.stream(selected)?;
    let mut inputs = vec![stream.bind(a)?, stream.bind(b)?, stream.bind(bias)?];
    if let Some(data) = descriptors {
        inputs.push(stream.upload(&data)?);
    }
    let mut dest = stream.output(&spec)?;
    let module = stream.load_kernel(&image, c"airr_tile").map_err(|e| {
        e.cuda_detail(format!(
            "CUDA Tile: cuda:{ordinal} {}, grid={grid:?}",
            image_mode(&image)
        ))
    })?;
    if let ProductGroups::Counts(counts) = groups {
        let prefix = compile(&super::TileProduct::count_prefix_mlir())?;
        let source = stream.bind(counts)?;
        let n = counts.shape()[0];
        let mut ends = stream.output(&TensorSpec::<i64>::new(&[n + 1])?)?;
        let mut args = [
            cuda::KernelArg::Pointer(source.address()),
            cuda::KernelArg::Pointer(ends.address()),
            cuda::KernelArg::I64(n),
            cuda::KernelArg::I64(a.shape()[0]),
            cuda::KernelArg::I64((n as usize).div_ceil(super::TileProduct::COUNT_WIDTH) as i64),
        ];
        // SAFETY: count_grid checked the vector and row bounds. The single
        // block writes ends[0] and exactly n further i64 values, masking
        // every source and destination lane in the final partial chunk.
        unsafe {
            stream.launch(cuda::KernelLaunch {
                sources: Default::default(),
                module: stream.load_kernel(&prefix, c"airr_tile")?,
                blocks: [1, 1, 1],
                threads: [1, 1, 1],
                shared_bytes: 0,
                inputs: &[source],
                outputs: std::slice::from_mut(&mut ends),
                slots: &mut args,
                tails: &[],
            })?;
        }
        inputs.push(ends);
    }
    let mut slots: Vec<_> = inputs
        .iter()
        .chain([&dest])
        .map(|b| cuda::KernelArg::Pointer(b.address()))
        .collect();
    let counted = matches!(groups, ProductGroups::Counts(_));
    if counted {
        let k = a.shape()[1];
        slots.extend(
            [
                k,
                bias.shape()[1],
                (k as usize).div_ceil(plan.block[2]) as i64,
                i64::from(grid[0]),
            ]
            .map(cuda::KernelArg::I64),
        );
    }
    let launch = cuda::KernelLaunch {
        sources: Default::default(),
        module,
        blocks: grid,
        threads: [1, 1, 1],
        shared_bytes: 0,
        inputs: &inputs,
        outputs: std::slice::from_mut(&mut dest),
        slots: &mut slots,
        tails: &[],
    };
    // SAFETY: Sealed types match the image. A, B and bias are followed by
    // optional checked metadata and a fresh destination. The counted ABI
    // adds K, N, K steps and the positive row stride. Its same-stream
    // prefix bounds every slice by R. Empty K never dereferences A or B.
    unsafe {
        if counted {
            stream.launch_filled(launch, 0)?;
        } else {
            stream.launch(launch)?;
        }
    }
    dest.publish(&spec, resident)
}
