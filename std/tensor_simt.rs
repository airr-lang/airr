//! Checked one- to three-dimensional SIMT kernels. The generated Rust carries NVVM
//! MLIR, keeping LLVM and the CUDA driver out of CPU-only programs.
use super::{Element, Error, SimtOverflow, Tensor, cache, cuda, tool};
use std::rc::Rc;
use std::{env, path::PathBuf};

/// # Safety
/// The compiler must supply an airr_cute entry with one pointer per tensor,
/// matching element types and an injective output map. With this grid and
/// width every access must lie in the corresponding span.
#[doc(hidden)]
pub unsafe fn launch_cute<T: Element, U: Element>(
    inputs: &[&Tensor<T>],
    original: &Tensor<U>,
    spans: &[usize],
    grid: [u32; 2],
    width: u32,
    ordinal: i32,
    selected: Option<&cuda::CudaStream>,
    image: &'static [u8],
) -> Result<Tensor<U>, Error> {
    if spans.len() != inputs.len() + 1 {
        return Err(Error::Shape("CuTe buffer count mismatch".into()));
    }
    let sizes = inputs.iter().map(|t| t.numel()).chain([original.numel()]);
    for (i, (&span, size)) in spans.iter().zip(sizes).enumerate() {
        if size < span {
            return Err(Error::Shape(format!(
                "CuTe buffer {i} requires {span} elements, got {size}"
            )));
        }
    }
    let mut bindings = cuda::Bindings::new(selected)?;
    for input in inputs {
        bindings.check(input)?;
    }
    bindings.check(original)?;
    let (ordinal, resident) = cuda::launch_device(original.device(), ordinal, selected)?;
    let device = cuda::Device::open(ordinal)?;
    if device.capability != (12, 1) {
        return Err(Error::Backend("CuTe kernel requires compute 12.1".into()));
    }
    let current = device.enter()?;
    let stream = current.stream(selected)?;
    let module = stream.load_kernel(&cache::embedded(image)?, c"airr_cute")?;
    let buffers = inputs.iter().map(|t| stream.bind(t)).collect::<Result<Vec<_>, _>>()?;
    let mut out = stream.output(original.spec())?;
    let mut slots: Vec<_> = buffers.iter().chain([&out])
        .map(|b| cuda::KernelArg::Pointer(b.address())).collect();
    // SAFETY: The caller guarantees the ABI and access maps. Dense storage
    // and spans were checked above. A fresh output is seeded with all the
    // original bytes, including padding. The stream retains every buffer.
    unsafe {
        stream.launch(cuda::KernelLaunch {
            sources: Default::default(),
            module,
            blocks: [grid[0], grid[1], 1],
            threads: [width, 1, 1],
            shared_bytes: 0,
            inputs: &buffers,
            outputs: std::slice::from_mut(&mut out),
            slots: &mut slots,
            tails: &[(0, stream.bind(original)?, 0)],
        })
    }?;
    out.publish(original.spec(), resident)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SimtDomain {
    Element,
    Warp,
    Block,
    Local,
}

#[derive(Clone, Copy)]
pub enum SimtArg<'a, T> {
    Read(&'a Tensor<T>),
    View(&'a super::TileView<T>),
    Write(&'a Tensor<T>, SimtDomain),
    I64(i64),
    F32(f32),
}

// Keep T for each buffer until its shape, byte count and tail have been
// checked. Only the ordered CUDA parameter array erases the pointer types.
trait BufferArg {
    fn check_view(
        &self,
        bindings: &mut cuda::Bindings,
        layout: &super::Layout,
    ) -> Result<[i64; 6], Error>;
    fn check(
        &self,
        bindings: &mut cuda::Bindings,
        grid: &Grid,
        extents: &[i64],
        domain: SimtDomain,
    ) -> Result<usize, Error>;
    fn bind(&self, stream: &Rc<cuda::Stream>) -> Result<cuda::Buffer, Error>;
    fn output(&self, stream: &Rc<cuda::Stream>) -> Result<cuda::Buffer, Error>;
    fn bytes(&self) -> usize;
    fn dtype(&self) -> &'static str;
}

impl<T: Element> BufferArg for Tensor<T> {
    fn check_view(
        &self,
        bindings: &mut cuda::Bindings,
        layout: &super::Layout,
    ) -> Result<[i64; 6], Error> {
        bindings.check(self)?;
        layout.validate::<T>(self.bytes(), super::Access::Read)?;
        super::ViewMap::slots::<T>(layout)
    }

    fn check(
        &self,
        bindings: &mut cuda::Bindings,
        grid: &Grid,
        extents: &[i64],
        domain: SimtDomain,
    ) -> Result<usize, Error> {
        let count = grid.prefix(self, extents, domain)?;
        bindings.check(self)?;
        Ok(count * size_of::<T>())
    }

    fn bind(&self, stream: &Rc<cuda::Stream>) -> Result<cuda::Buffer, Error> {
        stream.bind(self)
    }

    fn output(&self, stream: &Rc<cuda::Stream>) -> Result<cuda::Buffer, Error> {
        stream.output(self.spec())
    }

    fn bytes(&self) -> usize {
        self.numel() * size_of::<T>()
    }

    fn dtype(&self) -> &'static str {
        T::DTYPE
    }
}

enum Slot<'a> {
    Read(&'a dyn BufferArg),
    View(&'a dyn BufferArg, &'a super::Layout),
    Write(&'a dyn BufferArg, SimtDomain),
    I64(i64),
    F32(f32),
}

pub struct SimtBinding<'a>(Slot<'a>);

impl<'a, T: Element> From<SimtArg<'a, T>> for SimtBinding<'a> {
    fn from(arg: SimtArg<'a, T>) -> Self {
        Self(match arg {
            SimtArg::Read(x) => Slot::Read(x),
            SimtArg::View(x) => Slot::View(&x.base, x.layout()),
            SimtArg::Write(x, domain) => Slot::Write(x, domain),
            SimtArg::I64(v) => Slot::I64(v),
            SimtArg::F32(v) => Slot::F32(v),
        })
    }
}

pub struct SimtOutput {
    buffer: Option<cuda::Buffer>,
    resident: bool,
    dtype: &'static str,
}

impl SimtOutput {
    pub fn publish<T: Element>(self, original: &Tensor<T>) -> Result<Tensor<T>, Error> {
        if self.dtype != T::DTYPE {
            return Err(Error::Shape("SIMT output dtype mismatch".into()));
        }
        match self.buffer {
            Some(buffer) => buffer.publish(original.spec(), self.resident),
            None => Ok(original.clone()),
        }
    }
}

#[derive(Debug, PartialEq)]
struct Grid {
    blocks: [u32; 3],
    threads: [u32; 3],
    count: usize,
}

fn grid(
    extents: &[i64],
    blocks: &[i64],
    threads: &[i64],
    block_width: usize,
) -> Result<Grid, Error> {
    let rank = blocks.len();
    if !(1..=3).contains(&rank)
        || !(extents.len() == rank || extents.is_empty())
        || threads.len() != rank
    {
        return Err(Error::Shape(
            "SIMT requires matching launch axes and block_dim equal to the specialized block width"
                .into(),
        ));
    }
    let mut grid = Grid {
        blocks: [1; 3],
        threads: [1; 3],
        count: 1,
    };
    let mut physical = 1i64;
    for axis in 0..rank {
        let limit = if axis == 0 { i32::MAX as i64 } else { 65535 };
        let max_threads = if axis == 2 { 64 } else { 1024 };
        if !(0..=limit).contains(&blocks[axis]) || !(1..=max_threads).contains(&threads[axis]) {
            return Err(Error::Shape(format!(
                "SIMT invalid grid_dim or block_dim on axis {axis}"
            )));
        }
        let coverage = blocks[axis] * threads[axis];
        let extent = extents.get(axis).copied().unwrap_or(coverage);
        if !(0..=coverage).contains(&extent) {
            return Err(Error::Shape(format!(
                "SIMT requires 0 <= n <= grid_dim * block_dim on axis {axis}"
            )));
        }
        physical = physical
            .checked_mul(coverage)
            .ok_or(Error::Overflow("SIMT physical grid"))?;
        grid.count = grid
            .count
            .checked_mul(extent as usize)
            .ok_or(Error::Overflow("SIMT element count"))?;
        grid.blocks[axis] = blocks[axis] as u32;
        grid.threads[axis] = threads[axis] as u32;
    }
    let width: u32 = grid.threads.iter().product();
    if width > 1024 {
        return Err(Error::Shape(
            "SIMT block_dim product exceeds 1024 threads".into(),
        ));
    }
    if block_width != 0 && width as usize != block_width {
        return Err(Error::Shape(
            "SIMT block_dim product must equal the specialized block width".into(),
        ));
    }
    Ok(grid)
}

impl Grid {
    // The returned prefix is fully initialized by this launch. For masked
    // local stores start with the entire old value, including untouched lanes.
    fn prefix<T: Element>(
        &self,
        x: &Tensor<T>,
        extents: &[i64],
        domain: SimtDomain,
    ) -> Result<usize, Error> {
        let blocks = self.blocks.iter().map(|&n| n as usize).product::<usize>();
        let threads = self.threads.iter().map(|&n| n as usize).product::<usize>();
        let count = match domain {
            SimtDomain::Element => self.count,
            SimtDomain::Block => blocks,
            SimtDomain::Warp => blocks * threads.div_ceil(32),
            SimtDomain::Local if blocks <= 1 => blocks * threads,
            _ => {
                return Err(Error::Shape("SIMT local writes need one block".into()));
            }
        };
        let flat = x.ndim() == 1 && x.strides() == [1];
        // A 1D element kernel can cover an entire dense matrix in memory
        // order. Prefix launches still require a flat buffer.
        let matrix = domain == SimtDomain::Element
            && (extents.len() >= 2 && x.shape().iter().eq(extents.iter().rev())
                || extents.len() == 1 && x.ndim() == 2 && x.numel() == count);
        if !(flat || matrix) || x.numel() < count {
            return Err(Error::Shape(format!(
                "SIMT requires contiguous buffers with at least n = {count} elements or a dense shape matching the reversed extents"
            )));
        }
        Ok(if domain == SimtDomain::Local {
            0
        } else {
            count
        })
    }
}

/// Fixed arguments of a compiler-checked node with one or two f32 reads, a write and n.
#[derive(Clone, Copy)]
pub struct GraphKernel {
    pub mlir: &'static str,
    pub location: &'static str,
    pub n: i64,
    pub grid: i64,
    pub block: i64,
    pub width: usize,
}

impl GraphKernel {
    pub(super) fn check(&self, x: &Tensor<f32>, mixed: bool) -> Result<(), Error> {
        let grid = grid(&[self.n], &[self.grid], &[self.block], self.width)?;
        if self.width == 0 || grid.count == 0 {
            return Err(Error::Shape(
                "CUDA Graph requires a fixed nonempty launch".into(),
            ));
        }
        // Tile and TensorIR may observe the entire intermediate, including
        // elements outside a SIMT prefix. Never expose an unwritten tail.
        if mixed && grid.count != x.numel() {
            return Err(Error::Shape(
                "mixed CUDA Graph requires full dense SIMT coverage".into(),
            ));
        }
        grid.prefix(x, &[self.n], SimtDomain::Element)?;
        Ok(())
    }
}

pub(super) fn compile(mlir: &str, bin: &str) -> Result<cache::Image, Error> {
    let dir = env::var_os("AIRR_LLVM_BIN")
        .map(PathBuf::from)
        .unwrap_or_else(|| bin.into());
    let mode = env::var("AIRR_SIMT_IMAGE").unwrap_or_else(|_| "ptx".into());
    let mut tools = vec![
        dir.join("mlir-opt"),
        dir.join("mlir-translate"),
        dir.join("llc"),
    ];
    if mode == "cubin" {
        tools.push("ptxas".into());
    }
    cache::image("simt-sm_121", &mode, &tools, mlir, || {
        build(mlir, &dir, &mode)
    })
}

fn build(mlir: &str, dir: &std::path::Path, mode: &str) -> Result<Vec<u8>, Error> {
    let verified = tool(dir.join("mlir-opt"), &[], mlir.as_bytes())?;
    let llvm = tool(
        dir.join("mlir-translate"),
        &["--mlir-to-llvmir"],
        &verified.stdout,
    )?;
    let mut ptx = tool(
        dir.join("llc"),
        &[
            "-march=nvptx64",
            "-mcpu=sm_121",
            "-mattr=+ptx90",
            "--fp-contract=off",
            "--nvptx-fma-level=0",
            "-O2",
            "-o",
            "-",
        ],
        &llvm.stdout,
    )?
    .stdout;
    let entry = if mlir.contains("llvm.func @airr_layout(") {
        "airr_layout"
    } else {
        "airr_simt"
    };
    if !String::from_utf8_lossy(&ptx).contains(&format!(".entry {entry}(")) || ptx.contains(&0) {
        return Err(Error::Backend(format!(
            "llc did not emit an {entry} PTX entry"
        )));
    }
    match mode {
        "ptx" => {
            // cuModuleLoadData accepts PTX as a NUL-terminated string.
            ptx.push(0);
            Ok(ptx)
        }
        "cubin" => {
            let cubin = tool(
                "ptxas",
                &["--gpu-name=sm_121", "-o", "/dev/stdout", "/dev/stdin"],
                &ptx,
            )?
            .stdout;
            if !cubin.starts_with(b"\x7fELF") {
                return Err(Error::Backend("ptxas did not produce a CUBIN".into()));
            }
            Ok(cubin)
        }
        _ => Err(Error::Backend(
            "AIRR_SIMT_IMAGE must be ptx or cubin".into(),
        )),
    }
}

/// Logical extents and physical launch bounds are both in x, y, z order.
pub struct SimtLaunch<'a> {
    pub extents: &'a [i64],
    pub grid_dim: &'a [i64],
    pub block_dim: &'a [i64],
    pub block_width: usize,
    pub check_overflow: bool,
    /// Requested bytes per block and the compiler-verified inclusive bounds.
    pub shared: Option<(i64, usize, usize)>,
    pub ordinal: i32,
    pub stream: Option<&'a cuda::CudaStream>,
}

/// Launch once and publish all versions together, in parameter order.
///
/// # Safety
/// The compiler supplies a verified kernel matching the slot types and
/// order. Its guards use the supplied extents and its stores match each
/// output domain. All shared accesses and collectives obey their barriers
/// and participation masks.
pub unsafe fn launch_simt<T: Element, const N: usize>(
    args: &[SimtArg<'_, T>],
    launch: SimtLaunch<'_>,
    mlir: &str,
    bin: &str,
) -> Result<[Tensor<T>; N], Error> {
    let slots: Vec<_> = args.iter().copied().map(SimtBinding::from).collect();
    // SAFETY: Conversion preserves all slot types, access modes and ordering
    // from the compiler-verified signature required by this function.
    let values = unsafe { launch_simt_mixed::<N>(&slots, launch, mlir, bin)? };
    let outputs = args.iter().filter_map(|arg| match arg {
        SimtArg::Write(x, _) => Some(*x),
        _ => None,
    });
    values
        .into_iter()
        .zip(outputs)
        .map(|(value, x)| value.publish(x))
        .collect::<Result<Vec<_>, _>>()?
        .try_into()
        .map_err(|_| Error::Shape("SIMT missing output".into()))
}

/// # Safety
/// Same compiler obligations as `launch_simt`, with each tensor element
/// type independently matching the load or store type in the device code.
pub unsafe fn launch_simt_mixed<const N: usize>(
    args: &[SimtBinding<'_>],
    launch: SimtLaunch<'_>,
    mlir: &str,
    bin: &str,
) -> Result<[SimtOutput; N], Error> {
    let plan = CheckedLaunch::check(args, &launch, N)?;
    let SimtLaunch {
        grid_dim: blocks,
        block_dim: threads,
        stream: selected,
        ..
    } = launch;
    let grid = &plan.grid;
    let (ordinal, resident) = (plan.ordinal, plan.resident);
    if grid.count == 0 && (!plan.grouped || grid.blocks.contains(&0)) {
        return Ok(std::array::from_fn(|i| SimtOutput {
            buffer: None,
            resident,
            dtype: plan.outputs[i],
        }));
    }
    let failure = |e: Error| {
        let dims = |v: &[i64]| {
            if v.len() == 1 {
                v[0].to_string()
            } else {
                format!("{v:?}")
            }
        };
        e.cuda_detail(format!(
            "SIMT cuda:{ordinal} grid={} block={} n={}",
            dims(blocks),
            dims(threads),
            grid.count
        ))
    };
    let image = compile(mlir, bin).map_err(failure)?;
    let device = cuda::Device::open(ordinal).map_err(failure)?;
    if device.capability != (12, 1) {
        return Err(failure(Error::Backend("requires compute 12.1".into())));
    }
    let current = device.enter().map_err(failure)?;
    let stream = current.stream(selected).map_err(failure)?;
    let module = stream.load_kernel(&image, c"airr_simt").map_err(failure)?;
    let prepared = plan.prepare(&stream, module)?;
    // SAFETY: The caller guarantees the verified entry ABI. All addresses
    // and launch dimensions were checked and bound for these exact slots.
    let mut dests = unsafe { prepared.submit(&stream) }.map_err(failure)?;
    if plan.check_overflow {
        let mut status = [0_i64];
        dests
            .pop()
            .expect("SIMT status output")
            .download(&mut status)?;
        check_status(status[0])?;
    }
    let mut dests = dests.into_iter();
    Ok(std::array::from_fn(|i| SimtOutput {
        buffer: Some(dests.next().expect("checked output count")),
        resident,
        dtype: plan.outputs[i],
    }))
}

// Validation is independent of compilation, allocation, and submission.
// In particular, a bad later binding cannot leave an earlier output queued.
struct CheckedLaunch<'a> {
    args: &'a [SimtBinding<'a>],
    grid: Grid,
    shared_bytes: u32,
    ordinal: i32,
    resident: bool,
    check_overflow: bool,
    grouped: bool,
    prefixes: Vec<usize>,
    views: Vec<[i64; 6]>,
    outputs: Vec<&'static str>,
}

impl<'a> CheckedLaunch<'a> {
    fn check(
        args: &'a [SimtBinding<'a>],
        launch: &SimtLaunch<'_>,
        outputs_expected: usize,
    ) -> Result<Self, Error> {
        let SimtLaunch {
            extents,
            grid_dim: blocks,
            block_dim: threads,
            block_width,
            check_overflow,
            shared,
            ordinal,
            stream: selected,
        } = *launch;
        let grid = grid(extents, blocks, threads, block_width)?;
        let shared_bytes = match shared {
            None => 0,
            Some((n, min, max)) if (min as i64..=max as i64).contains(&n) => n as u32,
            Some((n, min, max)) => {
                return Err(Error::Shape(format!(
                    "SIMT shared_bytes {n} outside {min}..={max} bytes per block"
                )));
            }
        };
        let mut bindings = cuda::Bindings::new(selected)?;
        let mut outputs = Vec::with_capacity(outputs_expected);
        let mut grouped = false;
        let mut prefixes = Vec::with_capacity(outputs_expected);
        let mut views = Vec::new();
        for arg in args {
            match arg.0 {
                Slot::Write(x, domain) => {
                    outputs.push(x.dtype());
                    grouped |= domain != SimtDomain::Element;
                    prefixes.push(x.check(&mut bindings, &grid, extents, domain)?);
                }
                Slot::View(x, layout) => {
                    if layout.numel() < grid.count
                        || (extents.len() > 1 && !layout.shape().iter().eq(extents.iter().rev()))
                    {
                        return Err(Error::Shape(format!(
                            "SIMT view requires at least n = {} logical elements and matching reversed multi-axis extents",
                            grid.count
                        )));
                    }
                    views.push(x.check_view(&mut bindings, layout)?);
                }
                Slot::Read(x) => {
                    x.check(&mut bindings, &grid, extents, SimtDomain::Element)?;
                }
                _ => (),
            }
        }
        if outputs.len() != outputs_expected {
            return Err(Error::Shape("SIMT output count mismatch".into()));
        }
        let (ordinal, resident) = cuda::launch_device(
            bindings.source.unwrap_or(super::Device::Cpu),
            ordinal,
            selected,
        )?;
        Ok(Self {
            args,
            grid,
            shared_bytes,
            ordinal,
            resident,
            check_overflow,
            grouped,
            views,
            prefixes,
            outputs,
        })
    }

    fn prepare(
        &self,
        stream: &Rc<cuda::Stream>,
        module: Rc<cuda::Module>,
    ) -> Result<Prepared<'_>, Error> {
        use cuda::KernelArg;
        let mut inputs = Vec::new();
        let mut dests = Vec::new();
        let mut tails = Vec::new();
        let mut slots = Vec::with_capacity(self.args.len());
        for arg in self.args {
            slots.push(match arg.0 {
                Slot::Read(x) | Slot::View(x, _) => {
                    let input = x.bind(stream)?;
                    let slot = KernelArg::Pointer(input.address());
                    inputs.push(input);
                    slot
                }
                Slot::Write(x, _) => {
                    let dest = x.output(stream)?;
                    let prefix = self.prefixes[dests.len()];
                    if x.bytes() > prefix {
                        tails.push((dests.len(), x.bind(stream)?, prefix));
                    }
                    let slot = KernelArg::Pointer(dest.address());
                    dests.push(dest);
                    slot
                }
                Slot::I64(v) => KernelArg::I64(v),
                Slot::F32(v) => KernelArg::F32(v),
            });
        }
        // Collectives in this submission atomically set bits in one status word.
        if self.check_overflow {
            let status = stream.simt_status()?;
            slots.push(KernelArg::Pointer(status.address()));
            dests.push(status);
        }
        slots.extend(self.views.iter().flatten().copied().map(KernelArg::I64));
        Ok(Prepared {
            grid: &self.grid,
            shared_bytes: self.shared_bytes,
            module,
            inputs,
            dests,
            tails,
            slots,
        })
    }
}

// Own all device addresses until the completion event takes over. The raw
// parameter pointer array is built only when the kernel is submitted.
struct Prepared<'a> {
    grid: &'a Grid,
    shared_bytes: u32,
    module: Rc<cuda::Module>,
    inputs: Vec<cuda::Buffer>,
    dests: Vec<cuda::Buffer>,
    tails: Vec<(usize, cuda::Buffer, usize)>,
    slots: Vec<cuda::KernelArg>,
}

impl Prepared<'_> {
    /// # Safety
    /// The compiled entry and the checked argument types must agree.
    unsafe fn submit(self, stream: &Rc<cuda::Stream>) -> Result<Vec<cuda::Buffer>, Error> {
        let Self {
            grid,
            shared_bytes,
            module,
            inputs,
            mut dests,
            tails,
            mut slots,
        } = self;
        // SAFETY: Slots follow the checked function signature. grid verified
        // every logical extent and address bound. bind checks the context.
        unsafe {
            stream.launch(cuda::KernelLaunch {
                sources: Default::default(),
                module,
                blocks: grid.blocks,
                threads: grid.threads,
                shared_bytes,
                inputs: &inputs,
                outputs: &mut dests,
                slots: &mut slots,
                tails: &tails,
            })
        }?;
        Ok(dests)
    }
}

fn check_status(bits: i64) -> Result<(), Error> {
    use SimtOverflow::*;
    // A single launch can fail in several groups. Pick a stable diagnostic
    // independent of the order in which the blocks reached the atomic OR.
    for (flag, name) in [
        (WarpSum, "warp sum"),
        (BlockSum, "block sum"),
        (BlockPrefix, "block prefix sum"),
        (WarpPrefix, "warp prefix sum"),
    ] {
        if bits & flag as i64 != 0 {
            return Err(Error::Overflow(name));
        }
    }
    Ok(())
}
