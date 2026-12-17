//! Fixed CUDA Graphs with checked input versions and private temporary storage.
//! The executable never owns x. Its completion event lives on x and keeps
//! the executable alive even if the caller drops the graph immediately.
use super::super::simt::{GraphKernel, compile};
use super::*;

#[derive(Clone, Default)]
pub struct CudaGraph(Option<Rc<Binding>>);

struct Binding {
    executable: Rc<Executable>,
    // Drop this lease only while an exclusive &mut Tensor holds the same
    // allocation. A clone or an in-flight reader prevents in-place reuse.
    buffer: RefCell<Option<Buffer>>,
}

/// Compiler-internal host lowering. Version zero is x, and node i writes
/// version i + 1. The input count selects the verified SIMT kernel ABI.
pub struct GraphNode {
    pub op: GraphOp,
    pub reads: &'static [usize],
    pub stream: usize,
}

pub enum GraphOp {
    Simt(GraphKernel),
    #[cfg(feature = "tensor-ir")]
    TensorIr(super::super::Executable, &'static str),
    #[cfg(feature = "cutile")]
    Tile(super::super::TileMatrix, &'static str),
}

enum Prepared {
    #[cfg(feature = "tensor-ir")]
    TensorIr(super::super::ir::Captured),
    Direct {
        module: Rc<Module>,
        grid: [u32; 3],
        block: [u32; 3],
        extent: Option<i64>,
    },
}

impl Prepared {
    fn record(
        &mut self,
        stream: &Stream,
        src: &Tensor<f32>,
        other: Option<&Tensor<f32>>,
        dst: &Tensor<f32>,
    ) -> Result<(), Error> {
        let source = resident(src)?;
        let destination = resident(dst)?;
        match self {
            #[cfg(feature = "tensor-ir")]
            Self::TensorIr(kernel) => kernel.record(stream, src.spec(), source, destination),
            Self::Direct {
                module,
                grid,
                block,
                extent,
            } => {
                let mut a = source.address();
                // The last read immediately precedes dst in both ABIs.
                let mut b = other.map(resident).transpose()?.map_or(a, Buffer::address);
                let mut dst = destination.address();
                let mut n = extent.unwrap_or_default();
                let mut args = [
                    ptr::from_mut(&mut a).cast(),
                    ptr::from_mut(&mut b).cast(),
                    ptr::from_mut(&mut dst).cast(),
                    ptr::from_mut(&mut n).cast(),
                ];
                let start = usize::from(other.is_none());
                let end = if extent.is_some() { 4 } else { 3 };
                // SAFETY: The checked ABI has one or two read pointers, a
                // distinct output, and (SIMT only) the common prefix length.
                // All buffers, dimensions and modules were checked before capture.
                unsafe { stream.enqueue(module.function, *grid, *block, 0, &mut args[start..end]) }
            }
        }
    }
}

impl GraphOp {
    fn location(&self) -> &'static str {
        match self {
            Self::Simt(k) => k.location,
            #[cfg(feature = "cutile")]
            Self::Tile(_, location) => location,
            #[cfg(feature = "tensor-ir")]
            Self::TensorIr(_, location) => location,
        }
    }

    fn output(&self, src: &Tensor<f32>, mixed: bool) -> Result<TensorSpec<f32>, Error> {
        match self {
            Self::Simt(k) => k.check(src, mixed)?,
            #[cfg(feature = "cutile")]
            Self::Tile(plan, _) => {
                if plan.bounds()?.output_elements == 0
                    || plan.input_offset != 0
                    || plan.output_offset != 0
                    || plan.input_stride != plan.input_shape()[1]
                    || plan.output_stride != plan.shape[1]
                    || src.shape() != plan.input_shape().map(|n| n as i64)
                {
                    return Err(Error::Shape(
                        "CUDA Graph requires matching nonempty dense Tile shapes".into(),
                    ));
                }
                return TensorSpec::new(&plan.shape.map(|v| v as i64));
            }
            #[cfg(feature = "tensor-ir")]
            Self::TensorIr(program, _) => {
                program.capture_kernel(src)?;
            }
        }
        Ok(src.spec().clone())
    }

    fn load(&self, stream: &Stream, bin: &str, _src: &Tensor<f32>) -> Result<Prepared, Error> {
        match self {
            #[cfg(feature = "tensor-ir")]
            Self::TensorIr(program, _) => Ok(Prepared::TensorIr(
                program
                    .capture_kernel(_src)?
                    .prepare_capture(&stream.device)?,
            )),
            Self::Simt(k) => {
                let module = compile(k.mlir, bin)
                    .and_then(|image| stream.load_kernel(&image, c"airr_simt"))?;
                Ok(Prepared::Direct {
                    module,
                    grid: [k.grid as u32, 1, 1],
                    block: [k.block as u32, 1, 1],
                    extent: Some(k.n),
                })
            }
            #[cfg(feature = "cutile")]
            Self::Tile(plan, _) => {
                let module = super::super::tile::compile(&plan.mlir()?)
                    .and_then(|image| stream.load_kernel(&image, c"airr_tile"))?;
                Ok(Prepared::Direct {
                    module,
                    grid: plan.bounds()?.grid,
                    block: [1; 3],
                    extent: None,
                })
            }
        }
    }
}

impl GraphNode {
    fn diagnostic(&self, index: usize, error: Error) -> Error {
        error.cuda_detail(format!("graph node={index} {}", self.op.location()))
    }
}

#[repr(C)]
pub(super) struct UpdateInfo {
    result: i32,
    error_node: Handle,
    error_from: Handle,
}

// Allocate all events before entering capture. Multiple consumers of a
// version share its signal, but wait at their own stream boundaries.
struct Events {
    streams: Vec<Rc<Stream>>,
    signals: Vec<Handle>,
    waits: Vec<Vec<super::super::cuda_plan::GraphWait>>,
    cleanup: Vec<Handle>,
}

impl Events {
    fn new(
        main: &Rc<Stream>,
        others: &[&CudaStream],
        schedule: &super::super::GraphSchedule,
    ) -> Result<Self, Error> {
        if schedule.streams != 1 + others.len() {
            return Err(Error::Backend(
                "CUDA Graph secondary stream mismatch".into(),
            ));
        }
        let mut streams = vec![main.clone()];
        for other in others {
            let stream = other.get()?;
            if !Rc::ptr_eq(&main.device, &stream.device)
                || stream.owner.is_some()
                || streams.iter().any(|s| s.handle == stream.handle)
            {
                return Err(Error::Backend(
                    "CUDA Graph requires distinct managed streams on the same device".into(),
                ));
            }
            streams.push(stream.clone());
        }
        let mut events = Self {
            streams,
            signals: vec![ptr::null_mut(); schedule.slots.len()],
            waits: vec![vec![]; schedule.slots.len()],
            cleanup: vec![ptr::null_mut(); others.len()],
        };
        let d = &main.device.driver;
        let create = |event: &mut Handle| {
            // SAFETY: Capture has not begun. The active context owns the
            // streams and Events owns every successfully created handle.
            d.check("cuEventCreate", unsafe { (d.create_event)(event, 2) })
        };
        for &edge in &schedule.waits {
            let event = &mut events.signals[edge.version];
            if event.is_null() {
                create(event)?;
            }
            events.waits[edge.wait_after].push(edge);
        }
        for event in &mut events.cleanup {
            create(event)?;
        }
        Ok(events)
    }

    fn after(&self, version: usize, writer: usize, active: &mut [bool]) -> Result<(), Error> {
        let d = &self.streams[0].device.driver;
        let signal = self.signals[version];
        if !signal.is_null() {
            // SAFETY: This event belongs to this capture. Its writer has
            // submitted the version and no later work has entered its stream.
            d.check("cuEventRecord", unsafe {
                (d.record_event)(signal, self.streams[writer].handle)
            })?;
        }
        for edge in &self.waits[version] {
            let stream = &self.streams[edge.to];
            // SAFETY: Dependency validation requires a prior signal in the
            // same capture. The producer's event lives through EndCapture.
            d.check("cuStreamWaitEvent", unsafe {
                (d.wait_event)(stream.handle, self.signals[edge.version], 0)
            })?;
            active[edge.to] = true;
            let name = match (edge.from, edge.to) {
                (0, _) => "graph_fork",
                (_, 0) => "graph_join",
                _ => "graph_handoff",
            };
            stream.trace(
                &format!(
                    "{name} version={} from={} to={} after={version}",
                    edge.version, edge.from, edge.to
                ),
                0,
            );
        }
        Ok(())
    }

    // A failed recording may leave branches that never reached the planned
    // join. Attempt to close them before EndCapture without hiding the error.
    fn close_on_error(&self, active: &[bool]) {
        let main = &self.streams[0];
        let d = &main.device.driver;
        for (i, &event) in self.cleanup.iter().enumerate() {
            if active[i + 1] {
                // SAFETY: Both streams have participated in this capture.
                // Each branch owns a separate, previously unused event.
                unsafe {
                    if (d.record_event)(event, self.streams[i + 1].handle) == 0 {
                        (d.wait_event)(main.handle, event, 0);
                    }
                }
            }
        }
    }
}

impl Drop for Events {
    fn drop(&mut self) {
        let device = &self.streams[0].device;
        if let Ok(_current) = device.enter() {
            for &event in self.signals.iter().chain(&self.cleanup) {
                if !event.is_null() {
                    // SAFETY: Each handle was created once in this context.
                    unsafe {
                        (device.driver.destroy_event)(event);
                    }
                }
            }
        }
    }
}

struct Recording {
    nodes: Vec<GraphNode>,
    prepared: RefCell<Vec<Prepared>>,
    // slot 0 refers to the current binding. Scratch slots start at 1.
    slots: Vec<usize>,
    scratch: Vec<Tensor<f32>>,
    events: Events,
    mixed: bool,
}

impl Recording {
    fn prepare(
        x: &Tensor<f32>,
        stream: &Rc<Stream>,
        nodes: Vec<GraphNode>,
        bin: &str,
        streams: &[&CudaStream],
    ) -> Result<Self, Error> {
        use super::super::{GraphLayout, GraphSchedule};
        let schedule = GraphSchedule::build(nodes.iter().map(|n| {
            let layout = match n.op {
                #[cfg(feature = "cutile")]
                GraphOp::Tile(t, _) => GraphLayout::Tile(t),
                #[cfg(feature = "tensor-ir")]
                GraphOp::TensorIr(..) => GraphLayout::Preserve,
                GraphOp::Simt(_) => GraphLayout::Binding,
            };
            (n.reads, n.stream, layout)
        }))
        .map_err(|why| Error::Backend(why.into()))?;
        let events = Events::new(stream, streams, &schedule)?;
        let mixed = nodes.iter().any(|n| !matches!(n.op, GraphOp::Simt(_)));
        let mut plan = Self {
            nodes,
            prepared: RefCell::default(),
            slots: schedule.slots,
            scratch: vec![],
            events,
            mixed,
        };
        let mut extent = None;
        for (i, node) in plan.nodes.iter().enumerate() {
            if let GraphOp::Simt(k) = &node.op
                && *extent.get_or_insert(k.n) != k.n
            {
                return Err(
                    node.diagnostic(i, Error::Shape("CUDA Graph node extents differ".into()))
                );
            }
            let input = node.reads[0];
            let spec = node
                .op
                .output(plan.value(x, input), mixed)
                .map_err(|e| node.diagnostic(i, e))?;
            let slot = plan.slots[i + 1];
            if slot > plan.scratch.len() {
                debug_assert_eq!(slot, plan.scratch.len() + 1);
                plan.scratch
                    .push(stream.output(&spec)?.publish(&spec, true)?);
            } else if plan.value(x, i + 1).spec() != &spec {
                return Err(
                    node.diagnostic(i, Error::Shape("CUDA Graph slot shape mismatch".into()))
                );
            }
        }
        plan.check(x)?;
        let prepared = plan
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| {
                node.op
                    .load(stream, bin, plan.value(x, node.reads[0]))
                    .map_err(|e| node.diagnostic(i, e))
            })
            .collect::<Result<Vec<_>, _>>()?;
        *plan.prepared.get_mut() = prepared;
        Ok(plan)
    }

    fn value<'a>(&'a self, x: &'a Tensor<f32>, version: usize) -> &'a Tensor<f32> {
        match self.slots[version] {
            0 => x,
            slot => &self.scratch[slot - 1],
        }
    }

    fn check(&self, x: &Tensor<f32>) -> Result<(), Error> {
        let input = resident(x)?;
        let mut bindings = Bindings::new(None)?;
        bindings.check(x)?;
        x.spec()
            .layout()
            .validate::<f32>(input.0.bytes, super::super::Access::Write)?;
        for tmp in &self.scratch {
            bindings.check(tmp)?;
            tmp.spec()
                .layout()
                .validate::<f32>(resident(tmp)?.0.bytes, super::super::Access::Write)?;
            if resident(tmp)?.address() == input.address() {
                return Err(Error::Backend(
                    "CUDA Graph scratch aliases the binding".into(),
                ));
            }
        }
        for (i, node) in self.nodes.iter().enumerate() {
            let src = self.value(x, node.reads[0]);
            let dst = self.value(x, i + 1);
            let expected = node
                .op
                .output(src, self.mixed)
                .map_err(|e| node.diagnostic(i, e))?;
            if dst.spec() != &expected
                // SIMT intermediates originate from x.clone(). A rectangular
                // transpose must be reversed before writing one of them.
                || matches!(node.op, GraphOp::Simt(_)) && dst.spec() != x.spec()
                || node.reads.iter().any(|&v| {
                    self.slots[v] == self.slots[i + 1] || self.value(x, v).spec() != src.spec()
                })
            {
                return Err(
                    node.diagnostic(i, Error::Shape("incompatible CUDA Graph bindings".into()))
                );
            }
            #[cfg(feature = "tensor-ir")]
            if let GraphOp::TensorIr(program, _) = &node.op {
                program
                    .capture_kernel(src)?
                    .capture_check(
                        &input.0.stream.device,
                        src.spec(),
                        resident(src)?,
                        resident(dst)?,
                    )
                    .map_err(|e| node.diagnostic(i, e))?;
            }
        }
        Ok(())
    }

    fn record(&self, x: &Tensor<f32>) -> Result<(), Error> {
        let mut active = vec![false; self.events.streams.len()];
        let result = self.record_nodes(x, &mut active);
        if result.is_err() {
            self.events.close_on_error(&active);
        }
        result
    }

    fn record_nodes(&self, x: &Tensor<f32>, active: &mut [bool]) -> Result<(), Error> {
        let mut prepared = self.prepared.borrow_mut();
        self.events.after(0, 0, active)?;
        for (i, node) in self.nodes.iter().enumerate() {
            let stream = &self.events.streams[node.stream];
            stream.trace(
                &format!(
                    "graph_node node={i} reads={:?} write={} slot={} stream_id={} source={}",
                    node.reads,
                    i + 1,
                    self.slots[i + 1],
                    node.stream,
                    node.op.location()
                ),
                0,
            );
            prepared[i]
                .record(
                    stream,
                    self.value(x, node.reads[0]),
                    node.reads.get(1).map(|&v| self.value(x, v)),
                    self.value(x, i + 1),
                )
                .and_then(|()| self.events.after(i + 1, node.stream, active))
                .map_err(|e| node.diagnostic(i, e))?;
        }
        Ok(())
    }
}

struct Executable {
    sources: Rc<[&'static str]>,
    handle: Handle,
    stream: Rc<Stream>,
    input_spec: TensorSpec<f32>,
    plan: Recording,
}

impl Drop for Executable {
    fn drop(&mut self) {
        let device = &self.stream.device;
        if let Ok(_current) = device.enter() {
            // SAFETY: Last owner after any pending submission has retired.
            unsafe {
                (device.driver.destroy_graph_exec)(self.handle);
            }
        }
    }
}

fn resident(x: &Tensor<f32>) -> Result<&Buffer, Error> {
    let Storage::Cuda(buffer) = &x.data else {
        return Err(Error::Backend(
            "CUDA Graph requires a resident CUDA tensor".into(),
        ));
    };
    #[cfg(feature = "tensor-ir")]
    if buffer.0.mapped.is_some() {
        return Err(Error::Backend("CUDA Graph requires device storage".into()));
    }
    // A prior producer's failure belongs to its submission, not to the
    // first node whose binding check would otherwise observe it.
    if let Some(event) = &buffer.0.ready {
        event.check(&buffer.0.stream.device)?;
    }
    Ok(buffer)
}

impl Stream {
    // End even an invalidated capture. A failed node is the primary
    // diagnostic, even when CUDA reports a second error on EndCapture.
    fn instantiate(&self, record: impl FnOnce() -> Result<(), Error>) -> Result<Handle, Error> {
        let d = &self.device.driver;
        let exec = self.record_graph(record, |graph| {
            let mut exec = ptr::null_mut();
            // SAFETY: Completed capture, no update or memory management flags.
            d.check("cuGraphInstantiateWithFlags", unsafe {
                (d.instantiate_graph)(&mut exec, graph, 0)
            })?;
            Ok(exec)
        })?;
        self.trace("graph_instantiate", 0);
        Ok(exec)
    }

    fn record_graph<T>(
        &self,
        record: impl FnOnce() -> Result<(), Error>,
        finish: impl FnOnce(Handle) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let d = &self.device.driver;
        let mut graph = ptr::null_mut();
        // SAFETY: The installed context owns this stream. Mode 1 restricts
        // potentially unsafe operations on the capturing host thread.
        d.check("cuStreamBeginCapture", unsafe {
            (d.begin_capture)(self.handle, 1)
        })?;
        let first = record();
        // SAFETY: Same thread and stream as BeginCapture, writable graph slot.
        let end = d.check("cuStreamEndCapture", unsafe {
            (d.end_capture)(self.handle, &mut graph)
        });
        let result = first.and(end).and_then(|()| {
            if graph.is_null() {
                return Err(Error::Backend(
                    "CUDA Graph capture returned no graph".into(),
                ));
            }
            finish(graph)
        });
        if !graph.is_null() {
            // SAFETY: The executable is independent of the graph definition.
            unsafe {
                (d.destroy_graph)(graph);
            }
        }
        result
    }
}

impl CudaGraph {
    /// # Safety
    /// Both modules must define airr_simt(read f32*, write f32*, i64 n)
    /// with the stated specialization, reading and writing only [0, n)
    /// and initializing that entire prefix without a host status check.
    pub unsafe fn capture(
        x: &Tensor<f32>,
        ordinal: i32,
        kernels: [GraphKernel; 2],
        bin: &str,
    ) -> Result<Self, Error> {
        Self::instantiate(
            x,
            ordinal,
            Self::pair(kernels.map(GraphOp::Simt), false),
            bin,
            &[],
        )
    }

    /// # Safety
    /// The two kernels have the same ABI and access contract as in capture.
    pub unsafe fn capture_on(
        x: &Tensor<f32>,
        ordinal: i32,
        kernels: [GraphKernel; 2],
        bin: &str,
        branch: &CudaStream,
    ) -> Result<Self, Error> {
        Self::instantiate(
            x,
            ordinal,
            Self::pair(kernels.map(GraphOp::Simt), true),
            bin,
            &[branch],
        )
    }

    #[cfg(feature = "cutile")]
    pub fn capture_tile(
        x: &Tensor<f32>,
        ordinal: i32,
        nodes: [(super::super::TileMatrix, &'static str); 2],
    ) -> Result<Self, Error> {
        Self::instantiate(
            x,
            ordinal,
            Self::pair(nodes.map(|(plan, site)| GraphOp::Tile(plan, site)), false),
            "",
            &[],
        )
    }

    #[cfg(feature = "tensor-ir")]
    pub fn capture_tensor_ir(
        x: &Tensor<f32>,
        ordinal: i32,
        nodes: [(&super::super::Executable, &'static str); 2],
    ) -> Result<Self, Error> {
        Self::instantiate(
            x,
            ordinal,
            Self::pair(
                nodes.map(|(program, site)| GraphOp::TensorIr(program.clone(), site)),
                false,
            ),
            "",
            &[],
        )
    }

    fn pair([a, b]: [GraphOp; 2], secondary: bool) -> Vec<GraphNode> {
        vec![
            GraphNode {
                op: a,
                reads: &[0],
                stream: 0,
            },
            GraphNode {
                op: b,
                reads: &[1],
                stream: usize::from(secondary),
            },
        ]
    }

    /// # Safety
    /// Each SIMT module must accept one f32 pointer per read, followed
    /// by an output pointer and i64 n, with the supplied specialization.
    /// All accesses stay in [0, n) and fully initialize the output prefix.
    #[doc(hidden)]
    pub unsafe fn capture_plan(
        x: &Tensor<f32>,
        ordinal: i32,
        nodes: Vec<GraphNode>,
        bin: &str,
        streams: &[&CudaStream],
    ) -> Result<Self, Error> {
        Self::instantiate(x, ordinal, nodes, bin, streams)
    }

    fn instantiate(
        x: &Tensor<f32>,
        ordinal: i32,
        nodes: Vec<GraphNode>,
        bin: &str,
        streams: &[&CudaStream],
    ) -> Result<Self, Error> {
        let buffer = resident(x)?;
        let stream = &buffer.0.stream;
        let device = &stream.device;
        launch_device(x.device(), ordinal, None)?;
        if device.capability != (12, 1) || stream.owner.is_some() || stream.nonblocking {
            return Err(Error::Backend(
                "CUDA Graph requires a managed sm_121 stream".into(),
            ));
        }
        if Rc::strong_count(&buffer.0) != 1 {
            return Err(Error::Backend(
                "CUDA Graph allocation has a live alias or reader".into(),
            ));
        }
        Bindings::new(None)?.check(x)?;
        // An upload is ordered by the blocking stream. Other producers must
        // have retired before this graph can take over their output event.
        if buffer.0.ready.is_some() && !x.is_ready()? {
            return Err(Error::Backend(
                "CUDA Graph allocation has a pending producer".into(),
            ));
        }
        let _current = device.enter()?;
        let plan = Recording::prepare(x, stream, nodes, bin, streams)?;
        let handle = stream.instantiate(|| plan.record(x))?;
        let sources = plan.nodes.iter().map(|n| n.op.location()).collect();
        Ok(Self(Some(Rc::new(Binding {
            executable: Rc::new(Executable {
                sources,
                handle,
                stream: stream.clone(),
                plan,
                input_spec: x.spec().clone(),
            }),
            buffer: RefCell::new(Some(buffer.clone())),
        }))))
    }

    /// Validate a cached plan against the live recording before changing
    /// any pointer or issuing a driver update. Slot zero is the final output.
    #[doc(hidden)]
    pub fn rebind_scheduled(
        &mut self,
        from: &Tensor<f32>,
        to: &mut Tensor<f32>,
        schedule: &super::super::GraphSchedule,
    ) -> Result<(), Error> {
        let binding = self
            .0
            .as_ref()
            .ok_or_else(|| Error::Backend("unbound CUDA Graph".into()))?;
        let plan = &binding.executable.plan;
        if plan.slots != schedule.slots {
            return Err(Error::Backend(
                "cached CUDA Graph writeback slots changed".into(),
            ));
        }
        if plan.events.streams.len() != schedule.streams
            || plan.events.waits.iter().flatten().ne(&schedule.waits)
        {
            return Err(Error::Backend(
                "cached CUDA Graph stream or wait version changed".into(),
            ));
        }
        self.rebind(from, to)
    }

    /// Replace all pointer bindings in one graph update. Already queued
    /// launches retain the old allocation through its own completion event.
    pub fn rebind(&mut self, from: &Tensor<f32>, to: &mut Tensor<f32>) -> Result<(), Error> {
        let binding = self
            .0
            .as_ref()
            .ok_or_else(|| Error::Backend("unbound CUDA Graph".into()))?;
        if Rc::strong_count(binding) != 1 {
            return Err(Error::Backend("cannot rebind an aliased CUDA Graph".into()));
        }
        let exec = &binding.executable;
        let mut lease = binding.buffer.borrow_mut();
        let old = resident(from)?;
        let new = resident(to)?;
        if lease.as_ref() != Some(old)
            || old == new
            || old.address() == new.address()
            || from.spec() != &exec.input_spec
            || to.spec() != &exec.input_spec
            || !Rc::ptr_eq(&new.0.stream, &exec.stream)
            || Rc::strong_count(&new.0) != 1
            || (new.0.ready.is_some() && !to.is_ready()?)
        {
            let sites = exec
                .plan
                .nodes
                .iter()
                .enumerate()
                .filter(|(i, n)| n.reads.contains(&0) || *i + 1 == exec.plan.nodes.len())
                .map(|(i, n)| format!("graph node={i} {}", n.op.location()))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(Error::Backend(format!(
                "CUDA Graph rebind requires the original binding and a distinct ready exclusive allocation with identical layout on the same stream ({sites})"
            )));
        }
        // Recheck the new pointer pair for every TensorIR call as well.
        // TensorIR borrows its host launch storage only during record().
        // Pending replays use CUDA's captured arguments and retain the same
        // loaded kernels. Publish the binding only if the whole update succeeds.
        exec.plan.check(to)?;
        let stream = &exec.stream;
        let _current = stream.device.enter()?;
        stream.record_graph(
            || exec.plan.record(to),
            |graph| {
                let mut info = UpdateInfo {
                    result: -1,
                    error_node: ptr::null_mut(),
                    error_from: ptr::null_mut(),
                };
                let d = &stream.device.driver;
                // SAFETY: Re-recording reused the checked nodes, dimensions,
                // context and topology. The v2 result has the driver ABI.
                d.check("cuGraphExecUpdate", unsafe {
                    (d.update_graph)(exec.handle, graph, &mut info)
                })?;
                if info.result != 0 {
                    return Err(Error::Backend(format!(
                        "CUDA Graph update rejected ({})",
                        info.result
                    )));
                }
                Ok(())
            },
        )?;
        *lease = Some(new.clone());
        stream.trace("graph_update", 0);
        Ok(())
    }

    pub fn replay(&self, x: &mut Tensor<f32>) -> Result<(), Error> {
        let binding = self
            .0
            .as_ref()
            .ok_or_else(|| Error::Backend("unbound CUDA Graph".into()))?;
        let exec = &binding.executable;
        let buffer = resident(x)?;
        let mut lease = binding.buffer.borrow_mut();
        if lease.as_ref() != Some(buffer)
            || !Rc::ptr_eq(&buffer.0.stream, &exec.stream)
            || x.spec() != &exec.input_spec
        {
            return Err(Error::Backend("CUDA Graph fixed binding mismatch".into()));
        }
        if Rc::strong_count(&buffer.0) != 2 {
            return Err(Error::Backend(
                "CUDA Graph allocation has a live alias or reader".into(),
            ));
        }
        exec.plan.check(x)?;
        let _current = exec.stream.device.enter()?;
        let Storage::Cuda(buffer) = &mut x.data else {
            unreachable!()
        };
        lease.take();
        let result = Rc::get_mut(&mut buffer.0)
            .ok_or_else(|| Error::Backend("CUDA Graph allocation is not exclusive".into()))
            .and_then(|out| exec.submit(out));
        *lease = Some(buffer.clone());
        result
    }
}

impl Executable {
    fn submit(self: &Rc<Self>, out: &mut Allocation) -> Result<(), Error> {
        let stream = &self.stream;
        let d = &stream.device.driver;
        let ticket = d.records.start(
            stream.handle,
            Command {
                symbol: "graph_launch",
                sources: self.sources.clone(),
                ..Command::default()
            },
            std::iter::once(out.metadata.clone()).chain(self.plan.scratch.iter().map(|t| {
                let Storage::Cuda(b) = &t.data else {
                    unreachable!("checked graph storage")
                };
                b.0.metadata.clone()
            })),
            out.ready.as_ref().map(|r| &r.ticket),
        );
        let mut event = ptr::null_mut();
        // SAFETY: The current context owns the graph and stream. Flag 2
        // disables timing. The new event exclusively tracks this replay.
        d.check("cuEventCreate", unsafe { (d.create_event)(&mut event, 2) })
            .map_err(|e| ticket.annotate(d, e))?;
        // SAFETY: All node bindings were checked and out is exclusive.
        let status = d
            .check("cuGraphLaunch", unsafe {
                (d.launch_graph)(self.handle, stream.handle)
            })
            .and_then(|()| {
                // SAFETY: Record after the graph on the very same stream.
                d.check("cuEventRecord", unsafe {
                    (d.record_event)(event, stream.handle)
                })?;
                stream.after_record(&ticket)
            })
            .map_err(|e| ticket.annotate(d, e));
        let ready = Rc::new(Event {
            handle: event,
            ticket,
            done: OnceCell::new(),
            work: RefCell::new(Some(Work {
                inputs: vec![],
                _resources: Box::new(self.clone()),
            })),
        });
        if let Err(e) = &status {
            // The graph might already have written x. Drain and poison this
            // version, so neither a read nor a later replay retries the work.
            let _ = stream.wait();
            out.state.set(AllocationState::Failed);
            stream.device.saw_failure.set(true);
            let _ = ready.done.set(Err(e.clone()));
            ready.ticket.retire();
        } else if d.records.sync_after_launch {
            ready.finish(stream, Ok(()))?;
        }
        if let Some(old) = out.ready.replace(ready)
            && Rc::strong_count(&old) == 1
        {
            // SAFETY: The previous producer was complete at capture or was
            // this same executable on this stream. Its resources are held
            // by the new event. CUDA defers freeing a pending event.
            unsafe {
                (d.destroy_event)(old.handle);
            }
        }
        status
    }
}
