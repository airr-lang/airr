//! Dense CUDA storage and stream-ordered work shared by all GPU backends.
//! Each submission and cleanup temporarily installs the primary context.
use super::{Element, Error, Storage, Tensor, TensorSpec};
use libloading::Library;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::HashMap;
use std::ffi::{CStr, c_char, c_void};
use std::ptr;
use std::rc::{Rc, Weak};
#[path = "tensor_cuda_diagnostic.rs"]
mod diagnostic;
#[path = "tensor_cuda_oom.rs"]
mod oom;
#[cfg(any(feature = "simt", feature = "cutile", feature = "tensor-ir"))]
pub(super) use diagnostic::Command;
pub use diagnostic::{CudaFailure, CudaSite, with_cuda_site};
use diagnostic::{Records, StorageInfo, Ticket};
#[path = "tensor_memory.rs"]
mod memory;
pub use memory::CudaMemoryInfo;
#[cfg(feature = "tensor-ir")]
pub(super) use memory::LaunchStorage;
#[path = "tensor_wait.rs"]
mod wait;
pub use wait::{item_async, to_cpu_async};
#[cfg(feature = "simt")]
#[path = "tensor_cuda_graph.rs"]
mod graph;
#[cfg(feature = "simt")]
pub use graph::{CudaGraph, GraphNode, GraphOp};

type Handle = *mut c_void;
type Address = u64;
type Describe = unsafe extern "C" fn(i32, *mut *const c_char) -> i32;

macro_rules! driver {
    ($($(#[$attr:meta])* $field:ident: $symbol:literal ($($arg:ty),*)),* $(,)?) => {
        struct Driver {
            _library: Library,
            records: Records,
            $( $(#[$attr])* $field: unsafe extern "C" fn($($arg),*) -> i32,)*
        }
        impl Driver {
            fn open(ordinal: i32) -> Result<Self, Error> {
                // SAFETY: Load the system driver on explicit request. The
                // library outlives all calls and handles created through it.
                let library = unsafe { Library::new("libcuda.so.1") }
                    .map_err(|e| Error::Backend(format!("libcuda.so.1: {e}")))?;
                Ok(Self {
                    records: Records::new(ordinal),
                    // SAFETY: These signatures match cuda.h on arm64 Linux.
                    // CUresult and CUdevice are i32 and CUdeviceptr is u64.
                    $( $(#[$attr])* $field: *unsafe { library.get($symbol.as_bytes()) }
                        .map_err(|e| Error::Backend(format!("{}: {e}", $symbol)))?,)*
                    _library: library,
                })
            }
        }
    };
}

driver! {
    init: "cuInit"(u32),
    #[cfg(any(feature = "cutile", feature = "simt"))]
    load_module: "cuModuleLoadData"(*mut Handle, *const c_void),
    #[cfg(any(feature = "cutile", feature = "simt"))]
    unload_module: "cuModuleUnload"(Handle),
    #[cfg(any(feature = "cutile", feature = "simt"))]
    get_function: "cuModuleGetFunction"(*mut Handle, Handle, *const c_char),
    #[cfg(any(feature = "cutile", feature = "simt"))]
    launch: "cuLaunchKernel"(Handle, u32, u32, u32, u32, u32, u32, u32, Handle, *mut Handle, *mut Handle),
    name: "cuGetErrorName"(i32, *mut *const c_char),
    detail: "cuGetErrorString"(i32, *mut *const c_char),
    get: "cuDeviceGet"(*mut i32, i32),
    attribute: "cuDeviceGetAttribute"(*mut i32, i32, i32),
    retain: "cuDevicePrimaryCtxRetain"(*mut Handle, i32),
    release: "cuDevicePrimaryCtxRelease_v2"(i32),
    push: "cuCtxPushCurrent_v2"(Handle),
    pop: "cuCtxPopCurrent_v2"(*mut Handle),
    create: "cuStreamCreate"(*mut Handle, u32),
    stream_context: "cuStreamGetCtx"(Handle, *mut Handle),
    stream_flags: "cuStreamGetFlags"(Handle, *mut u32),
    sync: "cuStreamSynchronize"(Handle),
    destroy: "cuStreamDestroy_v2"(Handle),
    #[cfg(any(feature="tensor-ir", feature="cutile", feature="simt"))]
    create_event: "cuEventCreate"(*mut Handle, u32),
    #[cfg(any(feature="tensor-ir", feature="cutile", feature="simt"))]
    record_event: "cuEventRecord"(Handle, Handle),
    #[cfg(any(feature="tensor-ir", feature="cutile", feature="simt"))]
    wait_event: "cuStreamWaitEvent"(Handle, Handle, u32),
    sync_event: "cuEventSynchronize"(Handle),
    query_event: "cuEventQuery"(Handle),
    query_stream: "cuStreamQuery"(Handle),
    destroy_event: "cuEventDestroy_v2"(Handle),
    alloc: "cuMemAlloc_v2"(*mut Address, usize),
    memory_info: "cuMemGetInfo_v2"(*mut usize, *mut usize),
    free: "cuMemFree_v2"(Address),
    #[cfg(any(feature = "tensor-ir", feature = "simt"))]
    host_alloc: "cuMemHostAlloc"(*mut Handle, usize, u32),
    #[cfg(any(feature = "tensor-ir", feature = "simt"))]
    host_alias: "cuMemHostGetDevicePointer_v2"(*mut Address, Handle, u32),
    #[cfg(any(feature = "tensor-ir", feature = "simt"))]
    host_free: "cuMemFreeHost"(Handle),
    upload: "cuMemcpyHtoD_v2"(Address, *const c_void, usize),
    download: "cuMemcpyDtoH_v2"(*mut c_void, Address, usize),
    #[cfg(any(feature = "simt", feature = "cutile"))]
    copy: "cuMemcpyDtoDAsync_v2"(Address, Address, usize, Handle),
    #[cfg(feature = "cutile")]
    clear: "cuMemsetD8Async"(Address, u8, usize, Handle),
    #[cfg(feature = "simt")]
    begin_capture: "cuStreamBeginCapture_v2"(Handle, i32),
    #[cfg(feature = "simt")]
    end_capture: "cuStreamEndCapture"(Handle, *mut Handle),
    #[cfg(feature = "simt")]
    instantiate_graph: "cuGraphInstantiateWithFlags"(*mut Handle, Handle, u64),
    #[cfg(feature = "simt")]
    update_graph: "cuGraphExecUpdate_v2"(Handle, Handle, *mut graph::UpdateInfo),
    #[cfg(feature = "simt")]
    destroy_graph: "cuGraphDestroy"(Handle),
    #[cfg(feature = "simt")]
    launch_graph: "cuGraphLaunch"(Handle, Handle),
    #[cfg(feature = "simt")]
    destroy_graph_exec: "cuGraphExecDestroy"(Handle),
}

impl Driver {
    fn check_retain(&self, id: i32, status: i32) -> Result<(), Error> {
        self.check("cuDevicePrimaryCtxRetain", status)
            .map_err(|mut e| {
                if status == 2
                    && let Error::Cuda(failure) = &mut e
                {
                    failure.oom_snapshot = Some(oom::snapshot(self, id));
                }
                e
            })
    }

    fn check(&self, op: &str, status: i32) -> Result<(), Error> {
        if status == 0 {
            return Ok(());
        }
        let describe = |f: Describe| {
            let mut s = ptr::null();
            // SAFETY: Both CUDA error functions fill our slot with a static
            // NUL-terminated string on success. Copy while the driver is live.
            unsafe {
                if f(status, &mut s) == 0 && !s.is_null() {
                    CStr::from_ptr(s).to_string_lossy().into_owned()
                } else {
                    "unknown".into()
                }
            }
        };
        Err(self
            .records
            .error(op, status, describe(self.name), describe(self.detail)))
    }
}

thread_local! {
    static DEVICES: RefCell<HashMap<i32, Weak<Device>>> = RefCell::default();
}

pub(super) struct Device {
    driver: Driver,
    pub ordinal: i32,
    stream: RefCell<Weak<Stream>>,
    // Keep successful submissions O(1) per input. Only walk pending
    // ancestors if this device has observed an asynchronous failure.
    saw_failure: Cell<bool>,
    memory: RefCell<memory::Memory>,
    #[cfg(feature = "simt")]
    map_i64: bool,
    id: i32,
    pub(super) context: Handle,
    pub capability: (i32, i32),
}

impl Device {
    #[cfg(any(feature = "tensor-ir", feature = "simt"))]
    pub fn can_map_host(&self) -> Result<bool, Error> {
        let mut supported = 0;
        // SAFETY: Attribute 19 is CU_DEVICE_ATTRIBUTE_CAN_MAP_HOST_MEMORY.
        // The device is retained and the output slot remains live.
        let status = unsafe { (self.driver.attribute)(&mut supported, 19, self.id) };
        self.driver
            .check("cuDeviceGetAttribute(CAN_MAP_HOST_MEMORY)", status)?;
        Ok(supported != 0)
    }

    pub fn open(ordinal: i32) -> Result<Rc<Self>, Error> {
        if let Some(device) = DEVICES.with(|all| all.borrow().get(&ordinal).and_then(Weak::upgrade))
        {
            return Ok(device);
        }
        let memory = memory::Memory::configured()?;
        #[cfg(feature = "simt")]
        let map_i64 = match std::env::var("AIRR_CUDA_I64_MEMORY").as_deref() {
            Ok("copy") | Err(std::env::VarError::NotPresent) => false,
            Ok("mapped") => true,
            _ => {
                return Err(Error::Backend(
                    "AIRR_CUDA_I64_MEMORY must be copy or mapped".into(),
                ));
            }
        };
        let mut d = Driver::open(ordinal)?;
        let (mut id, mut major, mut minor) = (0, 0, 0);
        let mut context = ptr::null_mut();
        // SAFETY: All outputs are live writable slots. Attributes 75 and
        // 76 are the major and minor compute capabilities of the selected GPU.
        unsafe {
            d.check("cuInit", (d.init)(0))?;
            d.check(
                &format!("cuDeviceGet(cuda:{ordinal})"),
                (d.get)(&mut id, ordinal),
            )?;
            d.check("cuDeviceGetAttribute", (d.attribute)(&mut major, 75, id))?;
            d.check("cuDeviceGetAttribute", (d.attribute)(&mut minor, 76, id))?;
            let status = (d.retain)(&mut context, id);
            d.check_retain(id, status)?;
        }
        d.records.retained();
        let device = Rc::new(Self {
            driver: d,
            ordinal,
            stream: RefCell::default(),
            saw_failure: Cell::new(false),
            memory: RefCell::new(memory),
            #[cfg(feature = "simt")]
            map_i64,
            id,
            context,
            capability: (major, minor),
        });
        #[cfg(feature = "simt")]
        if map_i64 && !device.can_map_host()? {
            return Err(Error::Backend(format!(
                "cuda:{ordinal} cannot map host memory"
            )));
        }
        DEVICES.with(|all| {
            all.borrow_mut().insert(ordinal, Rc::downgrade(&device));
        });
        Ok(device)
    }

    pub fn enter(self: &Rc<Self>) -> Result<Current<'_>, Error> {
        // SAFETY: The guard borrows the retained primary context and cannot
        // move to a different thread. Each successful push has one pop.
        self.driver.check("cuCtxPushCurrent", unsafe {
            (self.driver.push)(self.context)
        })?;
        Ok(Current(self))
    }
}

impl Drop for Device {
    fn drop(&mut self) {
        if self.memory.get_mut().info.cached != 0 {
            // SAFETY: The primary context remains retained until the release
            // below. Restore the previous current context after draining.
            unsafe {
                if (self.driver.push)(self.context) == 0 {
                    if let Err(e) = self.trim_current(0) {
                        eprintln!("{e}");
                    }
                    (self.driver.pop)(&mut ptr::null_mut());
                }
            }
        }
        // SAFETY: All guards and their resources have expired.
        unsafe {
            (self.driver.release)(self.id);
        }
    }
}

pub(super) struct Current<'a>(&'a Rc<Device>);

impl Drop for Current<'_> {
    fn drop(&mut self) {
        let mut old = ptr::null_mut();
        // SAFETY: Restore the thread's context stack after its resources drop.
        unsafe {
            (self.0.driver.pop)(&mut old);
        }
    }
}

impl Current<'_> {
    fn new_stream(&self) -> Result<Rc<Stream>, Error> {
        let d = &self.0.driver;
        let mut handle = ptr::null_mut();
        // SAFETY: Live output slot in the active context. A blocking stream
        // observes synchronous pageable uploads issued on the default stream.
        d.check("cuStreamCreate", unsafe { (d.create)(&mut handle, 0) })?;
        Ok(Rc::new(Stream {
            device: self.0.clone(),
            handle,
            owner: None,
            nonblocking: false,
        }))
    }

    pub fn stream(&self, selected: Option<&CudaStream>) -> Result<Rc<Stream>, Error> {
        if let Some(selected) = selected {
            let stream = selected.get()?;
            if !Rc::ptr_eq(self.0, &stream.device) {
                return Err(Error::Backend(
                    "CUDA stream belongs to a different context".into(),
                ));
            }
            return Ok(stream.clone());
        }
        if let Some(stream) = self.0.stream.borrow().upgrade() {
            return Ok(stream);
        }
        let stream = self.new_stream()?;
        *self.0.stream.borrow_mut() = Rc::downgrade(&stream);
        Ok(stream)
    }
}

/// A stream is owned by a host thread. Default is only an unbound SSA slot.
#[derive(Clone, Default)]
pub struct CudaStream(Option<Rc<Stream>>);

impl CudaStream {
    pub fn new(ordinal: i32) -> Result<Self, Error> {
        let device = Device::open(ordinal)?;
        let current = device.enter()?;
        Ok(Self(Some(current.new_stream()?)))
    }

    /// Borrow an explicit CUDA stream. The owner is retained by every
    /// allocation on this stream, including inputs held by downstream work.
    ///
    /// # Safety
    /// `handle` must denote a live CUstream. The supplied owner must keep it
    /// and its context valid until the last clone is dropped. The caller must
    /// coordinate external use, including capture and context reset.
    pub unsafe fn borrow_external(
        ordinal: i32,
        handle: *mut c_void,
        owner: Rc<dyn std::any::Any>,
    ) -> Result<Self, Error> {
        if handle as usize <= 2 {
            return Err(Error::Backend("expected an explicit CUDA stream".into()));
        }
        let device = Device::open(ordinal)?;
        let _current = device.enter()?;
        let d = &device.driver;
        let mut context = ptr::null_mut();
        let mut flags = 0;
        // SAFETY: The caller guarantees a live stream. The query destinations
        // are valid and no work has been submitted to the borrowed stream.
        unsafe {
            d.check("cuStreamGetCtx", (d.stream_context)(handle, &mut context))?;
            if context != device.context {
                return Err(Error::Backend(format!(
                    "external stream does not belong to cuda:{ordinal} primary context"
                )));
            }
            d.check("cuStreamGetFlags", (d.stream_flags)(handle, &mut flags))?;
        }
        Ok(Self(Some(Rc::new(Stream {
            device: device.clone(),
            handle,
            owner: Some(owner),
            nonblocking: flags & 1 != 0,
        }))))
    }

    /// Valid while this stream is retained. Ownership stays with the creator.
    pub fn as_raw(&self) -> Result<*mut c_void, Error> {
        Ok(self.get()?.handle)
    }

    pub fn is_nonblocking(&self) -> Result<bool, Error> {
        Ok(self.get()?.nonblocking)
    }

    fn get(&self) -> Result<&Rc<Stream>, Error> {
        self.0
            .as_ref()
            .ok_or_else(|| Error::Backend("unbound CUDA stream".into()))
    }
}

pub(super) struct Stream {
    device: Rc<Device>,
    pub handle: Handle,
    owner: Option<Rc<dyn std::any::Any>>,
    nonblocking: bool,
}

impl Drop for Stream {
    fn drop(&mut self) {
        if self.owner.is_none()
            && let Ok(_current) = self.device.enter()
        {
            // SAFETY: Last owner of this stream in its creating context.
            unsafe {
                (self.device.driver.destroy)(self.handle);
            }
        }
    }
}

impl Stream {
    fn trace(&self, operation: &str, bytes: usize) {
        if bytes != 0 {
            let info = &mut self.device.memory.borrow_mut().info;
            match operation {
                "HtoD" => info.upload = info.upload.saturating_add(bytes as u64),
                "DtoH" => info.download = info.download.saturating_add(bytes as u64),
                "DtoD" => info.copy = info.copy.saturating_add(bytes as u64),
                _ => {}
            }
        }
        if std::env::var_os("AIRR_CUDA_TRACE").is_some_and(|s| s == "1") {
            eprintln!(
                "airr.cuda cuda:{} stream={:p} {operation} bytes={bytes}",
                self.device.ordinal, self.handle
            );
        }
    }

    pub(super) fn allocate(self: &Rc<Self>, bytes: usize) -> Result<Buffer, Error> {
        let address = self.device.acquire(bytes)?;
        Ok(Buffer(Rc::new(Allocation {
            metadata: StorageInfo::new(bytes),
            stream: self.clone(),
            address,
            bytes,
            ready: None,
            state: Cell::new(AllocationState::Fresh),
            #[cfg(any(feature = "tensor-ir", feature = "simt"))]
            mapped: None,
        })))
    }

    pub(super) fn upload<T: Element>(self: &Rc<Self>, values: &[T]) -> Result<Buffer, Error> {
        let mut buffer = self.allocate(size_of_val(values))?;
        self.upload_into(&mut buffer, values)?;
        Ok(buffer)
    }

    pub(super) fn upload_into<T: Element>(
        &self,
        buffer: &mut Buffer,
        values: &[T],
    ) -> Result<(), Error> {
        let bytes = size_of_val(values);
        let allocation = Rc::get_mut(&mut buffer.0)
            .ok_or_else(|| Error::Shape("CUDA upload requires exclusive storage".into()))?;
        if allocation.bytes != bytes
            || allocation.ready.is_some()
            || allocation.state.get() != AllocationState::Fresh
            || !std::ptr::eq(self, &*allocation.stream)
        {
            return Err(Error::Shape(
                "CUDA upload requires a fresh allocation of matching size".into(),
            ));
        }
        #[cfg(any(feature = "tensor-ir", feature = "simt"))]
        if allocation.mapped.is_some() {
            return Err(Error::Shape("cannot upload into a mapped tensor".into()));
        }
        if bytes != 0 {
            let d = &self.device.driver;
            // Pageable HtoD may return after staging. Until a consumer or
            // explicit observer completes, release through cuMemFree only.
            allocation.state.set(AllocationState::Failed);
            // SAFETY: The allocation exactly fits the borrowed slice. This copy
            // consumes the host data before returning.
            d.check("cuMemcpyHtoD", unsafe {
                (d.upload)(allocation.address, values.as_ptr().cast(), bytes)
            })?;
            self.trace("HtoD", bytes);
            allocation.state.set(AllocationState::Uploading);
        }
        Ok(())
    }

    pub fn bind<T: Element>(self: &Rc<Self>, x: &Tensor<T>) -> Result<Buffer, Error> {
        match &x.data {
            #[cfg(feature = "simt")]
            Storage::Host(values) if self.device.map_i64 && T::DTYPE == "i64" => {
                self.mapped_seed(x.spec(), values, true)
            }
            Storage::Host(values) => Ok(self.upload(values)?.typed(x.spec())),
            Storage::Cuda(buffer) => {
                self.check(buffer, x.spec().layout().byte_range::<T>()?.end)?;
                Ok(buffer.clone())
            }
        }
    }

    #[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
    pub fn output<T: Element>(self: &Rc<Self>, spec: &TensorSpec<T>) -> Result<Buffer, Error> {
        #[cfg(feature = "simt")]
        if self.device.map_i64 && T::DTYPE == "i64" {
            return self.mapped_output(spec);
        }
        Ok(self
            .allocate(spec.layout().byte_range::<T>()?.end)?
            .typed(spec))
    }

    fn check(&self, buffer: &Buffer, bytes: usize) -> Result<(), Error> {
        if !Rc::ptr_eq(&self.device, &buffer.0.stream.device) {
            return Err(Error::Backend(
                "CUDA buffer belongs to a different context".into(),
            ));
        }
        if buffer.0.bytes < bytes {
            return Err(Error::Shape("short CUDA buffer".into()));
        }
        Ok(())
    }

    fn wait(&self) -> Result<(), Error> {
        // SAFETY: The creating context and stream are live.
        self.device.driver.check("cuStreamSynchronize", unsafe {
            (self.device.driver.sync)(self.handle)
        })
    }
}

/// Shared handles denote immutable versions. Ordinary submissions write
/// fresh allocations. Fixed graph replay requires exclusive access to x.
#[derive(Clone)]
pub(super) struct Buffer(Rc<Allocation>);

impl std::fmt::Debug for Buffer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "cuda:{} ({} bytes)", self.ordinal(), self.0.bytes)
    }
}

impl PartialEq for Buffer {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

// Writes with a recorded event are tracked by Allocation::ready. An upload
// has no such event. Failed submissions must never enter the idle pool.
#[derive(Clone, Copy, PartialEq, Eq)]
enum AllocationState {
    Fresh,
    Uploading,
    Uploaded,
    Failed,
}

struct Allocation {
    metadata: StorageInfo,
    stream: Rc<Stream>,
    address: Address,
    bytes: usize,
    ready: Option<Rc<Event>>,
    state: Cell<AllocationState>,
    #[cfg(any(feature = "tensor-ir", feature = "simt"))]
    mapped: Option<Mapping>,
}

impl Allocation {
    fn finish_upload(&self) {
        if self.state.get() == AllocationState::Uploading {
            self.state.set(AllocationState::Uploaded);
        }
    }
}

#[cfg(any(feature = "tensor-ir", feature = "simt"))]
struct Mapping {
    host: Handle,
    // A CPU result is immutable once published. A writable kernel destination
    // (including the zeroed status word) needs its producer event before read.
    read_only: bool,
}

#[cfg(any(feature = "tensor-ir", feature = "simt"))]
impl Stream {
    pub fn mapped_output<T: Element>(
        self: &Rc<Self>,
        spec: &TensorSpec<T>,
    ) -> Result<Buffer, Error> {
        let bytes = spec.layout().byte_range::<T>()?.end;
        let mut result = self.allocate(0)?.typed(spec);
        if bytes == 0 {
            return Ok(result);
        }
        let allocation = Rc::get_mut(&mut result.0).expect("fresh buffer");
        let pooled = cfg!(feature = "simt") && T::DTYPE == "i64";
        #[cfg(feature = "simt")]
        if pooled && !self.device.saw_failure.get() {
            let mut memory = self.device.memory.borrow_mut();
            if let Some((address, host)) = memory.take_mapping(bytes) {
                allocation.bytes = bytes;
                allocation.address = address;
                allocation.mapped = Some(Mapping {
                    host,
                    read_only: false,
                });
                drop(memory);
                self.trace("mapped_reuse", bytes);
                return Ok(result);
            }
        }
        let d = &self.device.driver;
        let mut host = ptr::null_mut();
        // SAFETY: A live output slot receives a pinned allocation with
        // CU_MEMHOSTALLOC_DEVICEMAP. Install its owner before requesting the
        // alias, so a failed mapping still frees the original allocation.
        d.check("cuMemHostAlloc", unsafe {
            (d.host_alloc)(&mut host, bytes, 2)
        })?;
        self.device.memory.borrow_mut().mapped(bytes, pooled);
        // A mapping that fails validation must never enter the idle pool.
        allocation.state.set(AllocationState::Failed);
        allocation.mapped = Some(Mapping {
            host,
            read_only: false,
        });
        allocation.bytes = bytes;
        // SAFETY: The host allocation is live and the target context is
        // current. Do not rely on identical host and device addresses.
        d.check("cuMemHostGetDevicePointer", unsafe {
            (d.host_alias)(&mut allocation.address, host, 0)
        })?;
        if host.is_null()
            || !host.cast::<T>().is_aligned()
            || allocation.address == 0
            || !allocation.address.is_multiple_of(align_of::<T>() as u64)
        {
            return Err(Error::Backend("invalid CUDA host mapping".into()));
        }
        allocation.state.set(AllocationState::Fresh);
        self.trace("mapped_alloc", bytes);
        Ok(result)
    }

    #[cfg(feature = "simt")]
    fn mapped_seed<T: Element>(
        self: &Rc<Self>,
        spec: &TensorSpec<T>,
        values: &[T],
        read_only: bool,
    ) -> Result<Buffer, Error> {
        let mut result = self.mapped_output(spec)?;
        let out = Rc::get_mut(&mut result.0).expect("fresh buffer");
        if out.bytes != size_of_val(values) {
            return Err(Error::Shape("CUDA mapping size mismatch".into()));
        }
        if let Some(mapping) = &mut out.mapped {
            // SAFETY: The fresh, exclusive mapping is aligned for T and spans
            // exactly the input slice. Prior users finished before recycling.
            unsafe {
                ptr::copy_nonoverlapping(values.as_ptr(), mapping.host.cast::<T>(), values.len());
            }
            mapping.read_only = read_only;
            self.trace("mapped_write", out.bytes);
        }
        Ok(result)
    }

    #[cfg(feature = "simt")]
    pub fn simt_status(self: &Rc<Self>) -> Result<Buffer, Error> {
        if self.device.map_i64 {
            // Reinitialize every lease, including one previously used for data.
            // This word is a writable kernel destination until its event fires.
            self.mapped_seed(&TensorSpec::new(&[1])?, &[0_i64], false)
        } else {
            self.upload(&[0_i64])
        }
    }

    #[cfg(feature = "tensor-ir")]
    pub fn execute_mapped(
        self: &Rc<Self>,
        plan: super::Plan<'_, f32>,
    ) -> Result<Tensor<f32>, Error> {
        let mut result = self.mapped_output(plan.output())?;
        let out = Rc::get_mut(&mut result.0).expect("fresh buffer");
        if let Some(mapping) = &mut out.mapped {
            // SAFETY: Exclusive ownership of a fresh, aligned f32 allocation.
            // No device command can access it before publication. A failing
            // plan drops the uninitialized or partially initialized storage.
            let slots = unsafe {
                std::slice::from_raw_parts_mut(
                    mapping.host.cast::<std::mem::MaybeUninit<f32>>(),
                    plan.output().numel(),
                )
            };
            let mut written = 0;
            plan.evaluate(|value| {
                slots[written].write(value);
                written += 1;
            })?;
            if written != slots.len() {
                return Err(Error::Shape("incomplete mapped output".into()));
            }
            mapping.read_only = true;
            self.trace("mapped_write", out.bytes);
        }
        result.publish(plan.output(), true)
    }
}

#[cfg(feature = "tensor-ir")]
impl Tensor<f32> {
    /// Time completion of a resident result without adding a host download.
    pub(super) fn wait_for_result(&self) -> Result<(), Error> {
        let Storage::Cuda(buffer) = &self.data else {
            return Ok(());
        };
        let allocation = &buffer.0;
        if let Some(event) = &allocation.ready {
            event.check(&allocation.stream.device)?;
        }
        let _current = allocation.stream.device.enter()?;
        if let Some(event) = &allocation.ready {
            event.wait(&allocation.stream)
        } else if allocation.bytes == 0 || allocation.mapped.is_some() {
            Ok(())
        } else {
            let d = &allocation.stream.device.driver;
            // SAFETY: cuMemcpyHtoD from pageable memory may return after
            // staging. Wait on the default stream used by that synchronous
            // API in the allocation's live, current context.
            d.check("cuStreamSynchronize(upload)", unsafe {
                (d.sync)(ptr::null_mut())
            })?;
            allocation.finish_upload();
            Ok(())
        }
    }

    /// Only the partitioned executor can borrow a mapped device value.
    /// Ordinary host code still requires an explicit to_cpu.
    pub(super) fn cpu_operand(&self) -> Result<&[f32], Error> {
        let Storage::Cuda(buffer) = &self.data else {
            return self.host_slice();
        };
        let allocation = &buffer.0;
        if self.numel() == 0 {
            self.wait_for_result()?;
            return Ok(&[]);
        }
        let Some(mapping) = &allocation.mapped else {
            return Err(Error::Backend("CPU operand requires a host mapping".into()));
        };
        if let Some(event) = &allocation.ready {
            event.check(&allocation.stream.device)?;
            let _current = allocation.stream.device.enter()?;
            event.wait(&allocation.stream)?;
        } else if !mapping.read_only {
            return Err(Error::Backend("uninitialized host mapping".into()));
        }
        // SAFETY: publish checked the dense f32 extent. A completed producer
        // initialized this aligned allocation. Published versions are immutable
        // and the borrowed tensor retains the allocation for the slice lifetime.
        Ok(unsafe { std::slice::from_raw_parts(mapping.host.cast::<f32>(), self.numel()) })
    }
}

impl Buffer {
    pub(super) fn empty<T: Element>(&self, spec: &TensorSpec<T>) -> Result<Tensor<T>, Error> {
        let stream = &self.0.stream;
        if let Some(event) = &self.0.ready {
            event.check(&stream.device)?;
        }
        stream.allocate(0)?.typed(spec).publish(spec, true)
    }

    fn typed<T: Element>(mut self, spec: &TensorSpec<T>) -> Self {
        let info = &mut Rc::get_mut(&mut self.0).expect("fresh buffer").metadata;
        info.ty = T::DTYPE;
        info.shape = Rc::from(spec.shape());
        info.bytes = spec.numel() * size_of::<T>();
        self
    }

    pub fn address(&self) -> Address {
        self.0.address
    }
    pub fn ordinal(&self) -> i32 {
        self.0.stream.device.ordinal
    }

    pub(super) fn download<T: Element>(&self, out: &mut [T]) -> Result<(), Error> {
        if size_of_val(out) != self.0.bytes {
            return Err(Error::Shape("CUDA download size mismatch".into()));
        }
        let stream = &self.0.stream;
        if let Some(event) = &self.0.ready {
            event.check(&stream.device)?;
        }
        let _current = stream.device.enter()?;
        if let Some(event) = &self.0.ready {
            event.wait(stream)?;
        }
        if out.is_empty() {
            return Ok(());
        }
        #[cfg(feature = "simt")]
        if let Some(mapping) = &self.0.mapped
            && self.0.metadata.ty == "i64"
        {
            if self.0.ready.is_none() && !mapping.read_only {
                return Err(Error::Backend("uninitialized host mapping".into()));
            }
            // SAFETY: The producer completed above or the CPU initialized the
            // entire immutable version. The destination is a separate host
            // slice of the same byte length and all numeric bit patterns fit.
            unsafe {
                ptr::copy_nonoverlapping(
                    mapping.host.cast::<u8>(),
                    out.as_mut_ptr().cast(),
                    self.0.bytes,
                );
            }
            stream.trace("mapped_read", self.0.bytes);
            return Ok(());
        }
        let d = &stream.device.driver;
        // SAFETY: All writes have completed. The slice spans the allocation
        // and sealed numeric elements admit every bit pattern.
        d.check("cuMemcpyDtoH", unsafe {
            (d.download)(out.as_mut_ptr().cast(), self.address(), self.0.bytes)
        })?;
        stream.trace("DtoH", self.0.bytes);
        self.0.finish_upload();
        Ok(())
    }

    pub fn read<T: Element>(&self, spec: &TensorSpec<T>) -> Result<Tensor<T>, Error> {
        let mut result = spec.clone().filled(T::default())?;
        self.download(result.host_mut()?)?;
        Ok(result)
    }

    pub fn publish<T: Element>(
        self,
        spec: &TensorSpec<T>,
        resident: bool,
    ) -> Result<Tensor<T>, Error> {
        if !resident {
            return self.read(spec);
        }
        if spec.layout().byte_range::<T>()?.end != self.0.bytes {
            return Err(Error::Shape("CUDA output size mismatch".into()));
        }
        Ok(Tensor {
            spec: spec.clone(),
            data: Storage::Cuda(self),
        })
    }
}

impl<T: Element> Tensor<T> {
    pub fn to_device(&self, ordinal: i32) -> Result<Self, Error> {
        if let Storage::Cuda(buffer) = &self.data {
            if buffer.ordinal() != ordinal {
                return Err(Error::Backend(
                    "different CUDA devices require an explicit to_cpu transfer".into(),
                ));
            }
            return Ok(self.clone());
        }
        let device = Device::open(ordinal)?;
        let current = device.enter()?;
        current.stream(None)?.bind(self)?.publish(self.spec(), true)
    }
}

/// Resolve the target without touching CUDA or running a compiler. -1 denotes
/// an omitted ordinal. The legacy all-host form stages both boundaries.
#[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
pub(super) fn placement<T: Element>(
    inputs: &[&Tensor<T>],
    initial: Option<&Tensor<T>>,
    ordinal: i32,
    selected: Option<&CudaStream>,
) -> Result<(i32, bool), Error> {
    let source = inputs
        .first()
        .ok_or_else(|| Error::Shape("CUDA launch needs inputs".into()))?
        .device();
    let mut binding = Bindings::new(selected)?;
    for input in inputs.iter().copied().chain(initial) {
        binding.check(input)?;
    }
    launch_device(source, ordinal, selected)
}

/// Check every original argument before compiling, uploading or enqueueing
/// waits. This also covers arguments folded out of the physical signature.
#[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
pub(super) struct Bindings {
    pub source: Option<super::Device>,
    context: Option<Handle>,
}

#[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
impl Bindings {
    pub fn new(stream: Option<&CudaStream>) -> Result<Self, Error> {
        Ok(Self {
            source: None,
            context: stream
                .map(|s| s.get().map(|s| s.device.context))
                .transpose()?,
        })
    }

    pub fn check<T: Element>(&mut self, input: &Tensor<T>) -> Result<(), Error> {
        if self
            .source
            .replace(input.device())
            .is_some_and(|source| source != input.device())
        {
            return Err(Error::Backend(
                "all CUDA inputs and output must be on the same device".into(),
            ));
        }
        let (address, bytes) = match &input.data {
            Storage::Host(values) => (values.as_ptr() as u64, size_of_val(values.as_slice())),
            Storage::Cuda(buffer) => {
                let context = buffer.0.stream.device.context;
                if self.context.replace(context).is_some_and(|c| c != context) {
                    return Err(Error::Backend(
                        "CUDA buffer belongs to a different context".into(),
                    ));
                }
                if let Some(event) = &buffer.0.ready {
                    event.check(&buffer.0.stream.device)?;
                }
                (buffer.address(), buffer.0.bytes)
            }
        };
        let layout = input.spec().layout();
        layout.validate::<T>(bytes, super::Access::Read)?;
        let mut stride = 1i64;
        for (&n, &step) in layout.shape().iter().zip(layout.strides()).rev() {
            if step != stride {
                return Err(Error::Shape("expected dense CUDA strides".into()));
            }
            stride = stride
                .checked_mul(n)
                .ok_or(Error::Overflow("CUDA stride"))?;
        }
        if layout.byte_offset() != 0 || bytes != input.numel() * size_of::<T>() {
            return Err(Error::Shape("expected dense CUDA storage".into()));
        }
        if bytes != 0 && (address == 0 || !address.is_multiple_of(align_of::<T>() as u64)) {
            return Err(Error::Shape("unaligned CUDA argument".into()));
        }
        address
            .checked_add(bytes as u64)
            .ok_or(Error::Overflow("CUDA address range"))?;
        Ok(())
    }
}



#[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
pub(super) fn launch_device(
    source: super::Device,
    ordinal: i32,
    selected: Option<&CudaStream>,
) -> Result<(i32, bool), Error> {
    let stream = selected
        .map(|s| s.get().map(|s| s.device.ordinal))
        .transpose()?;
    let resident = match source {
        super::Device::Cpu => None,
        super::Device::Cuda(n) => Some(n as i32),
    };
    let target = if ordinal == -1 {
        stream.or(resident).unwrap_or(0)
    } else {
        ordinal
    };
    if target < 0 || stream.is_some_and(|s| s != target) || resident.is_some_and(|s| s != target) {
        return Err(Error::Backend(format!(
            "CUDA launch cuda:{target} is incompatible with {source} or its stream"
        )));
    }
    Ok((target, resident.is_some()))
}

struct Work {
    inputs: Vec<Buffer>,
    // Own the loaded module or the TensorIR kernel and its private workspace.
    _resources: Box<dyn std::any::Any>,
}

struct Event {
    handle: Handle,
    ticket: Ticket,
    done: OnceCell<Result<(), Error>>,
    work: RefCell<Option<Work>>,
}

impl Event {
    fn check(&self, device: &Device) -> Result<(), Error> {
        if let Some(status) = self.done.get() {
            return status.clone();
        }
        if device.saw_failure.get()
            && let Some(error) = self.dependency_error()
        {
            return Err(error);
        }
        Ok(())
    }

    fn wait(&self, stream: &Stream) -> Result<(), Error> {
        if let Some(status) = self.done.get() {
            return status.clone();
        }
        let d = &stream.device.driver;
        stream.trace("host_wait", 0);
        // SAFETY: The allocation retains the recorded event and its device.
        let status = d.check("cuEventSynchronize", unsafe { (d.sync_event)(self.handle) });
        self.finish(stream, status)
    }

    fn finish(&self, stream: &Stream, status: Result<(), Error>) -> Result<(), Error> {
        // A later successful synchronization must not overwrite an error
        // already observed on a producer after its consumer was enqueued.
        if let Some(done) = self.done.get() {
            return done.clone();
        }
        let status = self
            .check(&stream.device)
            .and_then(|()| status.map_err(|e| self.ticket.annotate(&stream.device.driver, e)));
        if status.is_err() {
            stream.device.saw_failure.set(true);
        }
        let _ = self.done.set(status.clone());
        self.ticket.retire();
        if status.is_ok() {
            // A completed consumer implies completion of all its producers.
            // Retire the DAG iteratively, without another host wait per edge.
            let mut work = Vec::from_iter(self.work.take());
            while let Some(item) = work.pop() {
                for input in item.inputs {
                    // This command waited for the input, including a staged
                    // upload on another stream. Sibling readers still own it.
                    input.0.finish_upload();
                    if let Some(parent) = &input.0.ready
                        && parent.done.set(Ok(())).is_ok()
                    {
                        parent.ticket.retire();
                        work.extend(parent.work.take());
                    }
                }
            }
        }
        status
    }

    fn dependency_error(&self) -> Option<Error> {
        let mut pending = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut visit = |event: &Event, stack: &mut Vec<Rc<Event>>| {
            if let Some(work) = event.work.borrow().as_ref() {
                for input in work.inputs.iter().rev() {
                    if let Some(parent) = &input.0.ready
                        && seen.insert(Rc::as_ptr(parent))
                    {
                        stack.push(parent.clone());
                    }
                }
            }
        };
        visit(self, &mut pending);
        while let Some(parent) = pending.pop() {
            if let Some(Err(error)) = parent.done.get() {
                return Some(error.clone());
            }
            visit(&parent, &mut pending);
        }
        None
    }

    #[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
    fn depend(&self, producer: &Stream, consumer: &Stream) -> Result<(), Error> {
        if let Some(status) = self.done.get() {
            return status.clone();
        }
        if producer.handle != consumer.handle {
            let d = &consumer.device.driver;
            // SAFETY: The producer event is recorded and retained by the
            // input in the same context until the consuming command completes.
            d.check("cuStreamWaitEvent", unsafe {
                (d.wait_event)(consumer.handle, self.handle, 0)
            })?;
            consumer.trace("wait_event", 0);
        }
        Ok(())
    }
}

impl Drop for Allocation {
    fn drop(&mut self) {
        let Ok(_current) = self.stream.device.enter() else {
            return;
        };
        let d = &self.stream.device.driver;
        if let Some(event) = self.ready.take() {
            let first_observer = event.check(&self.stream.device).is_ok();
            match event.wait(&self.stream) {
                Ok(()) => self.finish_upload(),
                Err(e) => {
                    self.state.set(AllocationState::Failed);
                    let _ = self.stream.wait();
                    if first_observer {
                        eprintln!("{e}");
                    }
                }
            }
            // SAFETY: Last owner. Synchronization preceded release, including
            // when the application discarded the last output without reading.
            if Rc::strong_count(&event) == 1 {
                // SAFETY: All outputs of this command share the event.
                // This is the last reference in the creating context.
                unsafe {
                    (d.destroy_event)(event.handle);
                }
            }
        }
        #[cfg(any(feature = "tensor-ir", feature = "simt"))]
        if let Some(mapping) = &self.mapped {
            let device = &self.stream.device;
            let reusable = cfg!(feature = "simt")
                && self.metadata.ty == "i64"
                && self.state.get() == AllocationState::Fresh
                && !device.saw_failure.get();
            if device.memory.borrow_mut().retire_mapping(
                self.bytes,
                self.address,
                mapping.host,
                reusable,
            ) {
                return;
            }
            // SAFETY: The host pointer owns the allocation. Its device alias
            // has no separate lifetime. All submitted readers have completed.
            unsafe {
                (d.host_free)(mapping.host);
            }
            return;
        }
        if self.bytes != 0 {
            let complete = matches!(
                self.state.get(),
                AllocationState::Fresh | AllocationState::Uploaded
            );
            self.stream
                .device
                .recycle(self.bytes, self.address, complete);
        }
    }
}

impl Stream {
    #[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
    fn after_record(&self, ticket: &Ticket) -> Result<(), Error> {
        ticket.trace(self);
        if self.device.driver.records.sync_after_launch {
            eprintln!(
                "airr.cuda.debug --sync-after-launch submission={} scope=stream reduces concurrency",
                ticket.id
            );
            self.wait()?;
        }
        Ok(())
    }

    #[cfg(feature = "tensor-ir")]
    pub fn submit<R: 'static>(
        &self,
        origin: impl Into<Command>,
        inputs: &[Buffer],
        dest: &mut Buffer,
        resource: R,
        run: impl FnOnce(&mut R) -> Result<(), Error>,
    ) -> Result<(), Error> {
        self.submit_many(origin, inputs, std::slice::from_mut(dest), resource, run)
    }

    #[cfg(any(feature = "tensor-ir", feature = "cutile", feature = "simt"))]
    fn submit_many<R: 'static>(
        &self,
        origin: impl Into<Command>,
        inputs: &[Buffer],
        destinations: &mut [Buffer],
        mut resource: R,
        run: impl FnOnce(&mut R) -> Result<(), Error>,
    ) -> Result<(), Error> {
        if destinations.is_empty() {
            return Err(Error::Shape("CUDA submission needs an output".into()));
        }
        for dest in destinations.iter_mut() {
            if dest.0.stream.handle != self.handle || dest.0.ready.is_some() {
                return Err(Error::Backend(
                    "expected a fresh output on this CUDA stream".into(),
                ));
            }
            #[cfg(any(feature = "tensor-ir", feature = "simt"))]
            if dest.0.mapped.as_ref().is_some_and(|m| m.read_only) {
                return Err(Error::Backend("mapped CPU result is read-only".into()));
            }
            Rc::get_mut(&mut dest.0).ok_or_else(|| {
                Error::Shape("CUDA output overlaps an input or a live version".into())
            })?;
        }
        for input in inputs {
            self.check(input, 0)?;
            if let Some(event) = &input.0.ready {
                event.check(&self.device)?;
            }
        }
        let d = &self.device.driver;
        let ticket = d.records.start(
            self.handle,
            origin.into(),
            inputs
                .iter()
                .chain(destinations.iter())
                .map(|b| b.0.metadata.clone()),
            None,
        );
        let submit = || -> Result<Handle, Error> {
            if self.nonblocking
                && inputs
                    .iter()
                    .chain(destinations.iter())
                    .any(|b| b.0.state.get() == AllocationState::Uploading && b.0.ready.is_none())
            {
                // Pageable HtoD may return after staging on the legacy default
                // stream. An external nonblocking stream has no implicit edge.
                let d = &self.device.driver;
                let mut fence = ptr::null_mut();
                // SAFETY: Both streams share the installed context. Once a wait
                // is enqueued CUDA retains the dependency after event destruction.
                unsafe {
                    d.check("cuEventCreate(upload)", (d.create_event)(&mut fence, 2))?;
                    let result = d
                        .check(
                            "cuEventRecord(upload)",
                            (d.record_event)(fence, ptr::null_mut()),
                        )
                        .and_then(|()| {
                            d.check(
                                "cuStreamWaitEvent(upload)",
                                (d.wait_event)(self.handle, fence, 0),
                            )
                        });
                    (d.destroy_event)(fence);
                    result?;
                }
                self.trace("wait_upload", 0);
            }
            for (i, input) in inputs.iter().enumerate() {
                if let Some(event) = &input.0.ready
                    && !inputs[..i]
                        .iter()
                        .any(|b| b.0.ready.as_ref().is_some_and(|e| Rc::ptr_eq(e, event)))
                {
                    event.depend(&input.0.stream, self)?;
                }
            }
            let mut event = ptr::null_mut();
            // SAFETY: Live output slot. Flag 2 disables timing on a dependency event.
            d.check("cuEventCreate", unsafe { (d.create_event)(&mut event, 2) })?;
            let status = run(&mut resource).and_then(|()| {
                // SAFETY: The command and event are on this stream's device.
                d.check("cuEventRecord", unsafe {
                    (d.record_event)(event, self.handle)
                })?;
                self.after_record(&ticket)
            });
            if let Err(e) = status {
                // A failed submission may already have enqueued work.
                if self.wait().is_err() {
                    self.device.saw_failure.set(true);
                }
                for dest in destinations.iter() {
                    dest.0.state.set(AllocationState::Failed);
                }
                // SAFETY: No work can still use the event after the drain.
                unsafe {
                    (d.destroy_event)(event);
                }
                return Err(e);
            }
            Ok(event)
        };
        let event = submit().map_err(|e| ticket.annotate(d, e))?;
        let ready = Rc::new(Event {
            handle: event,
            ticket,
            done: OnceCell::new(),
            work: RefCell::new(Some(Work {
                inputs: inputs.to_vec(),
                _resources: Box::new(resource),
            })),
        });
        if d.records.sync_after_launch {
            ready.finish(self, Ok(()))?;
        }
        for dest in destinations {
            Rc::get_mut(&mut dest.0)
                .expect("checked fresh output")
                .ready = Some(ready.clone());
        }
        Ok(())
    }
}







/// Explicit diagnostic only. Requires no compiler or TensorIR runtime.
pub fn cuda_smoke(ordinal: i32) -> Result<String, Error> {
    let device = Device::open(ordinal)?;
    let current = device.enter()?;
    let stream = current.stream(None)?;
    let input = [1_f32, 2., 3.];
    let buffer = stream.upload(&input)?;
    stream.wait()?;
    let mut output = [0.; 3];
    buffer.download(&mut output)?;
    if input != output {
        return Err(Error::Backend(format!(
            "CUDA round trip returned {output:?}"
        )));
    }
    let (major, minor) = device.capability;
    Ok(format!("cuda:{ordinal} sm_{major}{minor}  [1, 2, 3]"))
}

#[cfg(feature = "cutile")]
impl Stream {
    pub fn launch_tile(
        self: &Rc<Self>,
        image: &super::tile::TileImage,
        blocks: u32,
        n: i32,
        inputs: &[Buffer],
        output: &mut Buffer,
    ) -> Result<(), Error> {
        if n <= 0 || blocks != (n as u32).div_ceil(image.width) || inputs.len() != image.inputs {
            return Err(Error::Shape(
                "invalid CUDA Tile grid or argument count".into(),
            ));
        }
        let bytes = n as usize * size_of::<f32>();
        for buf in inputs.iter().chain([&*output]) {
            self.check(buf, bytes)?;
        }
        let mut args: Vec<_> = inputs
            .iter()
            .chain([&*output])
            .map(|b| KernelArg::Pointer(b.address()))
            .collect();
        args.push(KernelArg::I32(n));
        // SAFETY: The checked Tile image has one i32 length after its
        // pointers. The checks above cover every allocation and the stream.
        unsafe {
            self.launch(KernelLaunch {
                sources: image.sources.clone(),
                module: self.load_kernel(&image.bytes, c"airr_tile")?,
                blocks: [blocks, 1, 1],
                threads: [1, 1, 1],
                shared_bytes: 0,
                inputs,
                outputs: std::slice::from_mut(output),
                slots: &mut args,
                tails: &[],
            })
        }
    }
}

#[cfg(any(feature = "cutile", feature = "simt"))]
pub(super) enum KernelArg {
    Pointer(u64),
    #[cfg(feature = "cutile")]
    I32(i32),
    I64(i64),
    #[cfg(feature = "simt")]
    F32(f32),
}

#[cfg(any(feature = "cutile", feature = "simt"))]
pub(super) struct KernelLaunch<'a> {
    pub sources: Rc<[&'static str]>,
    pub module: Rc<Module>,
    pub blocks: [u32; 3],
    pub threads: [u32; 3],
    pub shared_bytes: u32,
    pub inputs: &'a [Buffer],
    pub outputs: &'a mut [Buffer],
    pub slots: &'a mut [KernelArg],
    pub tails: &'a [(usize, Buffer, usize)],
}

#[cfg(any(feature = "cutile", feature = "simt"))]
pub(super) struct Module {
    symbol: &'static CStr,
    device: Rc<Device>,
    handle: Handle,
    function: Handle,
}
#[cfg(any(feature = "cutile", feature = "simt"))]
impl Drop for Module {
    fn drop(&mut self) {
        if let Ok(_current) = self.device.enter() {
            // SAFETY: Owned until lookup failure or completion of the launch.
            unsafe {
                (self.device.driver.unload_module)(self.handle);
            }
        }
    }
}

#[cfg(any(feature = "cutile", feature = "simt"))]
impl Stream {
    pub(super) fn load_kernel(
        &self,
        image: &super::cache::Image,
        symbol: &'static CStr,
    ) -> Result<Rc<Module>, Error> {
        let d = &self.device.driver;
        use super::cache::{self, Cache, Image};
        thread_local! {
            static MODULES: Cache<(Handle, Image, &'static CStr), Module> = const { Cache::new() };
        }
        MODULES.with(|modules| {
            modules.get((self.device.context, image.clone(), symbol), || {
                let mut handle = ptr::null_mut();
                // SAFETY: The selected compiler produced a complete device image.
                d.check("cuModuleLoadData", unsafe {
                    (d.load_module)(&mut handle, image.as_ptr().cast())
                })?;
                let mut module = Module {
                    symbol,
                    device: self.device.clone(),
                    handle,
                    function: ptr::null_mut(),
                };
                // SAFETY: The loaded module owns this function and the symbol is NUL terminated.
                d.check("cuModuleGetFunction", unsafe {
                    (d.get_function)(&mut module.function, handle, symbol.as_ptr())
                })?;
                cache::trace("load", symbol.to_str().unwrap());
                Ok(module)
            })
        })
    }

    /// # Safety
    /// The image must match the typed argument slots. Each address must
    /// belong to an input or fresh output covering the full access domain.
    pub(super) unsafe fn launch(self: &Rc<Self>, launch: KernelLaunch<'_>) -> Result<(), Error> {
        // SAFETY: Forward the validated image, slots and output ranges unchanged.
        unsafe { self.launch_inner(launch, None) }
    }

    /// # Safety
    /// As for launch. The sole destination is filled with one byte pattern before
    /// any atomic update, under the same dependency and completion event.
    #[cfg(feature = "cutile")]
    pub(super) unsafe fn launch_filled(
        self: &Rc<Self>,
        launch: KernelLaunch<'_>,
        byte: u8,
    ) -> Result<(), Error> {
        let [dst] = &*launch.outputs else {
            return Err(Error::Shape("expected one CUDA counter buffer".into()));
        };
        if !launch.tails.is_empty() || dst.0.bytes == 0 {
            return Err(Error::Shape("expected fresh nonempty CUDA counters".into()));
        }
        let clear = (dst.address(), dst.0.bytes, byte);
        // SAFETY: The range is the full fresh buffer owned by this launch.
        unsafe { self.launch_inner(launch, Some(clear)) }
    }

    unsafe fn launch_inner(
        self: &Rc<Self>,
        launch: KernelLaunch<'_>,
        _clear: Option<(Address, usize, u8)>,
    ) -> Result<(), Error> {
        let KernelLaunch {
            sources,
            module,
            blocks,
            threads,
            shared_bytes,
            inputs,
            outputs,
            slots,
            tails,
        } = launch;
        if !Rc::ptr_eq(&self.device, &module.device) {
            return Err(Error::Backend(
                "CUDA kernel belongs to a different device".into(),
            ));
        }
        let d = &self.device.driver;
        let symbol = module.symbol;
        let function = module.function;
        let mut args: Vec<Handle> = slots
            .iter_mut()
            .map(|arg| match arg {
                KernelArg::Pointer(p) => ptr::from_mut(p).cast(),
                #[cfg(feature = "cutile")]
                KernelArg::I32(n) => ptr::from_mut(n).cast(),
                KernelArg::I64(n) => ptr::from_mut(n).cast(),
                #[cfg(feature = "simt")]
                KernelArg::F32(f) => ptr::from_mut(f).cast(),
            })
            .collect();
        let dependencies: Vec<_> = inputs
            .iter()
            .chain(tails.iter().map(|(_, old, _)| old))
            .cloned()
            .collect();
        let mut copies = Vec::new();
        for (index, old, start) in tails {
            let output = outputs
                .get(*index)
                .ok_or_else(|| Error::Shape("unknown SIMT output".into()))?;
            if old.0.bytes != output.0.bytes || *start > output.0.bytes {
                return Err(Error::Shape("SIMT output tail exceeds allocation".into()));
            }
            copies.push((
                output.address() + *start as u64,
                old.address() + *start as u64,
                output.0.bytes - *start,
            ));
        }
        // Without published buffers the event still has to retain the module
        // and inputs. A zero-byte owner needs no memory or kernel argument.
        let wait = outputs.is_empty();
        let mut completion;
        let outputs = if wait {
            completion = self.allocate(0)?;
            std::slice::from_mut(&mut completion)
        } else {
            outputs
        };
        self.submit_many(
            Command {
                symbol: symbol.to_str().unwrap(),
                dims: Some((blocks, threads, shared_bytes)),
                sources,
            },
            &dependencies,
            outputs,
            module,
            |_| {
                #[cfg(feature = "cutile")]
                if let Some((dest, bytes, byte)) = _clear {
                    // SAFETY: submit_many validated exclusive access to this
                    // fresh destination and retains it through the launch.
                    d.check("cuMemsetD8Async", unsafe {
                        (d.clear)(dest, byte, bytes, self.handle)
                    })?;
                    self.trace("memset", bytes);
                }
                for (dest, source, bytes) in copies {
                    // SAFETY: Equal-size disjoint allocations cover the validated
                    // suffix and are retained through completion of this command.
                    d.check("cuMemcpyDtoDAsync", unsafe {
                        (d.copy)(dest, source, bytes, self.handle)
                    })?;
                    self.trace("DtoD", bytes);
                }
                // SAFETY: The checked slots match the live module and the
                // submission holds every buffer until its event completes.
                unsafe { self.enqueue(function, blocks, threads, shared_bytes, &mut args) }
            },
        )?;
        if wait {
            outputs[0]
                .0
                .ready
                .as_ref()
                .expect("submitted event")
                .wait(self)?;
        }
        Ok(())
    }

    /// # Safety
    /// Call in the owning context with the verified function ABI, valid
    /// dimensions, and buffers retained through completion or graph release.
    unsafe fn enqueue(
        &self,
        function: Handle,
        blocks: [u32; 3],
        threads: [u32; 3],
        shared_bytes: u32,
        args: &mut [Handle],
    ) -> Result<(), Error> {
        let d = &self.device.driver;
        // SAFETY: CUDA copies each parameter from its aligned slot during
        // launch. The caller guarantees the module, ABI and buffer lifetimes.
        d.check("cuLaunchKernel", unsafe {
            (d.launch)(
                function,
                blocks[0],
                blocks[1],
                blocks[2],
                threads[0],
                threads[1],
                threads[2],
                shared_bytes,
                self.handle,
                if args.is_empty() {
                    ptr::null_mut()
                } else {
                    args.as_mut_ptr()
                },
                ptr::null_mut(),
            )
        })
    }
}
