//! NVIDIA TensorIR 0.2.0. Compile out of process. Only the eight artifact
//! and runtime functions from tensor_ir-c/TensorIR.h enter the Rust host.
use super::{Element, Error, Fp16, Tensor, TensorSpec, cache, cuda, tool};
use libloading::Library;
use std::{cell::Cell, env, ffi::c_void, path::PathBuf, ptr, rc::Rc, sync::OnceLock};

type Spec = TensorSpec<f32>;
type Ptr = *mut c_void;
type Callback = unsafe extern "C" fn(Str, Ptr);

fn failure(message: impl std::fmt::Display) -> Error {
    Error::Backend(format!("TensorIR: {message}"))
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Handle {
    ptr: Ptr,
}

#[repr(C)]
struct Logical {
    value: i8,
}

impl Logical {
    fn check_device(
        self,
        device: Option<&cuda::Device>,
        operation: &str,
        detail: String,
    ) -> Result<(), Error> {
        if self.value == 0
            && let Some(device) = device
        {
            return Err(device.tensor_ir_failure(operation, self.value, detail));
        }
        self.check(operation, detail)
    }

    fn check(self, operation: &str, detail: String) -> Result<(), Error> {
        if self.value == 0 {
            Err(failure(format!("{operation}: {detail}")))
        } else {
            Ok(())
        }
    }
}

#[repr(C)]
struct Str {
    data: *const u8,
    length: usize,
}

impl From<&[u8]> for Str {
    fn from(bytes: &[u8]) -> Self {
        Self {
            data: bytes.as_ptr(),
            length: bytes.len(),
        }
    }
}

unsafe extern "C" fn append(text: Str, user: Ptr) {
    if text.length == 0 {
        return;
    }
    // SAFETY: Each synchronous C call below supplies a unique live String
    // and guarantees a readable diagnostic slice for this callback's duration.
    unsafe {
        let bytes = std::slice::from_raw_parts(text.data, text.length);
        (*user.cast::<String>()).push_str(&String::from_utf8_lossy(bytes));
    }
}

fn sink(s: &mut String) -> Ptr {
    ptr::from_mut(s).cast()
}

// MlirTensorIRTensorView is the largest, most aligned member of the argument
// union on arm64. Even a rank-zero Tensor is passed as a view, never by value.
#[repr(C)]
struct View {
    data: Ptr,
    rank: i32,
    shape: *const i64,
    strides: *const i64,
    element_type: i32,
}

#[repr(C)]
struct Argument {
    kind: i32,
    tensor: View,
}

const _: () = assert!(size_of::<Argument>() == 48 && align_of::<Argument>() == 8);

impl Argument {
    fn tensor<T: Element>(spec: &TensorSpec<T>, buffer: &cuda::Buffer) -> Result<Self, Error> {
        Ok(Self {
            kind: 2, // MlirTensorIRArgumentKindTensor
            tensor: View {
                data: buffer.address() as Ptr,
                rank: i32::try_from(spec.ndim()).map_err(|_| Error::Overflow("TensorIR rank"))?,
                shape: spec.shape().as_ptr(),
                strides: spec.strides().as_ptr(),
                element_type: match T::DTYPE {
                    "FP16" => 1, // MlirTensorIRElementTypeF16
                    "f32" => 3, // MlirTensorIRElementTypeF32
                    _ => return Err(failure("unsupported TensorIR element type")),
                },
            },
        })
    }
}

#[derive(Clone, Copy)]
pub(super) enum Input<'a> {
    Half(&'a Tensor<Fp16>),
    Float(&'a Tensor<f32>),
}

fn prepare<T: Element>(stream: &Rc<cuda::Stream>, input: &Tensor<T>) -> Result<(cuda::Buffer, Argument), Error> {
    let buffer = match &input.data {
        super::Storage::Host(_) => stream.output(input.spec())?,
        super::Storage::Cuda(_) => stream.bind(input)?,
    };
    let arg = Argument::tensor(input.spec(), &buffer)?;
    Ok((buffer, arg))
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Packed<'a> {
    args: *const Argument,
    count: usize,
    _borrow: std::marker::PhantomData<&'a [Argument]>,
}

macro_rules! runtime {
    ($($field:ident: $symbol:literal ($($arg:ty),*) -> $ret:ty),* $(,)?) => {
        struct Api {
            _library: Library,
            $($field: unsafe extern "C" fn($($arg),*) -> $ret,)*
        }

        impl Api {
            fn open() -> Result<Self, Error> {
                let path = env::var_os("AIRR_TENSOR_IR_RUNTIME").map(PathBuf::from)
                    .filter(|path| path.is_absolute())
                    .ok_or_else(|| failure("set AIRR_TENSOR_IR_RUNTIME to the absolute path from airr gpu build-tensor-ir-runtime"))?;
                // SAFETY: Explicitly selected, trusted TensorIR C runtime.
                // Keep it loaded for the lifetime of every derived handle.
                let library = unsafe { Library::new(&path) }
                    .map_err(|e| failure(format!("{}: {e}", path.display())))?;
                Ok(Self {
                    // SAFETY: Symbol types below match the 0.2.0 C header.
                    $($field: *unsafe { library.get($symbol.as_bytes()) }
                        .map_err(|e| failure(format!("{}: {e}", $symbol)))?,)*
                    _library: library,
                })
            }
        }
    };
}

runtime! {
    deserialize: "mlirTensorIRArtifactDeserialize"(Str, Callback, Ptr) -> Handle,
    release: "mlirTensorIRArtifactDestroy"(Handle) -> (),
    create: "mlirTensorIRArtifactCreateRuntimeKernel"(Handle, Str, Callback, Ptr) -> Handle,
    check: "mlirTensorIRRuntimeKernelCheckSupport"(Handle, Packed<'_>, *mut bool, Callback, Ptr, Callback, Ptr) -> Logical,
    load: "mlirTensorIRRuntimeKernelLoad"(Handle, Callback, Ptr) -> Logical,
    size: "mlirTensorIRRuntimeKernelGetLaunchStorageSize"(Handle) -> usize,
    launch: "mlirTensorIRRuntimeKernelLaunch"(Handle, Packed<'_>, Ptr, usize, Ptr, Callback, Ptr) -> Logical,
    destroy: "mlirTensorIRRuntimeKernelDestroy"(Handle, Callback, Ptr) -> Logical,
}

impl Api {
    fn get() -> Result<&'static Self, Error> {
        static API: OnceLock<Result<Api, Error>> = OnceLock::new();
        API.get_or_init(Api::open).as_ref().map_err(Clone::clone)
    }

    fn check_support<'a>(
        &self,
        kernel: Handle,
        arguments: &'a [Argument],
    ) -> Result<Packed<'a>, Error> {
        let packed = Packed {
            args: arguments.as_ptr(),
            count: arguments.len(),
            _borrow: std::marker::PhantomData,
        };
        let (mut reason, mut detail, mut supported) = (String::new(), String::new(), false);
        // SAFETY: CheckSupport borrows the array and view metadata only
        // for this call and writes to the boolean and callback strings.
        // Device memory is not accessed, even with no current context.
        unsafe {
            (self.check)(
                kernel,
                packed,
                &mut supported,
                append,
                sink(&mut reason),
                append,
                sink(&mut detail),
            )
        }
        .check("CheckSupport", detail)?;
        if !supported {
            return Err(failure(format!("unsupported arguments for main: {reason}")));
        }
        Ok(packed)
    }
}

fn compile(hlo: &str) -> Result<cache::Image, Error> {
    let bin = env::var_os("AIRR_TENSOR_IR_BUILD")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .ok_or_else(|| failure("set AIRR_TENSOR_IR_BUILD to an absolute TensorIR build directory"))?
        .join("bin");
    let tools = [
        bin.join("tensor_ir-opt"),
        bin.join("tensor_ir-compiler"),
        "tileiras".into(),
    ];
    cache::image("tensor_ir-sm_121a", "cubin", &tools, hlo, || {
        build(hlo, &bin)
    })
}

fn build(hlo: &str, bin: &std::path::Path) -> Result<Vec<u8>, Error> {
    let graph = tool(
        bin.join("tensor_ir-opt"),
        &["--convert-stablehlo-to-tensor-ir"],
        hlo.as_bytes(),
    )
    .map_err(failure)?
    .stdout;
    let text = std::str::from_utf8(&graph).map_err(failure)?;
    // The pinned converter drops dot precision attributes. Its f32 matmul
    // defaults to IEEE. Never accept an explicit reduced-precision override.
    if !text.contains("nv_tensor_ir.graph @main(") || text.contains("tf32") {
        return Err(failure(
            "expected nv_tensor_ir.graph @main without TF32",
        ));
    }
    cache::dump_ir("tensor_ir", &graph)?;
    let artifact = tool(
        bin.join("tensor_ir-compiler"),
        &[
            "--kernel-target=sm_121a",
            "--bytecode-version=13.4",
            "--artifact-kind=cubin",
            "--report=/dev/stderr",
            "-o",
            "-",
        ],
        &graph,
    )
    .map_err(failure)?;
    let report = String::from_utf8_lossy(&artifact.stderr);
    if !report.contains("\"device_image\": \"cubin\"") {
        return Err(failure(format!(
            "expected sm_121a CUBIN from tileiras: {report}"
        )));
    }
    Ok(artifact.stdout)
}

struct Kernel {
    device: Option<Rc<cuda::Device>>,
    api: &'static Api,
    handle: Handle,
    loaded: Cell<bool>,
    workspace_words: usize,
}

impl Kernel {
    fn new(api: &'static Api, bytes: &[u8]) -> Result<Self, Error> {
        let mut detail = String::new();
        // SAFETY: Deserialize borrows the complete .tir only for this call.
        // On success the kernel shares ownership of the immutable artifact.
        let handle = unsafe {
            let artifact = (api.deserialize)(bytes.into(), append, sink(&mut detail));
            if artifact.ptr.is_null() {
                return Err(failure(format!("ArtifactDeserialize: {detail}")));
            }
            let handle = (api.create)(
                artifact,
                b"main".as_slice().into(),
                append,
                sink(&mut detail),
            );
            (api.release)(artifact);
            handle
        };
        if handle.ptr.is_null() {
            return Err(failure(format!("CreateRuntimeKernel(main): {detail}")));
        }
        // SAFETY: The newly created kernel owns its host entrypoint.
        let bytes = unsafe { (api.size)(handle) };
        Ok(Self {
            device: None,
            api,
            handle,
            loaded: Cell::new(false),
            workspace_words: bytes.div_ceil(size_of::<u64>()),
        })
    }

    fn load(&self) -> Result<(), Error> {
        if !self.loaded.get() {
            let mut detail = String::new();
            // SAFETY: The owning GPU context is current, and the Rc-backed
            // kernel is thread-local and exclusively borrowed for submission.
            unsafe { (self.api.load)(self.handle, append, sink(&mut detail)) }.check_device(
                self.device.as_deref(),
                "Load(main, sm_121a)",
                detail,
            )?;
            self.loaded.set(true);
            cache::trace("load", "tensor_ir");
        }
        Ok(())
    }

    fn submit(
        &self,
        packed: Packed<'_>,
        stream: &cuda::Stream,
        storage: &mut [u64],
    ) -> Result<(), Error> {
        self.load()?;
        let mut detail = String::new();
        // SAFETY: Workspace is pointer-aligned and sized by the runtime. The
        // stream and checked argument buffers survive even a partial launch.
        let result = unsafe {
            (self.api.launch)(
                self.handle,
                packed,
                storage.as_mut_ptr().cast(),
                size_of_val(storage),
                stream.handle,
                append,
                sink(&mut detail),
            )
        };
        result.check_device(self.device.as_deref(), "Launch(main)", detail)
    }
}

impl Drop for Kernel {
    fn drop(&mut self) {
        // The last owner may be a cache entry or a completed submission.
        // Offline support checks never bind a device.
        let _current = self.device.as_ref().map(|device| device.enter());
        let mut detail = String::new();
        // SAFETY: Sole owner. All submitted work has been awaited.
        let status = unsafe { (self.api.destroy)(self.handle, append, sink(&mut detail)) };
        if let Err(e) = status.check("Destroy(main)", detail) {
            eprintln!("{e}");
        }
    }
}

// Graph ownership extends past capture and every outstanding replay.
// Keep independent launch storage per node, even when both share one kernel.
#[cfg(feature = "simt")]
pub(super) struct Captured {
    kernel: Rc<Kernel>,
    storage: cuda::LaunchStorage,
}

#[cfg(feature = "simt")]
impl Captured {
    pub fn record(
        &mut self,
        stream: &cuda::Stream,
        spec: &Spec,
        src: &cuda::Buffer,
        dst: &cuda::Buffer,
    ) -> Result<(), Error> {
        let args = [Argument::tensor(spec, src)?, Argument::tensor(spec, dst)?];
        let packed = self.kernel.api.check_support(self.kernel.handle, &args)?;
        self.kernel.submit(packed, stream, &mut self.storage.words)
    }
}

pub(super) struct Gpu {
    sources: Rc<[&'static str]>,
    device: Rc<cuda::Device>,
    kernel: Option<Rc<Kernel>>,
}

impl Gpu {
    #[cfg(feature = "simt")]
    pub fn capture_check(
        &self,
        device: &Rc<cuda::Device>,
        spec: &Spec,
        src: &cuda::Buffer,
        dst: &cuda::Buffer,
    ) -> Result<(), Error> {
        if !Rc::ptr_eq(&self.device, device) {
            return Err(failure("CUDA Graph TensorIR context mismatch"));
        }
        let kernel = self
            .kernel
            .as_ref()
            .ok_or_else(|| failure("missing TensorIR kernel"))?;
        let args = [Argument::tensor(spec, src)?, Argument::tensor(spec, dst)?];
        kernel.api.check_support(kernel.handle, &args)?;
        Ok(())
    }

    #[cfg(feature = "simt")]
    pub fn prepare_capture(&self, device: &Rc<cuda::Device>) -> Result<Captured, Error> {
        if !Rc::ptr_eq(&self.device, device) {
            return Err(failure("CUDA Graph TensorIR context mismatch"));
        }
        let kernel = self
            .kernel
            .as_ref()
            .ok_or_else(|| failure("missing TensorIR kernel"))?;
        kernel.load()?;
        let storage = cuda::LaunchStorage::new(device, kernel.workspace_words)?;
        Ok(Captured {
            kernel: kernel.clone(),
            storage,
        })
    }

    pub fn ordinal(&self) -> i32 {
        self.device.ordinal
    }

    pub fn compile(
        ordinal: i32,
        hlo: Option<&str>,
        sources: Rc<[&'static str]>,
    ) -> Result<Self, Error> {
        let api = Api::get()?;
        let device = cuda::Device::open(ordinal).map_err(|e| e.cuda_detail("TensorIR".into()))?;
        if device.capability != (12, 1) {
            return Err(failure(format!(
                "cuda:{ordinal} has compute {:?}, expected sm_121a",
                device.capability
            )));
        }
        let kernel = match hlo {
            Some(hlo) => {
                thread_local! {
                    static KERNELS: cache::Cache<(*mut c_void, cache::Image), Kernel> = const { cache::Cache::new() };
                }
                let image = compile(hlo)?;
                Some(KERNELS.with(|kernels| {
                    kernels.get((device.context, image.clone()), || {
                        let mut kernel = Kernel::new(api, &image)?;
                        kernel.device = Some(device.clone());
                        Ok(kernel)
                    })
                })?)
            }
            None => None,
        };
        Ok(Self {
            device,
            kernel,
            sources,
        })
    }

    pub fn launch<'a>(
        &self,
        inputs: impl ExactSizeIterator<Item = &'a Tensor<f32>>,
        output: &Spec,
        selected: Option<&cuda::CudaStream>,
        mapped: bool,
    ) -> Result<cuda::Buffer, Error> {
        self.launch_typed(inputs.map(Input::Float), output, selected, mapped)
    }

    pub fn launch_typed<'a>(
        &self,
        inputs: impl ExactSizeIterator<Item = Input<'a>>,
        output: &Spec,
        selected: Option<&cuda::CudaStream>,
        mapped: bool,
    ) -> Result<cuda::Buffer, Error> {
        let current = self.device.enter()?;
        let stream = current.stream(selected)?;
        let mut dest = if mapped {
            stream.mapped_output(output)?
        } else {
            stream.output(output)?
        };
        let Some(kernel) = &self.kernel else {
            if output.numel() != 0 {
                return Err(failure("nonempty output requires a kernel"));
            }
            return Ok(dest);
        };
        let mut buffers = Vec::with_capacity(inputs.len());
        let mut uploads = Vec::with_capacity(inputs.len());
        let mut args = Vec::with_capacity(inputs.len() + 1);
        for input in inputs {
            let (buffer, arg) = match input {
                Input::Half(x) => prepare(&stream, x)?,
                Input::Float(x) => prepare(&stream, x)?,
            };
            uploads.push(input);
            args.push(arg);
            buffers.push(buffer);
        }
        args.push(Argument::tensor(output, &dest)?);
        // Check real addresses before any upload or cross-stream wait.
        // The arguments and all view metadata live through the synchronous launch.
        let packed = kernel.api.check_support(kernel.handle, &args)?;
        let work = (
            kernel.clone(),
            cuda::LaunchStorage::new(&self.device, kernel.workspace_words)?,
        );
        for (buffer, input) in buffers.iter_mut().zip(uploads) {
            match input {
                Input::Half(x) if x.device() == super::Device::Cpu => stream.upload_into(buffer, x.host_slice()?)?,
                Input::Float(x) if x.device() == super::Device::Cpu => stream.upload_into(buffer, x.host_slice()?)?,
                _ => (),
            }
        }
        stream.submit(
            cuda::Command {
                symbol: "tensor_ir",
                sources: self.sources.clone(),
                ..Default::default()
            },
            &buffers,
            &mut dest,
            work,
            |(kernel, storage)| kernel.submit(packed, &stream, &mut storage.words),
        )?;
        Ok(dest)
    }
}
