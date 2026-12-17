//! Optional single-device XLA execution. Only the C plugin is loaded in
//! process. The two StableHLO tools use their own LLVM in child processes.
#[allow(
    non_camel_case_types,
    non_upper_case_globals,
    non_snake_case,
    dead_code
)]
#[path = "pjrt_abi.rs"]
mod abi;
use super::{Error, Tensor, TensorSpec};
use abi::*;
use libloading::Library;
use std::{path::PathBuf, ptr, sync::OnceLock};

fn failure(message: impl std::fmt::Display) -> Error {
    Error::Backend(format!("PJRT: {message}"))
}

// C struct_size ends at the final field, excluding any trailing padding.
macro_rules! args {
    ($ty:ident, $size:ident $(, $field:ident: $value:expr)* $(,)?) => {{
        // SAFETY: Used only for PJRT C argument records, for which zero
        // initializes optional pointers, scalar flags and output slots.
        let empty: $ty = unsafe { std::mem::zeroed() };
        $ty { struct_size: $size as usize, $($field: $value,)* ..empty }
    }};
}

impl PJRT_Api {
    fn check(&self, name: &str, error: *mut PJRT_Error) -> Result<(), Error> {
        if error.is_null() {
            return Ok(());
        }
        let mut message =
            args!(PJRT_Error_Message_Args, PJRT_Error_Message_Args_STRUCT_SIZE, error: error);
        let mut release =
            args!(PJRT_Error_Destroy_Args, PJRT_Error_Destroy_Args_STRUCT_SIZE, error: error);
        // SAFETY: The error belongs to this API. Its message is copied before
        // releasing the handle. Both functions are checked at plugin load.
        let detail = unsafe {
            self.PJRT_Error_Message.unwrap()(&mut message);
            let detail = if message.message.is_null() {
                "unspecified error".into()
            } else {
                String::from_utf8_lossy(std::slice::from_raw_parts(
                    message.message.cast(),
                    message.message_size,
                ))
                .into_owned()
            };
            self.PJRT_Error_Destroy.unwrap()(&mut release);
            detail
        };
        Err(failure(format!("{name}: {detail}")))
    }
}

macro_rules! call {
    ($api:expr, $method:ident, $args:ident) => {{
        let api = $api;
        // SAFETY: The ABI prefix and entry points were checked at load.
        // Each typed record is live for this call and asynchronous transfers
        // retain their backing storage until the associated event is awaited.
        let error = unsafe { api.$method.unwrap()(&mut $args) };
        api.check(stringify!($method), error)
    }};
}

type GetApi = unsafe extern "C" fn() -> *const PJRT_Api;

struct Plugin {
    _library: Library,
    get: GetApi,
    target: String,
}

#[derive(Clone, Copy)]
pub(super) enum Target {
    Cpu,
    Cuda(i32),
    Tpu(i32),
}

impl Target {
    fn platform(self) -> &'static str {
        match self {
            Self::Cpu => "CPU",
            Self::Cuda(_) => "CUDA",
            Self::Tpu(_) => "TPU",
        }
    }

    fn plugin(self) -> Result<&'static Plugin, Error> {
        static CPU: OnceLock<Result<Plugin, Error>> = OnceLock::new();
        static CUDA: OnceLock<Result<Plugin, Error>> = OnceLock::new();
        static TPU: OnceLock<Result<Plugin, Error>> = OnceLock::new();
        let slot = match self {
            Self::Cpu => &CPU,
            Self::Cuda(_) => &CUDA,
            Self::Tpu(_) => &TPU,
        };
        slot.get_or_init(|| Plugin::load(self.platform()))
            .as_ref()
            .map_err(Clone::clone)
    }
}

impl Plugin {
    fn load(platform: &str) -> Result<Self, Error> {
        let var = format!("AIRR_PJRT_{platform}_PLUGIN");
        let path = std::env::var_os(&var)
            .map(PathBuf::from)
            .ok_or_else(|| failure(format!("set {var} to the {platform} plugin .so")))?;
        if !path.is_absolute() {
            return Err(failure(format!("{var} requires an absolute path")));
        }
        // SAFETY: The user selects a trusted PJRT plugin explicitly.
        // GetPjrtApi returns a process-lifetime table. Keep the library loaded
        // for its entire lifetime, including XLA threads and destructors.
        let (library, get, api) = unsafe {
            let library =
                Library::new(&path).map_err(|e| failure(format!("{}: {e}", path.display())))?;
            let get = *library.get::<GetApi>(b"GetPjrtApi").map_err(failure)?;
            let raw = get();
            if raw.is_null() || (*raw).struct_size < size_of::<PJRT_Api>() {
                return Err(failure("missing or truncated PJRT API table"));
            }
            (library, get, &*raw)
        };
        let version = &api.pjrt_api_version;
        if version.major_version != PJRT_API_MAJOR as i32
            || version.minor_version < PJRT_API_MINOR as i32
        {
            return Err(failure(format!(
                "unsupported PJRT API {}.{} (expected major {PJRT_API_MAJOR}, minor >= {PJRT_API_MINOR})",
                version.major_version, version.minor_version
            )));
        }
        macro_rules! require {
            ($($name:ident),*) => { $(if api.$name.is_none() {
                return Err(failure(concat!("missing ", stringify!($name))));
            })* };
        }
        require!(
            PJRT_Error_Message,
            PJRT_Error_Destroy,
            PJRT_Plugin_Initialize,
            PJRT_Plugin_Attributes,
            PJRT_Client_Create,
            PJRT_Client_Destroy,
            PJRT_Client_PlatformName,
            PJRT_Client_AddressableDevices,
            PJRT_Client_Compile,
            PJRT_Client_BufferFromHostBuffer,
            PJRT_Device_GetDescription,
            PJRT_DeviceDescription_Id,
            PJRT_DeviceDescription_Kind,
            PJRT_Device_LocalHardwareId,
            PJRT_LoadedExecutable_AddressableDevices,
            PJRT_Buffer_Device,
            PJRT_LoadedExecutable_Destroy,
            PJRT_LoadedExecutable_Execute,
            PJRT_Event_Destroy,
            PJRT_Event_Await,
            PJRT_Buffer_Destroy,
            PJRT_Buffer_ElementType,
            PJRT_Buffer_Dimensions,
            PJRT_Buffer_ToHostBuffer
        );
        let mut init = args!(
            PJRT_Plugin_Initialize_Args,
            PJRT_Plugin_Initialize_Args_STRUCT_SIZE
        );
        call!(api, PJRT_Plugin_Initialize, init)?;
        let mut info = args!(
            PJRT_Plugin_Attributes_Args,
            PJRT_Plugin_Attributes_Args_STRUCT_SIZE
        );
        call!(api, PJRT_Plugin_Attributes, info)?;
        if !info.attributes.is_null() {
            // SAFETY: PJRT owns this array and all nested values for the
            // process lifetime. Check the type tag and arity before union access.
            let attrs = unsafe { std::slice::from_raw_parts(info.attributes, info.num_attributes) };
            for a in attrs {
                if a.type_ != PJRT_NamedValue_kInt64List || a.value_size != 3 || a.name.is_null() {
                    continue;
                }
                // SAFETY: Attribute buffers are borrowed from the live plugin.
                let name = unsafe { std::slice::from_raw_parts(a.name.cast::<u8>(), a.name_size) };
                if name != b"stablehlo_current_version" {
                    continue;
                }
                // SAFETY: The tag above selects a list of exactly three i64s.
                let values = unsafe {
                    a.__bindgen_anon_1
                        .int64_array_value
                        .cast::<[i64; 3]>()
                        .as_ref()
                };
                if let Some([a, b, c]) = values {
                    return Ok(Self {
                        _library: library,
                        get,
                        target: format!("{a}.{b}.{c}"),
                    });
                }
            }
        }
        Err(failure("missing stablehlo_current_version"))
    }
}

// XLA CompileOptionsProto.executable_build_options. Bind one replica and
// one partition to the PJRT global ID, which can differ from the local ordinal.
// All nested messages here are shorter than 128 bytes.
fn compile_options(mut global: u32) -> Vec<u8> {
    let mut id = Vec::new();
    while global >= 128 {
        id.push((global as u8) | 0x80);
        global >>= 7;
    }
    id.push(global as u8);
    let n = id.len() as u8;
    let mut bytes = vec![
        0x1a,
        14 + n,
        0x20,
        1,
        0x28,
        1, // executable_build_options, replicas and partitions
        0x4a,
        8 + n,
        0x08,
        1,
        0x10,
        1, // device_assignment, replica and computation counts
        0x1a,
        2 + n,
        0x0a,
        n, // computation_devices[0].replica_device_ids
    ];
    bytes.extend(id);
    bytes
}

pub(super) struct Program {
    api: &'static PJRT_Api,
    client: *mut PJRT_Client,
    device: *mut PJRT_Device,
    executable: *mut PJRT_LoadedExecutable,
    pub description: String,
}

impl Program {
    pub(super) fn compile(text: &str, target: Target) -> Result<Self, Error> {
        Self::build(text, target)
            .map_err(|e| Error::Backend(format!("XLA {}: {e}", target.platform())))
    }

    fn build(text: &str, target: Target) -> Result<Self, Error> {
        let plugin = target.plugin()?;
        // SAFETY: Each target retains its library for the process lifetime.
        // GetPjrtApi returns the immutable table checked at initialization.
        let api = unsafe { &*(plugin.get)() };
        super::tool("stablehlo-opt", &["-o", "/dev/null"], text.as_bytes()).map_err(failure)?;
        let mut bytes = super::tool(
            "stablehlo-translate",
            &["--serialize", &format!("--target={}", plugin.target)],
            text.as_bytes(),
        )
        .map_err(failure)?
        .stdout;
        if bytes.is_empty() {
            return Err(failure("empty StableHLO portable artifact"));
        }
        let mut create = args!(PJRT_Client_Create_Args, PJRT_Client_Create_Args_STRUCT_SIZE);
        // Share GB10 memory with AirR's CUDA streams and other programs.
        // The CUDA plugin otherwise reserves most of the machine at startup.
        let name = b"preallocate";
        let on_demand = args!(PJRT_NamedValue, PJRT_NamedValue_STRUCT_SIZE,
            name: name.as_ptr().cast(), name_size: name.len(), type_: PJRT_NamedValue_kBool,
            __bindgen_anon_1: PJRT_NamedValue__bindgen_ty_1 { bool_value: false }, value_size: 1);
        if matches!(target, Target::Cuda(_)) {
            create.create_options = &on_demand;
            create.num_options = 1;
        }
        call!(api, PJRT_Client_Create, create)?;
        if create.client.is_null() {
            return Err(failure("missing PJRT client"));
        }
        let mut loaded = Self {
            api,
            client: create.client,
            description: String::new(),
            device: ptr::null_mut(),
            executable: ptr::null_mut(),
        };
        let mut platform = args!(PJRT_Client_PlatformName_Args, PJRT_Client_PlatformName_Args_STRUCT_SIZE, client: loaded.client);
        call!(api, PJRT_Client_PlatformName, platform)?;
        if platform.platform_name.is_null() {
            return Err(failure("missing platform name"));
        }
        // SAFETY: PJRT_Client_PlatformName returns a string owned by client.
        let name = unsafe {
            std::slice::from_raw_parts(
                platform.platform_name.cast::<u8>(),
                platform.platform_name_size,
            )
        };
        if !name.eq_ignore_ascii_case(target.platform().as_bytes()) {
            return Err(failure(format!(
                "expected {} platform, plugin reports {}",
                target.platform(),
                String::from_utf8_lossy(name)
            )));
        }
        let mut devices = args!(PJRT_Client_AddressableDevices_Args, PJRT_Client_AddressableDevices_Args_STRUCT_SIZE, client: loaded.client);
        call!(api, PJRT_Client_AddressableDevices, devices)?;
        if devices.num_addressable_devices == 0 || devices.addressable_devices.is_null() {
            return Err(failure("no addressable devices"));
        }
        // SAFETY: Client owns this nonempty array for its lifetime.
        let devices = unsafe {
            std::slice::from_raw_parts(devices.addressable_devices, devices.num_addressable_devices)
        };
        let mut available = Vec::new();
        for &device in devices {
            if device.is_null() {
                return Err(failure("null addressable device"));
            }
            let mut local = args!(PJRT_Device_LocalHardwareId_Args, PJRT_Device_LocalHardwareId_Args_STRUCT_SIZE, device: device);
            call!(api, PJRT_Device_LocalHardwareId, local)?;
            available.push(local.local_hardware_id);
            if let Target::Cuda(n) | Target::Tpu(n) = target
                && (n < 0 || n != local.local_hardware_id)
            {
                continue;
            }
            loaded.device = device;
            break;
        }
        if loaded.device.is_null() {
            let requested = match target {
                Target::Cuda(n) | Target::Tpu(n) => n,
                Target::Cpu => 0,
            };
            return Err(failure(format!(
                "device {requested} is not addressable, local hardware IDs {available:?}"
            )));
        }
        let mut desc = args!(PJRT_Device_GetDescription_Args,PJRT_Device_GetDescription_Args_STRUCT_SIZE,device: loaded.device);
        call!(api, PJRT_Device_GetDescription, desc)?;
        if desc.device_description.is_null() {
            return Err(failure("missing device description"));
        }
        let mut id = args!(PJRT_DeviceDescription_Id_Args,PJRT_DeviceDescription_Id_Args_STRUCT_SIZE,device_description: desc.device_description);
        call!(api, PJRT_DeviceDescription_Id, id)?;
        let mut kind = args!(PJRT_DeviceDescription_Kind_Args,PJRT_DeviceDescription_Kind_Args_STRUCT_SIZE,device_description: desc.device_description);
        call!(api, PJRT_DeviceDescription_Kind, kind)?;
        if kind.device_kind.is_null() {
            return Err(failure("missing device kind"));
        }
        // SAFETY: Client owns the description string. Copy it before releasing the client.
        let bytes_kind = unsafe {
            std::slice::from_raw_parts(kind.device_kind.cast::<u8>(), kind.device_kind_size)
        };
        let device_kind = String::from_utf8_lossy(bytes_kind);
        loaded.description = match target {
            Target::Cpu => "cpu xla".into(),
            Target::Cuda(n) => format!("cuda:{n} xla ({device_kind})"),
            Target::Tpu(n) => format!("tpu:{n} xla ({device_kind})"),
        };
        let program = args!(PJRT_Program, PJRT_Program_STRUCT_SIZE,
            code: bytes.as_mut_ptr().cast(), code_size: bytes.len(),
            format: b"mlir".as_ptr().cast(), format_size: 4);
        let options = compile_options(
            u32::try_from(id.id).map_err(|_| failure("invalid PJRT global device ID"))?,
        );
        let mut compile = args!(PJRT_Client_Compile_Args, PJRT_Client_Compile_Args_STRUCT_SIZE,
            client: loaded.client, program: &program, compile_options: options.as_ptr().cast(),
            compile_options_size: options.len());
        call!(api, PJRT_Client_Compile, compile)?;
        if compile.executable.is_null() {
            return Err(failure("missing PJRT executable"));
        }
        loaded.executable = compile.executable;
        let mut assigned = args!(PJRT_LoadedExecutable_AddressableDevices_Args, PJRT_LoadedExecutable_AddressableDevices_Args_STRUCT_SIZE, executable: loaded.executable);
        call!(api, PJRT_LoadedExecutable_AddressableDevices, assigned)?;
        if assigned.num_addressable_devices != 1 || assigned.addressable_devices.is_null() {
            return Err(failure(
                "expected one addressable device for the executable",
            ));
        }
        // SAFETY: Executable owns the checked singleton device array.
        if unsafe { *assigned.addressable_devices } != loaded.device {
            return Err(failure("executable was assigned to a different device"));
        }
        Ok(loaded)
    }

    fn wait(&self, event: *mut PJRT_Event) -> Result<(), Error> {
        if event.is_null() {
            return Ok(());
        }
        let mut wait =
            args!(PJRT_Event_Await_Args, PJRT_Event_Await_Args_STRUCT_SIZE, event: event);
        let result = call!(self.api, PJRT_Event_Await, wait);
        let mut destroy =
            args!(PJRT_Event_Destroy_Args, PJRT_Event_Destroy_Args_STRUCT_SIZE, event: event);
        result.and(call!(self.api, PJRT_Event_Destroy, destroy))
    }

    fn upload(&self, input: &Tensor<f32>) -> Result<Buffer<'_>, Error> {
        let mut copy = args!(PJRT_Client_BufferFromHostBuffer_Args, PJRT_Client_BufferFromHostBuffer_Args_STRUCT_SIZE,
            client: self.client, device: self.device, data: input.as_slice().as_ptr().cast(),
            type_: PJRT_Buffer_Type_F32, dims: input.shape().as_ptr(), num_dims: input.ndim(),
            host_buffer_semantics: PJRT_HostBufferSemantics_kImmutableOnlyDuringCall);
        call!(self.api, PJRT_Client_BufferFromHostBuffer, copy)?;
        let buffer = Buffer(self, copy.buffer);
        self.wait(copy.done_with_host_buffer)?;
        Ok(buffer)
    }

    pub(super) fn run(
        &self,
        inputs: &[&Tensor<f32>],
        spec: &TensorSpec<f32>,
    ) -> Result<Tensor<f32>, Error> {
        let buffers = inputs
            .iter()
            .map(|x| self.upload(x))
            .collect::<Result<Vec<_>, _>>()?;
        let raw: Vec<_> = buffers.iter().map(|x| x.1).collect();
        let arguments = [raw.as_ptr()];
        let mut output = ptr::null_mut();
        let outputs = [&mut output as *mut _];
        let mut event = ptr::null_mut();
        let mut options = args!(PJRT_ExecuteOptions, PJRT_ExecuteOptions_STRUCT_SIZE);
        let mut execute = args!(PJRT_LoadedExecutable_Execute_Args, PJRT_LoadedExecutable_Execute_Args_STRUCT_SIZE,
            executable: self.executable, options: &mut options, argument_lists: arguments.as_ptr(),
            num_devices: 1, num_args: raw.len(), output_lists: outputs.as_ptr(), device_complete_events: &mut event);
        call!(self.api, PJRT_LoadedExecutable_Execute, execute)?;
        let result = Buffer(self, output);
        self.wait(event)?;
        let mut actual =
            args!(PJRT_Buffer_Device_Args, PJRT_Buffer_Device_Args_STRUCT_SIZE, buffer: output);
        call!(self.api, PJRT_Buffer_Device, actual)?;
        if actual.device != self.device {
            return Err(failure("result buffer is on a different device"));
        }
        if std::env::var_os("AIRR_PJRT_TRACE").is_some_and(|s| s == "1") {
            eprintln!("airr.pjrt {} output={:?}", self.description, spec.shape());
        }
        result.read(spec)
    }
}

struct Buffer<'a>(&'a Program, *mut PJRT_Buffer);

impl Buffer<'_> {
    fn read(&self, spec: &TensorSpec<f32>) -> Result<Tensor<f32>, Error> {
        let mut ty = args!(PJRT_Buffer_ElementType_Args, PJRT_Buffer_ElementType_Args_STRUCT_SIZE, buffer: self.1);
        call!(self.0.api, PJRT_Buffer_ElementType, ty)?;
        let mut shape = args!(PJRT_Buffer_Dimensions_Args, PJRT_Buffer_Dimensions_Args_STRUCT_SIZE, buffer: self.1);
        call!(self.0.api, PJRT_Buffer_Dimensions, shape)?;
        if ty.type_ != PJRT_Buffer_Type_F32 || shape.num_dims != spec.ndim() {
            return Err(failure("unexpected result type or rank"));
        }
        if shape.num_dims > 0 {
            if shape.dims.is_null() {
                return Err(failure("missing result dimensions"));
            }
            // SAFETY: The result buffer owns this nonempty dimension array.
            let dims = unsafe { std::slice::from_raw_parts(shape.dims, shape.num_dims) };
            if dims != spec.shape() {
                return Err(failure("unexpected result dimensions"));
            }
        }
        let mut out = spec.clone().filled(0.0)?;
        if out.numel() != 0 {
            let mut copy = args!(PJRT_Buffer_ToHostBuffer_Args, PJRT_Buffer_ToHostBuffer_Args_STRUCT_SIZE,
                src: self.1, dst: out.host_mut()?.as_mut_ptr().cast(), dst_size: size_of_val(out.as_slice()));
            call!(self.0.api, PJRT_Buffer_ToHostBuffer, copy)?;
            self.0.wait(copy.event)?;
        }
        Ok(out)
    }
}

impl Drop for Buffer<'_> {
    fn drop(&mut self) {
        let mut release =
            args!(PJRT_Buffer_Destroy_Args, PJRT_Buffer_Destroy_Args_STRUCT_SIZE, buffer: self.1);
        let _ = call!(self.0.api, PJRT_Buffer_Destroy, release);
    }
}

impl Drop for Program {
    fn drop(&mut self) {
        if !self.executable.is_null() {
            let mut unload = args!(PJRT_LoadedExecutable_Destroy_Args, PJRT_LoadedExecutable_Destroy_Args_STRUCT_SIZE, executable: self.executable);
            let _ = call!(self.api, PJRT_LoadedExecutable_Destroy, unload);
        }
        let mut release = args!(PJRT_Client_Destroy_Args, PJRT_Client_Destroy_Args_STRUCT_SIZE, client: self.client);
        let _ = call!(self.api, PJRT_Client_Destroy, release);
    }
}
