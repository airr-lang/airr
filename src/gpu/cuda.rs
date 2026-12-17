//! Read-only CUDA Driver API queries. No context or allocation is created.
use libloading::Library;
use std::ffi::{CStr, c_char, c_int, c_uint};

#[derive(serde::Serialize)]
pub(super) struct Device {
    pub ordinal: i32,
    pub name: String,
    pub uuid: String,
    pub compute_capability: String,
    pub target: String,
}

#[derive(serde::Serialize)]
pub(super) struct Inventory {
    pub driver_cuda: String,
    pub devices: Vec<Device>,
}

pub(super) enum QueryError {
    Driver(String),
    NoDevice(String),
}

impl From<String> for QueryError {
    fn from(message: String) -> Self {
        Self::Driver(message)
    }
}

type Status = c_int;
const CUDA_ERROR_NO_DEVICE: Status = 100;
type Describe = extern "C" fn(Status, *mut *const c_char) -> Status;

fn describe(f: Describe, status: Status) -> String {
    let mut message = std::ptr::null();
    if f(status, &mut message) != 0 || message.is_null() {
        return "unknown CUDA error".into();
    }
    // SAFETY: cuGetErrorName and cuGetErrorString return a driver-owned,
    // NUL-terminated static string on success. The library remains loaded.
    unsafe { CStr::from_ptr(message) }
        .to_string_lossy()
        .into_owned()
}

pub(super) fn query() -> Result<Inventory, QueryError> {
    // SAFETY: Load the system CUDA Driver ABI on explicit request. All
    // symbols, including the diagnostic strings, are used before library drop.
    let library = unsafe { Library::new("libcuda.so.1") }
        .map_err(|e| format!("loading libcuda.so.1 failed ({e})"))?;
    macro_rules! function {
        ($name:literal, $signature:ty) => {{
            // SAFETY: Signatures below match cuda.h on arm64 Linux. CUdevice
            // and CUresult are 32-bit integers, CUuuid is a 16-byte char array.
            unsafe { library.get::<$signature>($name.as_bytes()) }
                .map_err(|e| format!("missing {} ({e})", $name))?
        }};
    }
    let error_name = function!("cuGetErrorName", Describe);
    let error_string = function!("cuGetErrorString", Describe);
    let check = |operation: &str, status: Status| {
        if status == 0 {
            return Ok(());
        }
        let detail = format!(
            "{operation} failed with {} ({status}) {}",
            describe(*error_name, status),
            describe(*error_string, status)
        );
        Err(match status {
            CUDA_ERROR_NO_DEVICE => QueryError::NoDevice(detail),
            _ => QueryError::Driver(detail),
        })
    };
    let init = function!("cuInit", extern "C" fn(c_uint) -> Status);
    check("cuInit", init(0))?;
    let version = function!("cuDriverGetVersion", extern "C" fn(*mut c_int) -> Status);
    let count = function!("cuDeviceGetCount", extern "C" fn(*mut c_int) -> Status);
    let get = function!("cuDeviceGet", extern "C" fn(*mut c_int, c_int) -> Status);
    let name = function!(
        "cuDeviceGetName",
        extern "C" fn(*mut c_char, c_int, c_int) -> Status
    );
    let uuid = function!(
        "cuDeviceGetUuid_v2",
        extern "C" fn(*mut [u8; 16], c_int) -> Status
    );
    let attr = function!(
        "cuDeviceGetAttribute",
        extern "C" fn(*mut c_int, c_int, c_int) -> Status
    );
    let (mut driver, mut n) = (0, 0);
    check("cuDriverGetVersion", version(&mut driver))?;
    check("cuDeviceGetCount", count(&mut n))?;
    let mut devices = Vec::new();
    for ordinal in 0..n {
        let mut dev = 0;
        check("cuDeviceGet", get(&mut dev, ordinal))?;
        let mut buf = [0u8; 256];
        let mut id = [0; 16];
        check(
            "cuDeviceGetName",
            name(buf.as_mut_ptr().cast(), buf.len() as c_int, dev),
        )?;
        check("cuDeviceGetUuid_v2", uuid(&mut id, dev))?;
        let (mut major, mut minor) = (0, 0);
        // CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR / MINOR.
        check("cuDeviceGetAttribute(major)", attr(&mut major, 75, dev))?;
        check("cuDeviceGetAttribute(minor)", attr(&mut minor, 76, dev))?;
        let text = CStr::from_bytes_until_nul(&buf).map_err(|e| e.to_string())?;
        let hex = format!("{:032x}", u128::from_be_bytes(id));
        devices.push(Device {
            ordinal,
            name: text.to_string_lossy().into_owned(),
            uuid: format!(
                "GPU-{}-{}-{}-{}-{}",
                &hex[..8],
                &hex[8..12],
                &hex[12..16],
                &hex[16..20],
                &hex[20..]
            ),
            compute_capability: format!("{major}.{minor}"),
            target: format!("sm_{major}{minor}"),
        });
    }
    Ok(Inventory {
        driver_cuda: format!("{}.{}", driver / 1000, driver % 1000 / 10),
        devices,
    })
}
