//! Best-effort Linux evidence for a failed primary-context retain. No new
//! context, retry, device reset, process identifiers or allocation probes.
use super::{Driver, Handle};
use libloading::Library;
use std::ffi::c_char;
use std::fmt::Write;
use std::path::{Component, Path};
use std::{fs, ptr};

fn fields(text: &str, keys: &[&str], out: &mut String) {
    for line in text.lines() {
        let Some((key, value)) = line.split_once(':') else {
            continue;
        };
        if keys.contains(&key) {
            let _ = write!(out, " {key}={}", value.trim());
        }
    }
}

fn host() -> String {
    let mut out = String::from("primary context OOM snapshot");
    if let Ok(info) = fs::read_to_string("/proc/meminfo") {
        fields(
            &info,
            &[
                "MemAvailable",
                "MemFree",
                "SwapFree",
                "CmaTotal",
                "CmaFree",
                "Unevictable",
            ],
            &mut out,
        );
    }
    if let Ok(info) = fs::read_to_string("/proc/self/status") {
        fields(&info, &["VmRSS", "VmLck", "VmPin", "Threads"], &mut out);
    }
    if let Ok(info) = fs::read_to_string("/proc/self/cgroup")
        && let Some(group) = info.lines().find_map(|s| s.strip_prefix("0::/"))
        && Path::new(group)
            .components()
            .all(|c| matches!(c, Component::Normal(_)))
    {
        let root = Path::new("/sys/fs/cgroup").join(group);
        for name in ["memory.current", "memory.max", "memory.events"] {
            if let Ok(value) = fs::read_to_string(root.join(name)) {
                let _ = write!(out, " cgroup.{name}={}", value.trim().replace('\n', ","));
            }
        }
    }
    if let Ok(info) = fs::read_to_string("/proc/buddyinfo") {
        for line in info.lines().take(8) {
            let _ = write!(
                out,
                " buddy=[{}]",
                line.split_whitespace().collect::<Vec<_>>().join(" ")
            );
        }
    }
    out
}

fn compute_count(d: &Driver, id: i32) -> Option<u32> {
    type Bus = unsafe extern "C" fn(*mut c_char, i32, i32) -> i32;
    type Init = unsafe extern "C" fn() -> i32;
    type Lookup = unsafe extern "C" fn(*const c_char, *mut Handle) -> i32;
    type Count = unsafe extern "C" fn(Handle, *mut u32, Handle) -> i32;
    // SAFETY: cuda.h and nvml.h C signatures. Resolve all symbols before
    // acquiring the NVML reference. Use the actual PCI bus ID, not a CUDA
    // ordinal remapped by CUDA_VISIBLE_DEVICES. The zero-capacity count query
    // permits a null infos pointer. No borrowed handles escape the libraries.
    unsafe {
        let bus = d._library.get::<Bus>(b"cuDeviceGetPCIBusId").ok()?;
        let mut address = [0; 32];
        if bus(address.as_mut_ptr(), address.len() as i32, id) != 0 {
            return None;
        }
        let lib = Library::new("libnvidia-ml.so.1").ok()?;
        let init = lib.get::<Init>(b"nvmlInit_v2").ok()?;
        let shutdown = lib.get::<Init>(b"nvmlShutdown").ok()?;
        let lookup = lib
            .get::<Lookup>(b"nvmlDeviceGetHandleByPciBusId_v2")
            .ok()?;
        let count = lib
            .get::<Count>(b"nvmlDeviceGetComputeRunningProcesses_v3")
            .ok()?;
        if init() != 0 {
            return None;
        }
        let mut device = ptr::null_mut();
        let mut n = 0;
        let ok = lookup(address.as_ptr(), &mut device) == 0
            && matches!(count(device, &mut n, ptr::null_mut()), 0 | 7);
        shutdown();
        ok.then_some(n)
    }
}

#[cold]
pub(super) fn snapshot(d: &Driver, id: i32) -> String {
    let mut out = host();
    type State = unsafe extern "C" fn(i32, *mut u32, *mut i32) -> i32;
    // SAFETY: cuDevicePrimaryCtxGetState only queries an initialized
    // device. Both output slots are live. No retain is performed.
    let active = unsafe {
        d._library
            .get::<State>(b"cuDevicePrimaryCtxGetState")
            .ok()
            .and_then(|state| {
                let (mut flags, mut active) = (0, 0);
                (state(id, &mut flags, &mut active) == 0).then_some(active as u32)
            })
    };
    let known = |n: Option<u32>| n.map_or_else(|| "unavailable".into(), |v| v.to_string());
    let _ = write!(
        out,
        " primary_active={} compute_processes={}",
        known(active),
        known(compute_count(d, id))
    );
    out
}
