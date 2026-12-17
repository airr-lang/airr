//! Offline device lowering and explicit GPU diagnostics. Compiling a kernel
//! does not probe CUDA or require a visible GPU.
#[cfg(feature = "cuda")]
mod cuda;
pub(crate) mod cute;
pub(crate) mod nvvm;
#[cfg(feature = "cuda")]
mod runtime;
#[cfg(feature = "cuda")]
mod tools;

// Cargo does not load the checkout's .cargo/config.toml when invoked from
// another directory. Only a program using the device tools needs this path.
pub(crate) fn llvm_bin() -> &'static str {
    static BIN: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| {
        let prefix = option_env!("MLIR_SYS_230_PREFIX").unwrap_or("/usr/lib/llvm-23");
        format!("{prefix}/bin")
    });
    &BIN
}

#[cfg(feature = "cuda")]
use crate::CommandError;
#[cfg(feature = "cuda")]
use std::{ffi::OsString, path::PathBuf, process::ExitCode};

#[cfg(feature = "cuda")]
const USAGE: &str =
    "Usage: airr gpu doctor [--offline | --device cuda:N [--smoke]] [--tensor-ir-build DIR] [--json]
       airr gpu devices [--json]
       airr gpu debug FILE|- --sync-after-launch [--offline] [-- ARGS...]
       airr gpu build-cutile-writer --cutile-ir DIR -o FILE
       airr gpu build-tensor-ir-runtime [--tensor-ir-build DIR] -o FILE
Select a TensorIR build with --tensor-ir-build or AIRR_TENSOR_IR_BUILD.";

#[cfg(feature = "cuda")]
#[derive(serde::Serialize)]
struct Check {
    name: String,
    status: &'static str,
    detail: String,
}

#[cfg(feature = "cuda")]
#[derive(Default, serde::Serialize)]
struct Report {
    checks: Vec<Check>,
    cuda: Option<cuda::Inventory>,
}

#[cfg(feature = "cuda")]
impl Report {
    fn record(&mut self, name: &str, status: &'static str, detail: impl Into<String>) {
        self.checks.push(Check {
            name: name.into(),
            status,
            detail: detail.into(),
        });
    }

    fn online(&mut self, requested: Option<i32>) {
        match cuda::query() {
            Err(cuda::QueryError::Driver(e)) => self.record(
                "CUDA driver",
                "failed",
                format!("{e}. Check driver and device access."),
            ),
            Err(cuda::QueryError::NoDevice(e)) => self.record(
                "CUDA devices",
                "failed",
                format!("{e}. Check CUDA_VISIBLE_DEVICES and sandbox device access."),
            ),
            Ok(inventory) => {
                let devices = &inventory.devices;
                if devices.is_empty() {
                    self.record(
                        "CUDA devices",
                        "failed",
                        "No visible device. Check CUDA_VISIBLE_DEVICES.",
                    );
                } else if let Some(n) = requested
                    && !devices.iter().any(|d| d.ordinal == n)
                {
                    self.record(
                        "CUDA devices",
                        "failed",
                        format!("cuda:{n} is not visible. Select a listed ordinal."),
                    );
                } else {
                    self.record("CUDA devices", "ok", format!("{} visible", devices.len()));
                }
                self.cuda = Some(inventory);
            }
        }
    }

    fn print(&self, json: bool) {
        if json {
            println!(
                "{}",
                serde_json::to_string(self).expect("serializable GPU report")
            );
            return;
        }
        for check in &self.checks {
            println!("[{}] {}  {}", check.status, check.name, check.detail);
        }
        if let Some(cuda) = &self.cuda {
            println!("Driver CUDA  {}", cuda.driver_cuda);
            for d in &cuda.devices {
                println!(
                    "cuda:{}  {}  compute {} ({})  {}",
                    d.ordinal, d.name, d.compute_capability, d.target, d.uuid
                );
            }
        }
    }
}

#[cfg(feature = "cuda")]
pub(super) fn command(args: &[OsString], cfg: &crate::cfg::Cfg) -> Result<ExitCode, CommandError> {
    let usage = || CommandError::Usage(USAGE.into());
    let Some((cmd, rest)) = args.split_first() else {
        return Err(usage());
    };
    let doctor = cmd == "doctor";
    if cmd == "--help" || rest == ["--help"] {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    if cmd == "debug" {
        let mut cfg = cfg.clone();
        let mut file = None;
        let mut script_args = &[][..];
        for (i, arg) in rest.iter().enumerate() {
            match arg.to_str() {
                Some("--") => {
                    script_args = &rest[i + 1..];
                    break;
                }
                Some("--offline") => cfg.offline = true,
                Some("--sync-after-launch") => cfg.sync_after_launch = true,
                Some(s) if s != "-" && s.starts_with('-') => return Err(usage()),
                _ if file.is_none() => file = Some(arg),
                _ => return Err(usage()),
            }
        }
        if !cfg.sync_after_launch {
            return Err(usage());
        }
        return Ok(crate::script(
            file.ok_or_else(usage)?,
            Some(script_args),
            &cfg,
        )?);
    }
    let link = cmd == "build-tensor-ir-runtime";
    let writer = cmd == "build-cutile-writer";
    if !doctor && !link && !writer && cmd != "devices" {
        return Err(usage());
    }
    let (mut json, mut offline, mut device, mut build) = (false, false, None, None);
    let (mut output, mut smoke) = (None, false);
    let mut flags = rest.iter();
    while let Some(flag) = flags.next() {
        match flag.to_str() {
            Some("--json") if !link && !writer => json = true,
            Some("--cutile-ir") if writer => {
                build = Some(PathBuf::from(flags.next().ok_or_else(usage)?))
            }
            Some("-o") if link || writer => {
                output = Some(PathBuf::from(flags.next().ok_or_else(usage)?))
            }
            Some("--smoke") if doctor => smoke = true,
            Some("--offline") if doctor => offline = true,
            Some("--device") if doctor => {
                device = Some(
                    flags
                        .next()
                        .and_then(|arg| arg.to_str()?.strip_prefix("cuda:")?.parse::<i32>().ok())
                        .filter(|&n| n >= 0)
                        .ok_or_else(usage)?,
                );
            }
            Some("--tensor-ir-build") if doctor || link => {
                build = Some(PathBuf::from(flags.next().ok_or_else(usage)?))
            }
            _ => return Err(usage()),
        }
    }
    if (offline && device.is_some()) || (smoke && device.is_none()) {
        return Err(usage());
    }
    if writer {
        let path = build.ok_or_else(usage)?;
        runtime::build_writer(&path, &output.ok_or_else(usage)?)
            .map_err(|e| format!("cutile-ir writer from {}: {e}", path.display()))?;
        return Ok(ExitCode::SUCCESS);
    }
    let build = build.or_else(|| std::env::var_os("AIRR_TENSOR_IR_BUILD").map(PathBuf::from));
    if link {
        let build = build.ok_or_else(usage)?;
        runtime::build(&build, &output.ok_or_else(usage)?)
            .map_err(|e| format!("TensorIR runtime from {}: {e}", build.display()))?;
        return Ok(ExitCode::SUCCESS);
    }
    let mut report = Report::default();
    if doctor {
        tools::inspect(&mut report, build.as_deref());
    }
    if offline {
        report.record("CUDA driver", "skipped", "offline");
    } else {
        report.online(device);
        if smoke && let Some(n) = device {
            if report
                .cuda
                .as_ref()
                .is_some_and(|c| c.devices.iter().any(|d| d.ordinal == n))
            {
                match airr_host_std::tensor::cuda_smoke(n) {
                    Ok(detail) => report.record("CUDA round trip", "ok", detail),
                    Err(e) => report.record("CUDA round trip", "failed", e.to_string()),
                }
            } else {
                report.record("CUDA round trip", "skipped", "device unavailable");
            }
        }
    }
    report.print(json);
    Ok(if report.checks.iter().any(|c| c.status == "failed") {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    })
}
