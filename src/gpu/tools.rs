use super::Report;
use std::{
    env, fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
};

fn output(tool: &Path, arg: &str) -> Result<String, String> {
    let result = Command::new(tool)
        .arg(arg)
        .output()
        .map_err(|e| e.to_string())?;
    if !result.status.success() {
        return Err(format!(
            "{} {}",
            result.status,
            String::from_utf8_lossy(&result.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&result.stdout).trim().to_owned())
}

fn find(name: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?)
        .map(|dir| dir.join(name))
        .find(|path| {
            path.metadata()
                .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        })
}

fn version(report: &mut Report, path: &Path, failure: &'static str) {
    let name = path.file_name().unwrap().to_string_lossy();
    let result = output(path, "--version");
    let (status, detail) = match &result {
        Ok(text) if !text.is_empty() => {
            let line = text
                .lines()
                .find(|line| line.contains("LLVM version") || line.contains("release "))
                .or_else(|| text.lines().next())
                .unwrap();
            ("ok", line.trim())
        }
        Ok(_) => (failure, "empty version output"),
        Err(e) => (failure, e.as_str()),
    };
    report.record(&name, status, format!("{}  {detail}", path.display()));
}

pub(super) fn inspect(report: &mut Report, build: Option<&Path>) {
    let prefix = PathBuf::from(super::llvm_bin());
    version(report, &prefix.join("llvm-config"), "failed");
    let simt = env::var_os("AIRR_LLVM_BIN")
        .map(PathBuf::from)
        .unwrap_or(prefix);
    for name in ["mlir-opt", "mlir-translate", "llc"] {
        version(report, &simt.join(name), "failed");
    }
    for name in [
        "nvcc",
        "tileiras",
        "ptxas",
        "stablehlo-opt",
        "stablehlo-translate",
    ] {
        if let Some(path) = find(name) {
            version(report, &path, "unavailable");
        } else {
            report.record(name, "unavailable", "not on PATH");
        }
    }
    // Offline inspection must not dlopen any runtime.
    for (name, var) in [
        ("PJRT CPU", "AIRR_PJRT_CPU_PLUGIN"),
        ("PJRT CUDA", "AIRR_PJRT_CUDA_PLUGIN"),
        ("PJRT TPU", "AIRR_PJRT_TPU_PLUGIN"),
        ("TensorIR runtime", "AIRR_TENSOR_IR_RUNTIME"),
    ] {
        match env::var_os(var).map(PathBuf::from) {
            None => report.record(name, "skipped", format!("set {var} to select {name}")),
            Some(path)
                if path.is_absolute()
                    && path.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) =>
            {
                report.record(name, "found", path.display().to_string());
            }
            Some(path) => report.record(
                name,
                "failed",
                format!(
                    "{}  {var} requires an absolute path to the shared library",
                    path.display()
                ),
            ),
        }
    }
    for name in ["cuda-gdb", "compute-sanitizer", "ncu", "nsys"] {
        match find(name) {
            Some(path) => report.record(name, "found", path.display().to_string()),
            None => report.record(name, "unavailable", "not on PATH"),
        }
    }
    if let Some(path) = env::var_os("AIRR_CUTILE_WRITER").map(PathBuf::from) {
        let status = if path.is_absolute()
            && path
                .metadata()
                .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
        {
            "found"
        } else {
            "failed"
        };
        report.record("cutile-ir writer", status, path.display().to_string());
    }
    let tile = env::var_os("AIRR_CUDA_TILE_BIN")
        .map(PathBuf::from)
        .or_else(|| build.map(|b| b.join("_deps/tensor_ir_cuda_tile-build/bin")))
        .or_else(|| find("cuda-tile-opt").and_then(|p| p.parent().map(PathBuf::from)));
    if let Some(dir) = tile {
        let dir = std::path::absolute(&dir).unwrap_or(dir);
        let translate = dir.join("cuda-tile-translate");
        version(report, &dir.join("cuda-tile-opt"), "failed");
        version(report, &translate, "failed");
        match output(&translate, "--list-versions") {
            Ok(versions) if versions.split_whitespace().any(|v| v == "13.4") => report.record(
                "CUDA Tile bytecode",
                "ok",
                versions.split_whitespace().collect::<Vec<_>>().join(", "),
            ),
            _ => report.record(
                "CUDA Tile bytecode",
                "failed",
                "require 13.4 in cuda-tile-translate --list-versions",
            ),
        }
    } else {
        report.record(
            "CUDA Tile tools",
            "skipped",
            "set AIRR_CUDA_TILE_BIN or AIRR_TENSOR_IR_BUILD",
        );
    }
    let Some(build) = build else {
        report.record(
            "TensorIR",
            "skipped",
            "select --tensor-ir-build DIR or AIRR_TENSOR_IR_BUILD",
        );
        return;
    };
    let build = std::path::absolute(build).unwrap_or_else(|_| build.to_owned());
    let cache = match fs::read_to_string(build.join("CMakeCache.txt")) {
        Ok(cache) => cache,
        Err(e) => {
            report.record(
                "TensorIR",
                "failed",
                format!(
                    "{}  CMakeCache.txt {e}. Select a configured build.",
                    build.display()
                ),
            );
            return;
        }
    };
    let value = |key: &str| {
        cache.lines().find_map(|line| {
            let (name, rest) = line.split_once(':')?;
            (name == key)
                .then(|| rest.split_once('=').map(|(_, v)| v))
                .flatten()
        })
    };
    let release = value("CMAKE_PROJECT_VERSION").unwrap_or("unknown version");
    report.record(
        "TensorIR",
        "found",
        format!("{}  {release}", build.display()),
    );
    for key in ["TENSOR_IR_ENABLE_STABLEHLO", "CUDA_TILE_ENABLE_TOOLS"] {
        if value(key) == Some("ON") {
            report.record(key, "ok", "ON");
        } else {
            report.record(key, "failed", format!("reconfigure with -D{key}=ON"));
        }
    }
    let opt = build.join("bin/tensor_ir-opt");
    for path in [&opt, &build.join("bin/tensor_ir-compiler")] {
        version(report, path, "failed");
    }
    let pass = "--convert-stablehlo-to-tensor-ir";
    match output(&opt, "--help") {
        Ok(help) if help.contains(pass) => report.record("StableHLO conversion", "ok", pass),
        _ => report.record(
            "StableHLO conversion",
            "failed",
            "rebuild tensor_ir-opt with StableHLO enabled",
        ),
    }
    let archive = build.join("lib/libNVTensorIRCAPI.a");
    if archive.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) {
        report.record("NVTensorIRCAPI", "found", archive.display().to_string());
    } else {
        report.record(
            "NVTensorIRCAPI",
            "failed",
            format!("build target NVTensorIRCAPI for {}", archive.display()),
        );
    }
    let header = build.join("_deps/tensor_ir_stablehlo-src/stablehlo/dialect/Version.h");
    let version = fs::read_to_string(header).ok().and_then(|text| {
        let (_, version) = text.split_once("getCurrentVersion() { return Version(")?;
        Some(version.split_once(')')?.0.replace(", ", "."))
    });
    match version {
        Some(v) => report.record("StableHLO source", "found", v),
        None => report.record(
            "StableHLO source",
            "unavailable",
            "no bundled version header",
        ),
    }
}
