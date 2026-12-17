//! Package the static TensorIR C API from a trusted CMake/Ninja build.
//! Reuse its resolved archive list without running a build in the source tree.
use std::{
    fs::File,
    io::{BufRead, BufReader, Write},
    path::Path,
    process::Command,
};
use tempfile::NamedTempFile;

const EXPORTS: &str = "{
  global: mlirTensorIRArtifactDeserialize;
          mlirTensorIRArtifactDestroy;
          mlirTensorIRArtifactCreateRuntimeKernel;
          mlirTensorIRRuntimeKernel*;
  local: *;
};";

fn libraries(reader: impl BufRead) -> std::io::Result<String> {
    let mut in_rule = false;
    for line in reader.lines() {
        let line = line?;
        if in_rule {
            if let Some(libs) = line.trim_start().strip_prefix("LINK_LIBRARIES = ")
                && libs
                    .split_whitespace()
                    .any(|lib| lib == "lib/libNVTensorIRCAPI.a")
            {
                return Ok(libs.into());
            }
            if !line.starts_with(' ') {
                break;
            }
        }
        in_rule = line.starts_with("build bin/tensor_ir-opt:") || in_rule;
    }
    Err(std::io::Error::other(
        "expected Ninja target bin/tensor_ir-opt linked with NVTensorIRCAPI",
    ))
}

pub(super) fn build(build: &Path, output: &Path) -> std::io::Result<()> {
    let libs = libraries(BufReader::new(File::open(build.join("build.ninja"))?))?;
    let mut exports = NamedTempFile::new()?;
    exports.write_all(EXPORTS.as_bytes())?;
    let staged = NamedTempFile::new_in(output.parent().unwrap_or(Path::new(".")))?;
    let mut linker = Command::new("c++");
    linker
        .arg(format!("-B{}", super::llvm_bin()))
        .args([
            "-fuse-ld=lld",
            "-shared",
            "-Wl,-u,mlirTensorIRArtifactDeserialize,--no-undefined,--gc-sections",
            "-Xlinker",
            "--version-script",
            "-Xlinker",
        ])
        .arg(exports.path())
        .arg("-o")
        .arg(staged.path())
        .arg("-Wl,--start-group");
    // Discard Ninja variables, rpaths and arbitrary linker options. Only
    // input libraries are needed. Do not mix in AirR's MLIR libraries.
    for lib in libs.split_ascii_whitespace() {
        if matches!(lib, "-lm" | "-lrt" | "-ldl" | "-lpthread") {
            linker.arg(lib);
        } else if lib.ends_with(".a") || lib.ends_with(".so") {
            linker.arg(std::path::absolute(build.join(lib))?);
        }
    }
    let status = linker.arg("-Wl,--end-group").status()?;
    if !status.success() {
        return Err(std::io::Error::other(format!(
            "C++ link failed with {status}"
        )));
    }
    staged.persist(output)?;
    println!(
        "AIRR_TENSOR_IR_RUNTIME={}",
        output.canonicalize()?.display()
    );
    Ok(())
}

/// Build an optional standalone writer against a local cutile-ir checkout.
/// Keep its workspace, lockfile and target directory outside that checkout.
pub(super) fn build_writer(source: &Path, output: &Path) -> std::io::Result<()> {
    let source = source.canonicalize()?;
    if !source.join("Cargo.toml").is_file() {
        return Err(std::io::Error::other("expected cutile-ir/Cargo.toml"));
    }
    let dir = tempfile::tempdir()?;
    let path = source
        .to_str()
        .ok_or_else(|| std::io::Error::other("expected a UTF-8 crate path"))?;
    let manifest = format!(
        r#"[package]
name = "airr-cutile-writer"
version = "0.1.0"
edition = "2024"
[dependencies]
cutile-ir = {{ path = {} }}
[[bin]]
name = "airr-cutile-writer"
path = "writer.rs"
[workspace]
"#,
        toml::Value::String(path.into())
    );
    std::fs::write(dir.path().join("Cargo.toml"), manifest)?;
    std::fs::write(
        dir.path().join("writer.rs"),
        include_str!("../../compiler/cutile_writer.rs"),
    )?;
    let status = Command::new("cargo")
        .current_dir(dir.path())
        .args(["build", "--offline", "--quiet", "--target-dir", "target"])
        .status()?;
    if !status.success() {
        return Err(std::io::Error::other(format!(
            "cutile-ir build failed with {status}"
        )));
    }
    let staged = NamedTempFile::new_in(output.parent().unwrap_or(Path::new(".")))?;
    std::fs::copy(
        dir.path().join("target/debug/airr-cutile-writer"),
        staged.path(),
    )?;
    staged.persist(output)?;
    println!("AIRR_CUTILE_WRITER={}", output.canonicalize()?.display());
    Ok(())
}
