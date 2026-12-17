#!/usr/bin/env -S cargo -Zscript --quiet
---
[package]
edition = "2024"
---
use std::{env, io, path::Path, process::Command};

fn main() -> io::Result<()> {
    let mut profile = None;
    let mut lsp = true;
    let mut query = true;
    for arg in env::args().skip(1) {
        match arg.as_str() {
            "--no-lsp" if lsp => lsp = false,
            "--no-query" if query => query = false,
            "core" | "cuda" | "pjrt" | "full" | "mlir" if profile.is_none() => profile = Some(arg),
            _ => {
                return Err(io::Error::other(
                    "usage: tools/build-airr.rs [core|cuda|pjrt|mlir|full] [--no-lsp] [--no-query]",
                ));
            }
        }
    }
    let profile = profile.as_deref().unwrap_or("core");
    let mut features = profile.to_owned();
    if lsp {
        features.push_str(",lsp");
    }
    if query {
        features.push_str(",query");
    }
    let mut cargo = Command::new("cargo");
    let prefix = Path::new("target/airr-deps/llvm");
    if matches!(profile, "mlir" | "full" | "cuda") && prefix.join("bin/llvm-config").is_file() {
        let prefix = prefix.canonicalize()?;
        for key in ["MLIR_SYS_230_PREFIX", "TABLEGEN_230_PREFIX"] {
            if env::var_os(key).is_none() {
                cargo.env(key, &prefix);
            }
        }
        if env::var_os("LIBCLANG_PATH").is_none() {
            cargo.env("LIBCLANG_PATH", prefix.join("lib"));
        }
    }
    let status = cargo
        .args([
            "build",
            "--locked",
            "--release",
            "--no-default-features",
            "--features",
            &features,
            "--bin",
            "airr",
        ])
        .status()?;
    if !status.success() {
        return Err(io::Error::other(format!("Cargo returned {status}")));
    }
    Ok(())
}
