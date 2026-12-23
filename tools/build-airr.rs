#!/usr/bin/env -S cargo -Zscript --quiet
---
[package]
edition = "2024"
---
use std::{env, io, path::Path, process::Command};

fn wasm(ts: bool) -> io::Result<()> {
    // Pages loads the math sources separately. Standalone bindings stay self-contained.
    let website = Path::new("playground/package.json").try_exists()?;
    let features = if website {
        "web-packages"
    } else if ts {
        "wasm,ts"
    } else {
        "wasm"
    };
    let status = Command::new("cargo")
        .args([
            "+nightly-2026-12-13",
            "rustc",
            "--locked",
            "--profile=wasm",
            "--lib",
            "--crate-type=cdylib",
            "--no-default-features",
            "--features",
            features,
            "--target=wasm32-unknown-unknown",
            "--target-dir=target",
            // Wasm has no stacker. Reserve 8 MiB for recursive checks and
            // bound the entire instance (including that stack) to 256 MiB.
            "--",
            "-Clink-arg=-z",
            "-Clink-arg=stack-size=8388608",
            "-Clink-arg=--max-memory=268435456",
        ])
        .status()?;
    if !status.success() {
        return Err(io::Error::other(format!("Cargo returned {status}")));
    }
    // Keep compiler inputs separate from Vite's output, which it replaces.
    let package = if website {
        "target/web-compiler"
    } else {
        "target/pages/pkg"
    };
    let status = Command::new("wasm-bindgen")
        .args([
            "--target",
            "web",
            "--remove-name-section",
            "--out-dir",
            package,
            "target/wasm32-unknown-unknown/wasm/airr_native.wasm",
        ])
        .status()?;
    if !status.success() {
        return Err(io::Error::other(format!("wasm-bindgen returned {status}")));
    }
    if !website {
        eprintln!("Built target/pages/pkg only; this checkout has no playground sources.");
        return Ok(());
    }
    let npm = |args: &[&str]| -> io::Result<()> {
        let status = Command::new("npm")
            .current_dir("playground")
            .args(args)
            .status()?;
        if !status.success() {
            return Err(io::Error::other(format!(
                "npm {} returned {status}",
                args.join(" ")
            )));
        }
        Ok(())
    };
    if !Path::new("playground/node_modules/.bin/vite").try_exists()?
        || !Path::new("playground/node_modules/@codemirror/lang-cpp/package.json").try_exists()?
        || !Path::new("playground/node_modules/fzstd/package.json").try_exists()?
    {
        npm(&["ci", "--no-audit", "--no-fund"])?;
    }
    npm(&["run", "build"])
}

fn main() -> io::Result<()> {
    let mut profile = None;
    let mut lsp = true;
    let mut query = true;
    let mut ts = false;
    let mut native = Vec::new();
    for arg in env::args().skip(1) {
        match arg.as_str() {
            "--no-lsp" if lsp => lsp = false,
            "--no-query" if query => query = false,
            "--ts" if !ts => ts = true,
            "--cpp" if !native.contains(&"cpp") => native.push("cpp"),
            "core" | "cuda" | "pjrt" | "full" | "mlir" | "wasm" if profile.is_none() => {
                profile = Some(arg)
            }
            _ => {
                return Err(io::Error::other(
                    "usage: tools/build-airr.rs [core|cuda|pjrt|mlir|full|wasm] [--ts] [--cpp] [--no-lsp] [--no-query]",
                ));
            }
        }
    }
    let profile = profile.as_deref().unwrap_or("core");
    if profile == "wasm" {
        if let Some(feature) = native.first() {
            return Err(io::Error::other(format!("--{feature} requires a native compiler profile")));
        }
        return wasm(ts);
    }
    let mut features = profile.to_owned();
    if ts {
        features.push_str(",ts");
    }
    if lsp {
        native.push("lsp");
    }
    if query {
        native.push("query");
    }
    for feature in native {
        features.push(',');
        features.push_str(feature);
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
