#!/usr/bin/env -S cargo -Zscript --quiet
---
[package]
edition = "2024"
---
// Optional upstream tools. Nothing here runs during a normal Cargo build.
use std::{env, fs, io, path::Path, process::Command};

const USAGE: &str = "usage: tools/upstream.rs fetch|build mlir|pjrt|cuda|lean|full";
const PROJECTS: &[(&str, &str, &str)] = &[
    (
        "mlir",
        "llvm/llvm-project",
        "07d1eed783f3672af9c2d126a13339cad0fe0273",
    ),
    (
        "pjrt",
        "openxla/xla",
        "97b8433b3ed82b78b742f751d2c7f510e5d78d25",
    ),
    (
        "cuda",
        "NVIDIA/cuda-rust",
        "6450374d9b346a46c0de11f283ebd4d8db036622",
    ),
    (
        "cuda",
        "NVIDIA/tensor-ir",
        "b50ca1644053317be4be030d36f4631e3b57088d",
    ),
    (
        "lean",
        "leanprover/lean4",
        "97c12b4b3a30da846df0acb6ea9bedffa21428ea",
    ),
];

fn run(cmd: &mut Command) -> io::Result<()> {
    eprintln!("{cmd:?}");
    let status = cmd.status()?;
    if !status.success() {
        return Err(io::Error::other(format!("{cmd:?} returned {status}")));
    }
    Ok(())
}

fn git(dir: &Path) -> Command {
    let mut cmd = Command::new("git");
    cmd.current_dir(dir);
    cmd
}

fn checkout(dest: &Path, project: &str, revision: &str) -> io::Result<()> {
    if !dest.exists() {
        fs::create_dir(dest)?;
        run(git(dest).args(["init", "-q"]))?;
    }
    if !dest.join(".git").is_dir() || dest.is_symlink() {
        return Err(io::Error::other(format!(
            "expected a checkout at {}",
            dest.display()
        )));
    }
    let head = git(dest).args(["rev-parse", "--verify", "HEAD"]).output()?;
    if !head.status.success() {
        let url = format!("https://github.com/{project}.git");
        run(git(dest).args(["fetch", "--depth=1", "--no-tags", &url, revision]))?;
        run(git(dest).args(["checkout", "--detach", revision]))?;
    }
    let head = git(dest).args(["rev-parse", "HEAD"]).output()?;
    let status = git(dest).args(["status", "--porcelain"]).output()?;
    if !head.status.success()
        || String::from_utf8_lossy(&head.stdout).trim() != revision
        || !status.status.success()
        || !status.stdout.is_empty()
    {
        return Err(io::Error::other(format!(
            "expected a clean {project} at {revision} in {}",
            dest.display()
        )));
    }
    Ok(())
}

fn cmake(dir: &Path, args: &[&str], targets: &[&str]) -> io::Result<()> {
    run(Command::new("cmake").current_dir(dir).args(args))?;
    run(Command::new("cmake")
        .current_dir(dir)
        .args(["--build", "build", "--target"])
        .args(targets))
}

fn build(dir: &Path, project: &str, root: &Path) -> io::Result<()> {
    match project {
        "llvm/llvm-project" => {
            cmake(
                dir,
                &[
                    "-S",
                    "llvm",
                    "-B",
                    "build",
                    "-G",
                    "Ninja",
                    "-DCMAKE_BUILD_TYPE=Release",
                    "-DLLVM_ENABLE_PROJECTS=clang;lld;mlir",
                    "-DLLVM_TARGETS_TO_BUILD=AArch64;NVPTX",
                    "-DLLVM_ENABLE_RTTI=ON",
                    "-DLLVM_INCLUDE_TESTS=OFF",
                    &format!("-DCMAKE_INSTALL_PREFIX={}", root.join("llvm").display()),
                ],
                &["install"],
            )?;
        }
        "openxla/xla" => {
            // XLA pins both the StableHLO revision and its LLVM toolchain.
            run(Command::new("bazel").current_dir(dir).args([
                "build",
                "-c",
                "opt",
                "//xla/pjrt/c:pjrt_c_api_cpu_plugin.so",
                "@stablehlo//:stablehlo-opt",
                "@stablehlo//:stablehlo-translate",
            ]))?;
            let bin = dir.join("bazel-bin");
            fs::copy(
                bin.join("xla/pjrt/c/pjrt_c_api_cpu_plugin.so"),
                root.join("pjrt.so"),
            )?;
            let hlo = fs::read_dir(bin.join("external"))?
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .map(|e| e.path())
                .find(|p| {
                    p.join("stablehlo-opt").is_file() && p.join("stablehlo-translate").is_file()
                })
                .ok_or_else(|| {
                    io::Error::other("missing StableHLO tools under bazel-bin/external")
                })?;
            for tool in ["stablehlo-opt", "stablehlo-translate"] {
                fs::copy(hlo.join(tool), root.join(tool))?;
            }
        }
        "NVIDIA/cuda-rust" => {
            let workspace = dir.join("cutile-rs");
            run(Command::new("cargo")
                .args(["fetch", "--locked", "--manifest-path"])
                .arg(workspace.join("Cargo.toml")))?;
            run(Command::new("target/release/airr")
                .args(["gpu", "build-cutile-writer", "--cutile-ir"])
                .arg(workspace.join("cutile-ir"))
                .arg("-o")
                .arg(root.join("cutile-writer")))?;
        }
        "NVIDIA/tensor-ir" => {
            cmake(
                dir,
                &[
                    "-S",
                    ".",
                    "-B",
                    "build",
                    "-G",
                    "Ninja",
                    "-DCMAKE_BUILD_TYPE=Release",
                    "-DTENSOR_IR_ENABLE_BINDINGS_PYTHON=OFF",
                    "-DTENSOR_IR_ENABLE_STABLEHLO=ON",
                    "-DCUDA_TILE_ENABLE_TOOLS=ON",
                    "-DTENSOR_IR_INCLUDE_TESTS=OFF",
                ],
                &[
                    "tensor_ir-compiler",
                    "tensor_ir-opt",
                    "NVTensorIRCAPI",
                    "cuda-tile-opt",
                    "cuda-tile-translate",
                ],
            )?;
            run(Command::new("target/release/airr")
                .args(["gpu", "build-tensor-ir-runtime", "--tensor-ir-build"])
                .arg(dir.join("build"))
                .arg("-o")
                .arg(root.join("tensor-ir.so")))?;
        }
        "leanprover/lean4" => {
            run(Command::new("cmake")
                .current_dir(dir)
                .args(["--preset", "release"]))?;
            run(Command::new("cmake").current_dir(dir).args([
                "--build",
                "build/release",
                "--target",
                "stage1",
            ]))?;
            run(Command::new(dir.join("build/release/stage1/bin/lean")).arg("--version"))?;
            fs::metadata(dir.join("build/release/stage1/bin/leanexport"))?;
        }
        _ => unreachable!(),
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [action, profile] = args.as_slice() else {
        return Err(io::Error::other(USAGE));
    };
    if !matches!(action.as_str(), "fetch" | "build")
        || !(profile == "full" || PROJECTS.iter().any(|(name, ..)| name == profile))
    {
        return Err(io::Error::other(USAGE));
    }
    let root = std::path::absolute("target/airr-deps")?;
    fs::create_dir_all(&root)?;
    for &(name, project, revision) in PROJECTS {
        if profile != "full" && name != profile {
            continue;
        }
        let dir = root.join(project.split_once('/').unwrap().1);
        checkout(&dir, project, revision)?;
        if action == "build" {
            build(&dir, project, &root)?;
            if name == "mlir" && profile == "full" {
                run(Command::new("./tools/build-airr.rs").arg("full"))?;
            }
        }
    }
    Ok(())
}
