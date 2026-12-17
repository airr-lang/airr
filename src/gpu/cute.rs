//! Compile the checked plan offline. Only the resulting sm_121a image is
//! linked into the host program, which uses the regular CUDA stream API.
use std::{env, fmt::Write, fs, path::PathBuf, process::Command};

#[derive(serde::Serialize)]
pub(crate) struct CopyPlan {
    pub shape: [i64; 2],
    pub src_stride: [i64; 2],
    pub dst_stride: [i64; 2],
    pub threads: [[i64; 2]; 2],
    pub values: [[i64; 2]; 2],
}

#[derive(serde::Serialize)]
#[serde(tag = "kind")]
pub(crate) enum Plan {
    Copy(CopyPlan),
    Mma {
        shape: [i64; 3],
        a_stride: [i64; 2],
        b_stride: [i64; 2],
        c_stride: [i64; 2],
        // [K tile shared by A and B, number of active reduction positions].
        groups: Vec<[usize; 2]>,
    },
}

pub(crate) const BRIDGE: &str = concat!(include_str!("cute_mma.py"), "\n", include_str!("cute.py"));

pub(crate) fn compile(name: &str, plan: &Plan) -> Result<String, String> {
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let path = dir.path();
    fs::write(path.join("bridge.py"), BRIDGE)
        .and_then(|_| fs::write(path.join("plan.json"), serde_json::to_vec(plan)?))
        .map_err(|e| e.to_string())?;
    for (stage, args) in [
        ("CuTe DSL 4.9.0", &["python3", "-I", "bridge.py"][..]),
        (
            "ptxas",
            &["ptxas", "-arch=sm_121a", "kernel.ptx", "-o", "kernel.cubin"][..],
        ),
    ] {
        let output = Command::new("timeout")
            .arg("60")
            .args(args)
            .current_dir(path)
            .env("CUTE_DSL_ARCH", "sm_121a")
            .output()
            .map_err(|e| format!("cannot start {stage}: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "{stage} failed ({}): {}",
                output.status,
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
    }
    let bytes = fs::read(path.join("kernel.cubin")).map_err(|e| e.to_string())?;
    if !bytes.starts_with(b"\x7fELF") {
        return Err("ptxas did not emit a CuTe cubin".into());
    }
    if let Some(output) = env::var_os("AIRR_GPU_IR_DIR").or_else(|| env::var_os("AIRR_TEST_IR_DIR"))
    {
        let out = PathBuf::from(output);
        fs::create_dir_all(&out).map_err(|e| e.to_string())?;
        let name = name.replace(|c: char| !c.is_alphanumeric() && c != '_', "_");
        fs::copy(
            path.join("plan.json"),
            out.join(format!("{name}.cute.plan.json")),
        )
        .map_err(|e| e.to_string())?;
        for suffix in ["mlir", "ptx", "cubin"] {
            fs::copy(
                path.join(format!("kernel.{suffix}")),
                out.join(format!("{name}.cute.{suffix}")),
            )
            .map_err(|e| e.to_string())?;
        }
    }
    let mut hex = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(hex, "{b:02x}").unwrap();
    }
    Ok(hex)
}
