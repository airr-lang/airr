//! Explicit local Lean evidence, shared by source proofs and read bounds.
use anyhow::{Context, Result, bail, ensure};
use std::fs;
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use crate::{
    cfg::{ProofRequest, ReadAction},
    parser::ProofDecl,
};
use airr_proof_ir::{LeanGoal, Pending, ProofSource, vc::digest};
use std::{cell::OnceCell, sync::Arc};

const LIMIT: u64 = 4 << 20;

/// Compile the selected file once per invocation. A dependent declaration
/// still reconstructs its scope and replays every term in that environment.
pub(crate) fn supply(
    request: &ProofRequest,
    path: &str,
    decl: &ProofDecl<'_>,
    goals: &[LeanGoal],
    prior: &OnceCell<(String, Arc<Pending>)>,
) -> Result<Arc<Pending>> {
    let ProofSource::Claim(claim) = &decl.proof else {
        bail!("expected a proof script")
    };
    // The full telescope is part of the proof obligation. A valid proof
    // may use just one hypothesis. Keep all other warnings (including sorry).
    let mut body = String::from("import Std\n\nset_option linter.unusedVariables false\n");
    // The pinned Set is a structure with one projection. Std does not
    // provide it. Only the original AirR environment can authorize its use.
    if goals.iter().any(|g| g.uses_sets) {
        body.push_str("\nstructure Set (α : Type u) where\n  ofPred ::\n  Mem : α → Prop\n");
    }
    for goal in goals {
        let pos = goal
            .token
            .and_then(|i| decl.positions.get(i))
            .unwrap_or(&decl.evidence);
        body.push_str(&format!(
            "\n-- AirR {path} at {}:{}\n{} := by\n  sorry\n",
            pos.line, pos.column, goal.statement
        ));
    }
    let header = format!(
        "-- airr-proof {}",
        serde_json::json!({
            "declaration": path,
            "source": digest(&serde_json::to_vec(claim)?),
            "goals": digest(body.as_bytes())
        })
    );
    if let Some((original, env)) = prior.get() {
        ensure!(original == &header, "Lean goals changed in dependent proof");
        return Ok(env.clone());
    }
    let file = &request.file;
    let raw = match request.action {
        ReadAction::Export => {
            template(file, &header, &body)?;
            let count = goals.len();
            let suffix = if count == 1 { "" } else { "s" };
            bail!("{count} pending Lean goal{suffix} in {}", file.display())
        }
        ReadAction::Lean => {
            let source = read(file)?;
            ensure!(
                source.lines().next() == Some(&header),
                "Lean goal changed or missing source binding"
            );
            let names = goals.iter().map(|g| g.name.as_str()).collect::<Vec<_>>();
            compile(&source, &names)?
        }
        ReadAction::ProofIr => read(file)?,
    };
    let pending = Arc::new(Pending::read(raw.as_bytes())?);
    prior
        .set((header, pending.clone()))
        .map_err(|_| anyhow::anyhow!("duplicate Lean request"))?;
    Ok(pending)
}

pub(crate) fn read(file: &Path) -> Result<String> {
    let source = fs::File::open(file).with_context(|| file.display().to_string())?;
    ensure!(
        source.metadata()?.is_file(),
        "expected a regular proof file"
    );
    let mut text = String::new();
    source.take(LIMIT + 1).read_to_string(&mut text)?;
    ensure!(
        text.len() <= LIMIT as usize,
        "proof evidence exceeds size limit"
    );
    Ok(text)
}

pub(crate) fn template(path: &Path, header: &str, body: &str) -> Result<()> {
    ensure!(
        header.len() + 1 + body.len() <= LIMIT as usize,
        "Lean template exceeds size limit"
    );
    ensure!(
        path.extension().is_some_and(|s| s == "lean"),
        "expected a .lean output"
    );
    match fs::File::create_new(path) {
        Ok(mut file) => write!(file, "{header}\n{body}")?,
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            ensure!(
                read(path)?.lines().next() == Some(header),
                "refusing to overwrite an unrelated file or stale Lean goal"
            );
        }
        Err(e) => return Err(e.into()),
    }
    Ok(())
}

pub(crate) fn compile(source: &str, names: &[&str]) -> Result<String> {
    // Compile the supplied text afresh. Never import an adjacent stale
    // .olean or use a different installation's Init via the caller's PATH.
    let bin = crate::lean::bin(None)?;
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    fs::write(dir.join("AirrRead.lean"), source)?;
    let path = std::env::join_paths(std::iter::once(bin.clone()).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))?;
    let run = |program: &str, args: &[&str], output: &str| -> Result<()> {
        let status = Command::new("timeout")
            .arg("45")
            .arg(bin.join(program))
            .args(args)
            .current_dir(dir)
            .env("PATH", &path)
            .env("LEAN_PATH", dir)
            .env_remove("LEAN_SYSROOT")
            .stdin(Stdio::null())
            .stdout(fs::File::create(dir.join(output))?)
            .stderr(fs::File::create(dir.join("errors"))?)
            .status()
            .with_context(|| format!("running {program}"))?;
        if !status.success() {
            let errors = read(&dir.join("errors"))?;
            let report = if program == "lean" {
                read(&dir.join(output))?
            } else {
                String::new()
            };
            bail!("{program} failed ({status}) {errors}{report}");
        }
        Ok(())
    };
    run(
        "lean",
        &[
            "-DwarningAsError=true",
            "-o",
            "AirrRead.olean",
            "AirrRead.lean",
        ],
        "messages",
    )?;
    let mut exports = vec!["AirrRead", "--"];
    exports.extend_from_slice(names);
    run("leanexport", &exports, "read.ndjson")?;
    read(&dir.join("read.ndjson"))
}
