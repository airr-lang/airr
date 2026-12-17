//! The reviewer keeps this file outside the proposed changes. Only the
//! interior of selected, parsed function bodies is editable. Formatting in
//! any other part of the task deliberately counts as a change.
use super::ContractSession;
use crate::modules::Project;
use airr_proof_ir::vc::digest;
use serde_json::{Value, json};
use std::io::{Read, Write};
use std::path::Path;

fn snapshot(
    project: &Project<'_>,
    session: &ContractSession,
    names: &str,
) -> Result<Value, String> {
    let entry = &project.modules[0];
    let mut spans = Vec::new();
    for name in names.split(',') {
        let f = entry
            .file
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("unknown editable function {name:?}"))?;
        if session.verified(0, f).is_none()
            || (f.contract.ensures.is_empty()
                && f.contract.requires.is_empty()
                && f.contract.resources.is_none())
        {
            return Err(format!("{name} needs an explicit checked contract"));
        }
        let span = f.contract.body_span.clone().ok_or("missing checked body")?;
        spans.push((span, name));
    }
    spans.sort_by_key(|(span, _)| span.start);
    let mut fixed = vec![];
    let mut next = 0;
    for (span, name) in spans {
        let header = entry
            .source_text
            .get(next..span.start)
            .ok_or("duplicate or invalid editable body")?;
        fixed.push(json!([name, digest(header.as_bytes())]));
        next = span.end;
    }
    let dependencies: Vec<_> = project
        .modules
        .iter()
        .skip(1)
        .map(|m| json!([m.name, m.package_name, digest(m.source_text.as_bytes())]))
        .collect();
    Ok(json!({
        "format":"airr-contract-1", "editable":names, "fixed":fixed,
        "suffix":digest(&entry.source_text.as_bytes()[next..]), "dependencies":dependencies,
        "cfg":project.cfg.flags(), "debug":project.cfg.enabled("debug_assertions",None,false),
        "policy":project.proof_policy.label(),"allowed_axioms":project.proof_policy.allowed(),
        "integer":"checked-i64", "unchecked_access":project.unchecked_access
    }))
}

pub(super) fn check(project: &Project<'_>, path: &Path) -> Result<String, String> {
    let mut bytes = vec![];
    std::fs::File::open(path)
        .and_then(|f| f.take(1 << 22).read_to_end(&mut bytes))
        .map_err(|e| format!("cannot read protected contract: {e}"))?;
    if bytes.len() == 1 << 22 {
        return Err("protected contract too large".into());
    }
    let saved: Value =
        serde_json::from_slice(&bytes).map_err(|e| format!("invalid protected contract: {e}"))?;
    let names = saved["editable"]
        .as_str()
        .ok_or("missing editable functions")?;
    let current = snapshot(project, &project.contracts.borrow(), names)?;
    if current != saved {
        let field = current
            .as_object()
            .unwrap()
            .keys()
            .find(|k| current[*k] != saved[*k])
            .map(String::as_str)
            .unwrap_or("format");
        return Err(format!("protected contract changed ({field})"));
    }
    // Bind exactly the bytes that were compared, without reopening the task.
    Ok(digest(&bytes))
}

pub(super) fn emit(
    project: &Project<'_>,
    session: &ContractSession,
    path: &Path,
    names: &str,
) -> Result<(), String> {
    let current = snapshot(project, session, names)?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut file = tempfile::NamedTempFile::new_in(parent).map_err(|e| e.to_string())?;
    writeln!(file, "{}", serde_json::to_string_pretty(&current).unwrap())
        .map_err(|e| e.to_string())?;
    if file.as_file().metadata().map_err(|e| e.to_string())?.len() >= 1 << 22 {
        return Err("protected contract too large".into());
    }
    file.persist_noclobber(path)
        .map_err(|e| format!("cannot create protected contract: {e}"))?;
    Ok(())
}
