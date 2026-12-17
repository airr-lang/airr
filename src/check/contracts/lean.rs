//! An explicitly selected source read can use an external proof. Lean
//! is only an evidence producer. Replay never opens the file or runs Lean.
use super::{Conditions, Diagnostic, Position, Solver, error};
use crate::cfg::{ReadAction, ReadRequest};
use crate::lean::evidence::{compile, read, template};
use airr_proof_ir::vc::{Goal, Proof, Validated, digest};
use anyhow::{Result, ensure};
use serde_json::{Value, json};

const TEMPLATE: &str = r#"import Std

-- AirR separately checks nonnegativity, machine limits and both premises.
theorem readA (i n lenA : Nat) (active : i < n) (ha : n ≤ lenA) :
    i < lenA := by
  sorry
"#;

// A write, a logical read in an ensures clause and an executable read
// may all have the same formula. Keep the executable operation identity.
pub(super) fn read_operation(target: &Value, host: Option<&Solver>, goal: &Goal) -> Option<usize> {
    if target["module"] != 0 || !target["caller"].is_null() {
        return None;
    }
    if let Some(solver) = host {
        let sites = &solver.trace.as_ref()?.sites;
        return (goal.kind == "index bounds"
            && sites.iter().any(|s| {
                s.action == "read"
                    && s.end == goal.operation + 1
                    && (s.position.line, s.position.column) == (goal.line, goal.column)
            }))
        .then_some(goal.operation);
    }
    let op = target["goal_operations"][goal.operation].as_u64()? as usize;
    (goal.kind.starts_with("no_oob_idx op=")
        && target["device"]["accesses"]
            .as_array()?
            .iter()
            .any(|s| s["operation"] == op && s["store"] == false))
    .then_some(op)
}

pub(super) fn select(
    request: &ReadRequest,
    target: &Value,
    host: Option<&Solver>,
    vc: &Conditions,
    checked: &Validated<'_>,
    found: &mut bool,
) -> Result<Option<(usize, Proof)>, Diagnostic> {
    if target["function"] != request.function {
        return Ok(None);
    }
    let op = request.operation;
    let goal = vc
        .goals
        .iter()
        .find(|g| read_operation(target, host, g) == Some(op));
    let Some(goal) = goal else { return Ok(None) };
    let pos = Position {
        line: goal.line,
        column: goal.column,
    };
    let id = goal.operation;
    let mut run = || -> Result<Option<(usize, Proof)>> {
        ensure!(!*found, "ambiguous read operation");
        *found = true;
        let model = checked.read_model(id)?;
        let header = format!(
            "-- airr-read {}",
            json!({
                "function": request.function, "operation": op, "line": goal.line, "column": goal.column,
                "bits": 64, "translation": model, "unit": digest(&serde_json::to_vec(target)?),
            })
        );
        let evidence = match request.action {
            ReadAction::Export => {
                template(&request.file, &header, TEMPLATE)?;
                eprintln!(
                    "Lean goal {}:{op} readA pending {}",
                    request.function,
                    request.file.display()
                );
                return Ok(None);
            }
            ReadAction::Lean => {
                let source = read(&request.file)?;
                ensure!(
                    source.lines().next() == Some(&header),
                    "Lean goal changed or missing source binding"
                );
                compile(&source, &["readA"])?
            }
            ReadAction::ProofIr => read(&request.file)?,
        };
        Ok(Some((id, checked.prove_read_bound(id, evidence)?)))
    };
    run().map_err(|why| error(pos, format!("{}:{op} readA: {why:#}", request.function)))
}
