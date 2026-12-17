//! A project owns the authorized workers. A tactic only gets to name one and
//! exchange a scalar. It cannot change the path or receive a proof handle.
use super::{
    Call, Compiler, Diagnostic, GoalOp, Instruction, Operator, Project, Ty, Value, writable,
};
use crate::value::ProofOp;
#[cfg(target_os = "linux")]
use std::{cell::RefCell, collections::HashMap, sync::atomic::AtomicBool};
use std::{
    rc::Rc,
    time::{Duration, Instant},
};

impl Compiler<'_, '_> {
    pub(super) fn proof_offload(
        &mut self,
        module: usize,
        receiver: usize,
        call: Call<'_>,
        args: &[usize],
        writable: bool,
    ) -> Result<usize, Diagnostic> {
        let pos = call.pos;
        let receiver_name = if writable { "ctx" } else { "goal" };
        if self.const_progress.nested_block {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "use {receiver_name}.offload in the strategy body, outside nested const evaluation"
                ),
            ));
        }
        if !matches!(args.len(), 2 | 3)
            || call
                .arguments
                .iter()
                .enumerate()
                .any(|(i, a)| a.label.is_some() && !(i == 2 && a.label == Some("device")))
            || self.steps[args[0]].ty != Ty::String
            || self.steps[args[1]].ty != Ty::I64
            || args
                .get(2)
                .is_some_and(|&id| self.steps[id].ty != Ty::String)
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "expected {receiver_name}.offload(worker: String, input: i64, device = \"auto\")"
                ),
            ));
        }
        let device = if let Some(&device) = args.get(2) {
            device
        } else {
            self.push(
                module,
                Instruction::Literal(Value::String("auto".into())),
                pos,
            )?
        };
        let op = if writable {
            let Ty::Enum(out) = self.project.result_type(
                Ty::Struct(writable::candidate()),
                Ty::Struct(writable::error_type()),
                pos,
            )?
            else {
                unreachable!()
            };
            Operator::ProofContext(ProofOp::Offload, out)
        } else {
            Operator::ProofQuery(GoalOp::Offload, self.option_of(Ty::I64, pos)?)
        };
        self.push(
            module,
            Instruction::Apply(op, vec![receiver, args[0], args[1], device]),
            pos,
        )
    }
}

#[derive(Default)]
pub(in crate::check::constants) struct Workers {
    #[cfg(target_os = "linux")]
    sessions: HashMap<(String, String), RefCell<airr_host_std::proof_search::Session>>,
}

impl Workers {
    pub(in crate::check::constants) fn new(cfg: &crate::cfg::Cfg) -> Self {
        #[cfg(not(target_os = "linux"))]
        let _ = cfg;
        Self {
            #[cfg(target_os = "linux")]
            sessions: cfg
                .proof_workers
                .iter()
                .map(|(key, path)| {
                    let session = airr_host_std::proof_search::Session::new(path);
                    (key.clone(), RefCell::new(session))
                })
                .collect(),
        }
    }
}

// One deadline for the invocation, including nested tactics and retries.
// Neither the deadline nor the session's request counter is snapshotted.
pub(super) struct Search {
    workers: Rc<Workers>,
    deadline: Instant,
}

impl Search {
    pub(super) fn new(project: &Project<'_>) -> Self {
        Self {
            workers: project.constants.workers.clone(),
            deadline: Instant::now() + Duration::from_secs(project.constants.limits.timeout as u64),
        }
    }

    pub(super) fn request(
        &self,
        name: &str,
        device: &str,
        input: i64,
    ) -> Result<Option<i64>, String> {
        let choices: &[&str] = match device {
            "auto" => &["cpu", "cuda:0"],
            "cpu" => &["cpu"],
            "cuda:0" => &["cuda:0"],
            _ => return Err("offload expects device cpu, cuda:0 or auto".into()),
        };
        #[cfg(target_os = "linux")]
        for &backend in choices {
            let Some(session) = self.workers.sessions.get(&(name.into(), backend.into())) else {
                continue;
            };
            // This is still untrusted data. Only the original goal's kernel
            // check can accept the term that the strategy builds from it.
            let time = self.deadline.saturating_duration_since(Instant::now());
            return session
                .borrow_mut()
                .search(input, time, &AtomicBool::new(false), |_, code| {
                    Ok(Some(code))
                })
                .map_err(|e| format!("proof worker {name}@{backend}: {e}"));
        }
        #[cfg(not(target_os = "linux"))]
        let _ = (choices, input, &self.workers, self.deadline);
        if device == "auto" {
            Ok(None)
        } else {
            Err(format!("missing --proof-worker {name}@{device}=PATH"))
        }
    }
}
