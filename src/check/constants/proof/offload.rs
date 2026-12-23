//! A project owns the authorized workers. A tactic only gets to name one and
//! exchange plain data. It cannot change the path or receive a proof handle.
use super::{
    Call, Compiler, Diagnostic, GoalOp, Instruction, Operator, Position, Project, Ty, Value,
    writable,
};
use crate::value::ProofOp;
use airr_proof_ir::WorkerHint;
use anyhow::{anyhow, ensure};
#[cfg(all(feature = "compiler", target_os = "linux"))]
use std::{
    cell::{RefCell, RefMut},
    collections::HashMap,
    rc::Rc,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

pub(super) fn logical_name(name: &str) -> bool {
    !name.is_empty() && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn missing(name: &str, device: &str, capability: &str) -> anyhow::Error {
    if !logical_name(name) {
        return anyhow!("expected a logical proof worker name");
    }
    if !cfg!(all(feature = "compiler", target_os = "linux")) {
        return anyhow!("proof workers require the native Linux compiler");
    }
    let hint = WorkerHint {
        name: name.into(),
        device: device.into(),
        capability: capability.into(),
        strategy: None,
    };
    anyhow!("missing {}", hint.option()).context(hint)
}

pub(super) fn diagnostic(pos: Position, error: anyhow::Error) -> Diagnostic {
    if let Some(hint) = error.downcast_ref::<WorkerHint>() {
        Diagnostic::new("ProofError", pos, error.root_cause().to_string())
            .with_worker_hint(Some(hint))
    } else {
        Diagnostic::new("ProofError", pos, format!("{error:#}"))
    }
}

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
        if self.project.cfg.single_file {
            return Err(Diagnostic::new(
                "ProofError",
                pos,
                "proof workers require the native compiler",
            ));
        }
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

#[cfg(all(feature = "compiler", target_os = "linux"))]
#[derive(Default)]
pub(in crate::check::constants) struct Workers {
    sessions: HashMap<(String, String), RefCell<airr_host_std::proof_search::Session>>,
    cancelled: Arc<AtomicBool>,
}

#[cfg(all(feature = "compiler", target_os = "linux"))]
impl Workers {
    pub(in crate::check::constants) fn new(cfg: &crate::cfg::Cfg) -> Self {
        Self {
            cancelled: cfg
                .proof_cancel
                .as_ref()
                .map(|flag| flag.0.clone())
                .unwrap_or_default(),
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
#[derive(Clone, Default)]
pub(in crate::check::constants) struct Search {
    #[cfg(all(feature = "compiler", target_os = "linux"))]
    active: Option<(Rc<Workers>, Instant)>,
}

impl Project<'_> {
    // Share the authorized CPU session, cancellation flag and one deadline
    // across all branches of this goal. Only row coefficients leave AirR.
    pub(in crate::check) fn vc_lp_worker(
        &self,
    ) -> Option<impl FnMut(usize, &[i64]) -> anyhow::Result<Vec<i64>> + use<>> {
        if self.cfg.single_file || self.cfg.proof_workers.is_empty() {
            return None;
        }
        let search = Search::new(self);
        if !search.has_worker("vc_lp").ok()? {
            return None;
        }
        Some(move |width, rows: &[i64]| {
            let mut input = vec![-10, width as i64];
            input.extend_from_slice(rows);
            search.request_vector("vc_lp", &input)
        })
    }
}

impl Search {
    pub(super) fn new(project: &Project<'_>) -> Self {
        #[cfg(not(all(feature = "compiler", target_os = "linux")))]
        let _ = project;
        Self {
            #[cfg(all(feature = "compiler", target_os = "linux"))]
            active: (project.cfg.proof_cancel.is_some()
                || !project.constants.workers.sessions.is_empty())
            .then(|| {
                let timeout = Duration::from_secs(project.constants.limits.timeout as u64);
                (project.constants.workers.clone(), Instant::now() + timeout)
            }),
        }
    }

    pub(in crate::check::constants) fn check(
        &self,
        pos: super::Position,
    ) -> Result<(), Diagnostic> {
        #[cfg(not(all(feature = "compiler", target_os = "linux")))]
        let _ = pos;
        #[cfg(all(feature = "compiler", target_os = "linux"))]
        if let Some((workers, deadline)) = &self.active {
            if workers.cancelled.load(Ordering::Acquire) {
                return Err(Diagnostic::new("ProofError", pos, "proof search cancelled"));
            }
            // A cancellation flag alone does not impose the worker timeout
            // on a native strategy. Search trees enforce their own limits.
            if !workers.sessions.is_empty() && Instant::now() >= *deadline {
                return Err(Diagnostic::new("ProofError", pos, "proof search timed out"));
            }
        }
        Ok(())
    }

    #[cfg(all(feature = "compiler", target_os = "linux"))]
    fn session(
        &self,
        name: &str,
        device: &str,
    ) -> Option<(
        RefMut<'_, airr_host_std::proof_search::Session>,
        Duration,
        &AtomicBool,
    )> {
        let (workers, deadline) = self.active.as_ref()?;
        let session = workers.sessions.get(&(name.into(), device.into()))?;
        let time = deadline.saturating_duration_since(Instant::now());
        Some((session.borrow_mut(), time, &workers.cancelled))
    }

    pub(super) fn has_worker(&self, name: &str) -> anyhow::Result<bool> {
        ensure!(logical_name(name), "expected a logical proof worker name");
        #[cfg(all(feature = "compiler", target_os = "linux"))]
        if let Some((workers, _)) = &self.active {
            return Ok(workers.sessions.contains_key(&(name.into(), "cpu".into())));
        }
        Ok(false)
    }

    pub(super) fn request_vector(&self, name: &str, input: &[i64]) -> anyhow::Result<Vec<i64>> {
        #[cfg(all(feature = "compiler", target_os = "linux"))]
        if let Some((mut session, time, cancelled)) = self.session(name, "cpu") {
            return session
                .search_vector(input, time, cancelled)
                .map_err(|e| anyhow!("proof worker {name}@cpu: {e}"));
        }
        #[cfg(not(all(feature = "compiler", target_os = "linux")))]
        let _ = input;
        Err(missing(name, "cpu", "vector search"))
    }

    pub(super) fn request_decoded<T>(
        &self,
        name: &str,
        format: u32,
        input: &[u8],
        limit: usize,
        decode: impl FnOnce(&mut airr_host_std::proof_search::CandidateReader<'_>) -> std::io::Result<T>,
    ) -> anyhow::Result<airr_host_std::proof_search::SearchReply<T>> {
        ensure!(logical_name(name), "expected a logical proof worker name");
        #[cfg(all(feature = "compiler", target_os = "linux"))]
        if let Some((mut session, time, cancelled)) = self.session(name, "cpu") {
            return session
                .search_decoded(format, input, limit, time, cancelled, decode)
                .map_err(|e| anyhow!("proof worker {name}@cpu: {e}"));
        }
        #[cfg(not(all(feature = "compiler", target_os = "linux")))]
        let _ = (format, input, limit, decode);
        Err(missing(
            name,
            "cpu",
            &format!("binary search format {format}"),
        ))
    }

    pub(super) fn request(
        &self,
        name: &str,
        device: &str,
        input: i64,
    ) -> anyhow::Result<Option<i64>> {
        ensure!(logical_name(name), "expected a logical proof worker name");
        let choices: &[&str] = match device {
            "auto" => &["cpu", "cuda:0"],
            "cpu" => &["cpu"],
            "cuda:0" => &["cuda:0"],
            _ => return Err(anyhow!("offload expects device cpu, cuda:0 or auto")),
        };
        #[cfg(all(feature = "compiler", target_os = "linux"))]
        for &backend in choices {
            let Some((mut session, time, cancelled)) = self.session(name, backend) else {
                continue;
            };
            // This is still untrusted data. Only the original goal's kernel
            // check can accept the term that the strategy builds from it.
            return session
                .search(input, time, cancelled, |_, code| Ok(Some(code)))
                .map_err(|e| anyhow!("proof worker {name}@{backend}: {e}"));
        }
        #[cfg(not(all(feature = "compiler", target_os = "linux")))]
        let _ = (choices, input);
        if device == "auto" {
            Ok(None)
        } else {
            Err(missing(name, device, "scalar search"))
        }
    }
}
