use super::{Data, Frame, Host, Process, owners::Owners};
use crate::{
    diagnostic::{Diagnostic, Position},
    value::{ThreadOp, Ty, Value},
};
use std::{ffi::c_void, io, sync::Arc, thread};

pub type Entry = unsafe extern "C" fn(*mut c_void, *mut u64) -> u64;
pub type RustEntry = fn(&mut Frame<'_>, &[u64]) -> Result<u64, Diagnostic>;

pub struct RustWorker {
    pub entry: RustEntry,
    pub metadata: &'static str,
}

pub fn symbol(index: usize) -> String {
    format!("__airr_worker_{index}")
}

#[derive(Clone, Default)]
pub struct Code {
    pub entries: Arc<Vec<Entry>>,
    pub rust: &'static [RustWorker],
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct Worker {
    pub index: usize,
    pub image: Arc<[u8]>,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Image {
    pub data: Data,
    pub output: Ty,
    pub errors: Vec<Diagnostic>,
}

pub(super) type Handle = thread::JoinHandle<Result<(Value, Owners), Diagnostic>>;

fn thread_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new("ThreadError", Position::START, message)
}

pub(super) fn execute(
    worker: &Worker,
    inputs: &[Value],
    mut process: Process,
    code: Code,
) -> Result<(Value, Owners), Diagnostic> {
    let value = run(
        worker,
        &mut process,
        code,
        None,
        |heap| inputs.iter().map(|v| heap.encode(v)).collect(),
        |heap, ty, bits| {
            heap.decode(ty, bits)
                .ok_or_else(|| thread_error("invalid worker result"))
        },
    )?;
    let owners = process.owners.transfer(&value, 0);
    Ok((value, owners))
}

pub(super) fn run<R>(
    worker: &Worker,
    process: &mut Process,
    code: Code,
    cancel: Option<Arc<std::sync::atomic::AtomicBool>>,
    encode: impl FnOnce(&mut super::collections::Heap) -> Vec<u64>,
    decode: impl FnOnce(&super::collections::Heap, &Ty, u64) -> Result<R, Diagnostic>,
) -> Result<R, Diagnostic> {
    // Compiled workers share a flat static table. Nested workers reference an
    // index, so their metadata is stored once regardless of nesting depth.
    let rust = code.rust.get(worker.index);
    let metadata = rust.map_or(&*worker.image, |worker| worker.metadata.as_bytes());
    let Image {
        mut data,
        output,
        errors,
    } = serde_json::from_slice(metadata).map_err(Diagnostic::compiler)?;
    let mut words = encode(&mut data.heap);

    let mut captured = process.env.stdout.clone();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let mut frame = Frame::new(
        data,
        Host {
            process,
            input: None,
            output: captured
                .as_mut()
                .map_or(&mut stdout as &mut dyn io::Write, |b| b),
            error: &mut stderr,
        },
    );
    frame.code = code;
    frame.cancel = cancel;
    if let Some(worker) = rust {
        let bits = (worker.entry)(&mut frame, &words)?;
        return decode(&frame.data.heap, &output, bits);
    }
    let entry = *frame
        .code
        .entries
        .get(worker.index)
        .ok_or_else(|| thread_error("missing worker entry"))?;
    words.resize(frame.data.scratch_words(words.len()), 0);
    // SAFETY: the compiler emits this exact ABI for every worker. The frame
    // and aligned scratch words are exclusive to this thread for the call.
    let status = unsafe { entry((&raw mut frame).cast(), words.as_mut_ptr()) };
    if status != 0 {
        if let Some(error) = frame.propagated {
            return Err(error);
        }
        let mut error = errors
            .get(status as usize - 1)
            .cloned()
            .ok_or_else(|| thread_error("invalid worker status"))?;
        if let Some(message) = frame.detail {
            error.message = message;
        }
        return Err(error);
    }
    decode(&frame.data.heap, &output, words[0])
}

pub(super) fn join(handle: Handle) -> Result<(Value, Owners), Diagnostic> {
    handle.join().map_err(|_| thread_error("worker panicked"))?
}

pub(super) fn spawn(
    frame: &mut Frame<'_>,
    index: usize,
    types: &[Ty],
    args: &[u64],
) -> Result<Handle, String> {
    let worker = frame
        .data
        .workers
        .get(index)
        .ok_or("missing worker image")?
        .clone();
    let values = types
        .iter()
        .zip(args)
        .map(|(ty, &word)| {
            frame
                .data
                .heap
                .decode(ty, word)
                .ok_or("invalid worker input")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut process = frame.host.process.worker(&values[0]);
    for value in &values[1..] {
        frame
            .host
            .process
            .owners
            .share(value, &mut process.owners)?;
    }
    let code = frame.code.clone();
    thread::Builder::new()
        .spawn(move || execute(&worker, &values, process, code))
        .map_err(|e| e.to_string())
}

pub(super) fn operation(
    frame: &mut Frame<'_>,
    op: ThreadOp,
    types: Vec<Ty>,
    args: &[u64],
) -> Result<u64, String> {
    match op {
        ThreadOp::Collect(..) | ThreadOp::Reduce(..) | ThreadOp::Fork(..) => {
            super::parallel::operation(frame, op, &types, args)
        }
        ThreadOp::Cancelled => {
            Ok(u64::from(frame.cancel.as_ref().is_some_and(|c| {
                c.load(std::sync::atomic::Ordering::Relaxed)
            })))
        }
        ThreadOp::Apply => unreachable!("compile-time callback sequence"),
        ThreadOp::Id => Ok(crate::host_std::thread_id() as u64),
        ThreadOp::Name => {
            let thread = std::thread::current();
            let name = thread.name();
            let text = frame.data.heap.string(name.unwrap_or_default().into());
            Ok(frame.data.heap.words(vec![u64::from(name.is_some()), text]))
        }
        ThreadOp::Scope(_) => {
            let id = frame.scopes.begin();
            Ok(frame.data.heap.words(vec![id]))
        }
        ThreadOp::ScopedSpawn(index, count, _, writes) => {
            super::scoped::spawn(frame, index, count, writes.0, &types, args)
        }
        ThreadOp::ScopeWait(_) => {
            let id = frame.data.heap.box_owner(args[0]);
            frame.scopes.wait(id).map(|()| 0).map_err(|e| {
                let msg = e.message.clone();
                frame.propagated = Some(e);
                msg
            })
        }
        ThreadOp::ScopeMerge(root) => {
            let id = frame.data.heap.box_owner(args[0]);
            let value = frame
                .data
                .heap
                .decode(&types[1], args[1])
                .ok_or("invalid scoped source")?;
            let v = frame
                .scopes
                .merge(&mut frame.host.process.owners, id, &root, value)?;
            Ok(frame.data.heap.encode(&v))
        }
        ThreadOp::ScopeEnd => {
            let id = frame.data.heap.box_owner(args[0]);
            frame.scopes.end(id);
            Ok(0)
        }
        ThreadOp::Spawn(index, scope, _) => {
            let handle = spawn(frame, index, &types, args)?;
            let owner = frame.host.process.owners.thread(scope, handle);
            Ok(frame.data.heap.words(vec![owner]))
        }
        ThreadOp::Join(scope) => {
            let owner = frame.data.heap.box_owner(args[0]);
            let result = if matches!(&types[0],Ty::Struct(s) if s.is_scoped_handle()) {
                let slot = frame.data.heap.scope_task(args[0]);
                frame.scopes.join(owner, slot)
            } else {
                join(
                    frame
                        .host
                        .process
                        .owners
                        .join(owner)
                        .ok_or("thread handle was already consumed")?,
                )
            };
            match result {
                Ok((value, owners)) => {
                    frame.host.process.owners.receive(owners, scope);
                    Ok(frame.data.heap.encode(&value))
                }
                Err(error) => {
                    let message = error.message.clone();
                    frame.propagated = Some(error);
                    Err(message)
                }
            }
        }
    }
}
