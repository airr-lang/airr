use crate::{
    diagnostic::Diagnostic,
    runtime::{self, Data, Frame, Host},
    value::{Ty, Value},
};
use melior::ExecutionEngine;
use melior::ir::Module;
use runtime::workers::{Code, Entry};
use std::{
    cell::RefCell,
    sync::{Arc, Weak},
};

pub(super) enum Engine {
    Local(ExecutionEngine),
    Workers {
        entry: Entry,
        code: Code,
        engine: Option<ExecutionEngine>,
    },
}

// LLVM engines are owned and destroyed on the compiling thread. A detached
// AirR worker holds the entry table until it has returned from native code.
struct Retired(Vec<(Weak<Vec<Entry>>, ExecutionEngine)>);
thread_local! { static RETIRED: RefCell<Retired> = const { RefCell::new(Retired(Vec::new())) }; }

impl Drop for Retired {
    fn drop(&mut self) {
        for (entries, engine) in self.0.drain(..) {
            if entries.strong_count() > 0 {
                // The CLI thread is exiting. Keep native text mapped for any
                // detached workers until the OS tears down the process.
                std::mem::forget(engine);
            }
        }
    }
}

impl Drop for Engine {
    fn drop(&mut self) {
        if let Self::Workers { code, engine, .. } = self
            && Arc::strong_count(&code.entries) > 1
        {
            RETIRED.with_borrow_mut(|cache| {
                cache
                    .0
                    .push((Arc::downgrade(&code.entries), engine.take().unwrap()))
            });
        }
    }
}

fn lookup(engine: &ExecutionEngine, name: &str) -> Result<Entry, Diagnostic> {
    let address = engine.lookup(name);
    if address.is_null() {
        return Err(Diagnostic::compiler(format!("missing native entry {name}")));
    }
    // SAFETY: lower emits each requested symbol as u64(void *, u64 *).
    Ok(unsafe { std::mem::transmute::<*mut (), Entry>(address) })
}

impl Engine {
    pub fn new(module: &Module<'_>, workers: usize) -> Result<Self, Diagnostic> {
        RETIRED.with_borrow_mut(|cache| cache.0.retain(|(entries, _)| entries.strong_count() > 0));
        let engine = engine(module)?;
        if workers == 0 {
            return Ok(Self::Local(engine));
        }
        let entry = lookup(&engine, runtime::ENTRY)?;
        let entries = (0..workers)
            .map(|i| lookup(&engine, &runtime::workers::symbol(i)))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self::Workers {
            entry,
            code: Code {
                entries: Arc::new(entries),
                ..Default::default()
            },
            engine: Some(engine),
        })
    }

    pub fn materialize(&self) -> Result<(), Diagnostic> {
        if let Self::Local(engine) = self {
            lookup(engine, runtime::ENTRY)?;
        }
        Ok(())
    }
}

pub(super) fn engine(module: &melior::ir::Module<'_>) -> Result<ExecutionEngine, Diagnostic> {
    let engine =
        ExecutionEngine::new(module, 1, &[], false, false).map_err(Diagnostic::compiler)?;
    for (name, address) in runtime::symbols() {
        // SAFETY: lower declares the exact C signature of each runtime callback.
        unsafe { engine.register_symbol(name, address) };
    }
    Ok(engine)
}

pub(super) fn invoke(
    engine: &Engine,
    outputs: &[Ty],
    data: Data,
    errors: &[Diagnostic],
    inputs: &[u64],
    host: Host<'_>,
) -> Result<Vec<Value>, Diagnostic> {
    let mut words = vec![0u64; data.scratch_words(inputs.len().max(outputs.len()))];
    words[..inputs.len()].copy_from_slice(inputs);
    let mut frame = Frame::new(data, host);
    let mut status = 0u64;
    let mut frame_ptr = &raw mut frame;
    let mut result_ptr = words.as_mut_ptr();
    match engine {
        Engine::Local(engine) => {
            // SAFETY: the packed entry accepts the two aligned pointers above
            // and returns one i64. The frame and scratch outlive the call.
            unsafe {
                engine.invoke_packed(
                    runtime::ENTRY,
                    &mut [
                        (&raw mut frame_ptr).cast(),
                        (&raw mut result_ptr).cast(),
                        (&raw mut status).cast(),
                    ],
                )
            }
            .map_err(Diagnostic::compiler)?;
        }
        Engine::Workers { entry, code, .. } => {
            frame.code = code.clone();
            // SAFETY: lookup checked this native entry and code keeps it live.
            status = unsafe { entry(frame_ptr.cast(), words.as_mut_ptr()) };
        }
    }
    if status != 0 {
        if let Some(error) = frame.propagated {
            return Err(error);
        }
        let mut diagnostic = errors
            .get((status - 1) as usize)
            .cloned()
            .unwrap_or_else(|| Diagnostic::compiler("invalid JIT error code"));
        if let Some(detail) = frame.detail {
            diagnostic.message = detail;
        }
        return Err(diagnostic);
    }
    outputs
        .iter()
        .zip(words)
        .map(|(ty, bits)| {
            frame
                .data
                .heap
                .decode(ty, bits)
                .ok_or_else(|| Diagnostic::compiler("invalid JIT result"))
        })
        .collect()
}
