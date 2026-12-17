//! Keep attribution with the event. A driver call can report an earlier
//! asynchronous failure, even one from a different stream.
use super::{Driver, Error};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt::{self, Write};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CudaSite {
    pub location: &'static str,
    pub operation: Option<usize>,
}

thread_local! {
    static SITE: Cell<Option<CudaSite>> = const { Cell::new(None) };
}

/// Only scope synchronous calls or individual polls, never a suspended future.
#[doc(hidden)]
pub fn with_cuda_site<T>(location: &'static str, operation: usize, run: impl FnOnce() -> T) -> T {
    at_site(location, Some(operation), run)
}

pub(super) fn at_site<T>(
    location: &'static str,
    operation: Option<usize>,
    run: impl FnOnce() -> T,
) -> T {
    struct Restore(Option<CudaSite>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SITE.set(self.0);
        }
    }
    let _guard = Restore(SITE.replace(Some(CudaSite {
        location,
        operation,
    })));
    run()
}

impl fmt::Display for CudaSite {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.location)?;
        if let Some(op) = self.operation {
            write!(f, " op={op}")?;
        }
        Ok(())
    }
}

/// The observed API and status are facts. Candidate launches are diagnostic
/// context, not a claim that the observed event caused the error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CudaFailure {
    pub device: i32,
    pub context: Option<u64>,
    pub library: &'static str,
    pub api: String,
    pub code: i32,
    pub name: String,
    pub message: String,
    pub phase: &'static str,
    pub submission: Option<u64>,
    pub stream: Option<usize>,
    pub candidates: String,
    pub observed: Option<CudaSite>,
    pub oom_snapshot: Option<String>,
    details: Vec<String>,
}

impl fmt::Display for CudaFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for prefix in self.details.iter().rev() {
            write!(f, "{prefix}: ")?;
        }
        write!(
            f,
            "{}: {} ({}) {} [observed={} phase={} cuda:{}",
            self.api, self.name, self.code, self.message, self.library, self.phase, self.device
        )?;
        if let Some(ctx) = self.context {
            write!(f, " context={ctx}")?;
        }
        if let Some(stream) = self.stream {
            write!(f, " stream={stream:#x}")?;
        }
        if let Some(id) = self.submission {
            write!(f, " submission={id}")?;
        }
        if let Some(site) = self.observed {
            write!(f, " at={site}")?;
        }
        write!(f, "]{}", self.candidates)?;
        if let Some(snapshot) = &self.oom_snapshot {
            write!(f, "\n  {snapshot}")?;
        }
        Ok(())
    }
}

#[cfg(any(feature = "simt", feature = "cutile", feature = "tensor-ir"))]
impl Error {
    pub(in super::super) fn cuda_detail(self, prefix: String) -> Self {
        match self {
            Self::Cuda(mut problem) => {
                problem.details.push(prefix);
                Self::Cuda(problem)
            }
            e => Self::Backend(format!("{prefix}: {e}")),
        }
    }
}

pub(super) fn storage_id() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

#[derive(Clone)]
pub(super) struct StorageInfo {
    pub id: u64,
    pub bytes: usize,
    pub ty: &'static str,
    pub shape: Rc<[i64]>,
}

impl StorageInfo {
    pub fn new(bytes: usize) -> Self {
        Self {
            id: storage_id(),
            bytes,
            ty: "bytes",
            shape: Rc::from([]),
        }
    }
}

#[derive(Clone, Default)]
pub(in super::super) struct Command {
    pub symbol: &'static str,
    pub dims: Option<([u32; 3], [u32; 3], u32)>,
    pub sources: Rc<[&'static str]>,
}

impl From<&'static str> for Command {
    fn from(symbol: &'static str) -> Self {
        Self {
            symbol,
            ..Self::default()
        }
    }
}

struct Submission {
    stream: usize,
    site: Option<CudaSite>,
    command: Command,
    storage: Vec<StorageInfo>,
    truncated: bool,
    // A replay replaces the previous event without synchronizing. Keep
    // the range of still unobserved replays, without retaining an event chain.
    first: u64,
}

impl Submission {
    fn describe(&self, out: &mut String, id: u64, trace: bool) -> fmt::Result {
        let c = &self.command;
        write!(out, " submission={id}")?;
        if self.first != id {
            write!(out, " replay_range={}..={id}", self.first)?;
        }
        if !trace {
            write!(out, " stream={:#x} kernel={}", self.stream, c.symbol)?;
        }
        let backend = match c.symbol {
            "graph_launch" => "graph",
            "tensor_ir" => "TensorIR(call-site)",
            "airr_simt" => "SIMT",
            "airr_cute" => "CuTe",
            "airr_layout" => "layout.copy",
            _ if c.symbol.starts_with("airr_tile") => "Tile",
            _ => "CUDA",
        };
        write!(out, " backend={backend}")?;
        if let Some(site) = self.site {
            write!(out, " source={site}")?;
        }
        if let Some((grid, block, shared)) = c.dims {
            write!(out, " grid={grid:?} block={block:?} shared_bytes={shared}")?;
        }
        if !c.sources.is_empty() {
            write!(out, " nodes={:?}", &c.sources[..c.sources.len().min(8)])?;
            if c.sources.len() > 8 {
                write!(out, "+{}", c.sources.len() - 8)?;
            }
        }
        for b in &self.storage {
            write!(
                out,
                " storage={}({} {:?} dense {}B)",
                b.id, b.ty, b.shape, b.bytes
            )?;
        }
        if self.truncated {
            out.push_str(" ... (storage list truncated)");
        }
        Ok(())
    }
}

type Entries = Rc<RefCell<BTreeMap<u64, Submission>>>;

pub(super) struct Records {
    pub ordinal: i32,
    pub context: Option<u64>,
    entries: Entries,
    #[cfg(any(feature = "simt", feature = "cutile", feature = "tensor-ir"))]
    pub sync_after_launch: bool,
}

impl Records {
    pub fn new(ordinal: i32) -> Self {
        Self {
            ordinal,
            context: None,
            entries: Default::default(),
            #[cfg(any(feature = "simt", feature = "cutile", feature = "tensor-ir"))]
            sync_after_launch: std::env::var_os("AIRR_CUDA_SYNC_AFTER_LAUNCH")
                .is_some_and(|v| v == "1"),
        }
    }

    pub fn retained(&mut self) {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        self.context = Some(NEXT.fetch_add(1, Ordering::Relaxed));
    }

    #[cfg(any(test, feature = "simt", feature = "cutile", feature = "tensor-ir"))]
    pub fn start(
        &self,
        stream: super::Handle,
        command: Command,
        mut storage: impl Iterator<Item = StorageInfo>,
        prior: Option<&Ticket>,
    ) -> Ticket {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let first = prior
            .and_then(|t| self.entries.borrow().get(&t.id).map(|p| p.first))
            .unwrap_or(id);
        let item = Submission {
            stream: stream as usize,
            command,
            storage: storage.by_ref().take(12).collect(),
            truncated: storage.next().is_some(),
            site: SITE.get(),
            first,
        };
        self.entries.borrow_mut().insert(id, item);
        Ticket {
            id,
            entries: self.entries.clone(),
        }
    }

    #[cold]
    fn snapshot(&self, observed: Option<u64>) -> String {
        let pending = self.entries.borrow();
        if pending.is_empty() {
            return String::new();
        }
        let mut out = format!(" pending_candidates={} (local, unconfirmed)", pending.len());
        // Always include the event being observed, even for long chains.
        let focus = observed.and_then(|id| pending.get_key_value(&id));
        for (&id, item) in focus
            .into_iter()
            .chain(pending.iter().rev().filter(|(k, _)| Some(**k) != observed))
            .take(8)
        {
            out.push_str("\n  candidate");
            let _ = item.describe(&mut out, id, false);
        }
        if pending.len() > 8 {
            let _ = write!(
                out,
                "\n  omitted={} id_range={}..={}",
                pending.len() - 8,
                pending.first_key_value().unwrap().0,
                pending.last_key_value().unwrap().0
            );
        }
        out
    }

    #[cold]
    pub fn error(&self, api: &str, code: i32, name: String, message: String) -> Error {
        let phase = if self.context.is_none() {
            "initialize"
        } else if api.starts_with("cuMemcpy") {
            "transfer"
        } else if api.starts_with("cuMem") {
            "memory"
        } else if api.starts_with("cuModule") {
            "load"
        } else if api.contains("Query") || api.contains("Synchronize") {
            "observe"
        } else if api.contains("Capture") || api.contains("Graph") && api != "cuGraphLaunch" {
            "graph"
        } else {
            "submit"
        };
        Error::Cuda(Box::new(CudaFailure {
            device: self.ordinal,
            context: self.context,
            library: "CUDA driver",
            api: api.into(),
            code,
            name,
            message,
            phase,
            submission: None,
            stream: None,
            candidates: self.snapshot(None),
            observed: SITE.get(),
            oom_snapshot: None,
            details: vec![],
        }))
    }
}

#[cfg(feature = "tensor-ir")]
impl super::Device {
    /// TensorIR returns a logical status plus a callback message. Never
    /// interpret that logical value as a CUDA driver error code.
    pub(in super::super) fn tensor_ir_failure(
        &self,
        api: &str,
        value: i8,
        detail: String,
    ) -> Error {
        let mut err =
            self.driver
                .records
                .error(api, i32::from(value), "LogicalResult".into(), detail);
        if let Error::Cuda(failure) = &mut err {
            failure.library = "TensorIR";
            if api.starts_with("Load") {
                failure.phase = "load";
            }
        }
        err
    }
}

/// The registry holds only value metadata. It cannot keep a buffer, stream,
/// module, or CUDA context alive.
pub(super) struct Ticket {
    pub id: u64,
    entries: Entries,
}

impl Ticket {
    pub fn retire(&self) {
        self.entries.borrow_mut().remove(&self.id);
    }

    pub fn annotate(&self, driver: &Driver, mut e: Error) -> Error {
        if let Error::Cuda(problem) = &mut e
            && problem.submission.is_none()
        {
            problem.submission = Some(self.id);
            problem.stream = self.entries.borrow().get(&self.id).map(|s| s.stream);
            problem.candidates = driver.records.snapshot(Some(self.id));
        }
        e
    }

    #[cfg(any(feature = "simt", feature = "cutile", feature = "tensor-ir"))]
    pub fn trace(&self, stream: &super::Stream) {
        if stream.device.driver.records.sync_after_launch
            || std::env::var_os("AIRR_CUDA_TRACE").is_some_and(|s| s == "1")
        {
            let items = self.entries.borrow();
            let item = &items[&self.id];
            let mut line = format!(
                "airr.cuda cuda:{} stream={:p} {} bytes=0 context={}",
                stream.device.ordinal,
                stream.handle,
                item.command.symbol,
                stream.device.driver.records.context.unwrap()
            );
            let _ = item.describe(&mut line, self.id, true);
            eprintln!("{line}");
        }
    }
}

impl Drop for Ticket {
    fn drop(&mut self) {
        self.retire();
    }
}
