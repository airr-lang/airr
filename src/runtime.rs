mod box_clone;
mod buffers;
mod collections;
mod format;
mod hash;
pub mod interop;
mod owners;
mod parallel;
mod process;
mod scalars;
mod scoped;
pub use buffers::ColumnHeader;
pub use collections::{CallSite, Data, Kernel};
pub use process::{CapturedOutput, Host, Process};
pub mod compiled;
mod tolerance;
pub mod workers;

pub struct Frame<'a> {
    pub data: Data,
    clones: box_clone::Jobs,
    scopes: scoped::Scopes,
    cancel: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>,
    host: Host<'a>,
    pub detail: Option<String>,
    pub propagated: Option<crate::diagnostic::Diagnostic>,
    pub code: workers::Code,
}

impl<'a> Frame<'a> {
    pub fn new(data: Data, host: Host<'a>) -> Self {
        Self {
            data,
            clones: Default::default(),
            scopes: Default::default(),
            cancel: None,
            host,
            detail: None,
            propagated: None,
            code: Default::default(),
        }
    }
}

impl Frame<'_> {
    pub fn apply(&mut self, id: usize, args: &[u64]) -> Result<u64, String> {
        let site = &self.data.sites[id];
        match &site.kernel {
            Kernel::Thread(op, types) => workers::operation(self, op.clone(), types.clone(), args),
            Kernel::CloneBox(op, ty) => self.clones.run(
                op,
                ty,
                args,
                &mut self.data.heap,
                &mut self.host.process.owners,
            ),
            Kernel::Io(op, scope) => self.host.run(*op, *scope, &mut self.data.heap, args),
            Kernel::PrintFormatted(output, plan, types) => {
                let mut text = format::render(plan, &self.data.heap, types, args);
                if output.newline() {
                    text.push('\n');
                }
                let stream = if output.stderr() {
                    &mut self.host.error
                } else {
                    &mut self.host.output
                };
                stream
                    .write_all(text.as_bytes())
                    .map_err(|e| e.to_string())?;
                Ok(0)
            }
            Kernel::BoxNew(scope, ty) => {
                let heap = &mut self.data.heap;
                heap.decode(ty, args[0])
                    .ok_or_else(|| "invalid boxed value".into())
                    .map(|value| {
                        let owner = self.host.process.owners.new_box(*scope, value);
                        heap.words(vec![owner])
                    })
            }
            Kernel::BoxRead | Kernel::BoxTag(_) | Kernel::BoxCase(_) | Kernel::BoxTake(_) | Kernel::BoxWrite(_) => {
                let heap = &mut self.data.heap;
                let owners = &mut self.host.process.owners;
                let owner = heap.box_owner(args[0]);
                match &site.kernel {
                    Kernel::BoxRead => owners.read_box(owner).map(|value| heap.encode(value)),
                    Kernel::BoxTag(keys) => owners.read_box(owner).and_then(|value| {
                        let key = value.ty().box_key();
                        keys.iter().position(|k| k == &key).map(|index| index as u64)
                            .ok_or_else(|| "unexpected trait object payload".into())
                    }),
                    Kernel::BoxCase(key) => owners.read_box(owner).and_then(|value| {
                        if value.ty().box_key() != *key {
                            return Err("wrong trait object payload".into());
                        }
                        Ok(heap.encode(value))
                    }),
                    Kernel::BoxTake(scope) => owners
                        .take_box(owner, *scope)
                        .map(|value| heap.encode(&value)),
                    Kernel::BoxWrite(ty) => heap
                        .decode(ty, args[1])
                        .ok_or_else(|| "invalid replacement".into())
                        .and_then(|v| owners.write_box(owner, v))
                        .map(|()| args[0]),
                    _ => unreachable!(),
                }
            }
            Kernel::Owners(action, types) => {
                self.host
                    .process
                    .owners
                    .manage(*action, &self.data.heap, types, args);
                Ok(0)
            }
            kernel => kernel.run(&mut self.data.heap, args),
        }
    }
}

/// A read-only view over UTF-8 bytes owned by the active frame.
#[repr(C)]
pub struct Utf8View {
    pub ptr: *const u8,
    pub len: usize,
}

/// Returns 1 on success. A view is usable only during the synchronous call
/// that received the string handle. The recipient must preserve the frame and
/// must not write, free, or retain the buffer.
#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_utf8_view_v1"))]
pub extern "C" fn utf8_view(frame: &Frame<'_>, handle: u64, out: &mut Utf8View) -> i32 {
    let Some(text) = frame.text(handle) else {
        return 0;
    };
    *out = Utf8View {
        ptr: text.as_ptr(),
        len: text.len(),
    };
    1
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_collection"))]
extern "C" fn collection(frame: &mut Frame<'_>, id: u64, words: *mut u64) -> u64 {
    let site = &frame.data.sites[id as usize];
    // SAFETY: invoke allocates a separate aligned buffer for the largest call
    // site and keeps it alive until the JIT returns. Lowering writes one word
    // per operand before this call, including native f64 bits and handles.
    let args = unsafe { std::slice::from_raw_parts(words, site.arity) };
    let result = frame.apply(id as usize, args);
    match result {
        Ok(bits) => {
            // SAFETY: the same buffer always has at least one word. The shared
            // input slice is no longer used when the result replaces word zero.
            unsafe { words.write(bits) };
            1
        }
        Err(message) => {
            frame.detail = Some(message);
            0
        }
    }
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_print"))]
extern "C" fn print_value(frame: *mut Frame<'_>, tag: u64, bits: u64) -> u64 {
    // SAFETY: invoke passes its exclusively borrowed frame to the synchronous
    // entry. Generated print calls forward that same pointer without storing it.
    let frame = unsafe { &mut *frame };
    let result = frame.data.heap.write_value(frame.host.output, tag, bits);
    frame.detail = result.err().map(|error| error.to_string());
    u64::from(frame.detail.is_none())
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_report_comparison"))]
extern "C" fn report_comparison(
    frame: *mut Frame<'_>,
    actual_tag: u64,
    actual: u64,
    expected_tag: u64,
    expected: u64,
    different: u64,
) {
    // SAFETY: the JIT forwards invoke's live, exclusively borrowed frame on
    // the assertion's failure branch. The callback never retains the pointer.
    let frame = unsafe { &mut *frame };
    let read = |tag, bits| frame.data.heap.read(tag, bits);
    frame.detail = Some(
        match (read(actual_tag, actual), read(expected_tag, expected)) {
            (Some(actual), Some(expected)) if different != 0 => {
                format!("expected a value different from {expected}, actual {actual}")
            }
            (Some(actual), Some(expected)) => format!("expected {expected}, actual {actual}"),
            _ => "invalid comparison operands returned by JIT".into(),
        },
    );
}

pub const COLLECTION: &str = "airr_collection";
pub const WORD_TABLE: &str = "airr_word_table_v1";
pub const WORD_ENTRY: &str = "airr_word_entry_v2";

pub const VECTOR_OPEN: &str = "airr_vector_open";
pub const VECTOR_PUBLISH: &str = "airr_vector_publish";
pub const VECTOR_GROW: &str = "airr_vector_grow";
pub const REPORT_INDEX: &str = "airr_report_index";
pub const REPORT_ARRAY_INDEX: &str = "airr_report_array_index";

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_vector_open"))]
extern "C" fn vector_open(
    frame: &Frame<'_>,
    handle: usize,
    view: &mut [usize; 2],
) -> *const ColumnHeader {
    frame.data.heap.open_vector(handle, view)
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_vector_publish"))]
extern "C" fn vector_publish(
    frame: &mut Frame<'_>,
    storage: usize,
    start: usize,
    len: usize,
) -> u64 {
    frame.data.heap.publish_vector(storage, start, len)
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_vector_grow"))]
extern "C" fn vector_grow(
    frame: &mut Frame<'_>,
    storage: usize,
    start: usize,
    len: usize,
    word: u64,
) -> *const ColumnHeader {
    frame.data.heap.grow_vector(storage, start, len, word)
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_report_index"))]
extern "C" fn report_index(frame: &mut Frame<'_>, index: i64, len: usize) {
    frame.detail = Some(format!("index {index} outside vector of length {len}"));
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_report_array_index"))]
extern "C" fn report_array_index(frame: &mut Frame<'_>, index: u64, len: usize, unsigned: u64) {
    let index = if unsigned != 0 {
        i128::from(index)
    } else {
        i128::from(index as i64)
    };
    frame.detail = Some(format!("index {index} outside array of length {len}"));
}

pub const PRINT: &str = "airr_print";
pub const REPORT_COMPARISON: &str = "airr_report_comparison";
pub const CHECK_CLOSE: &str = "airr_check_close";
pub const CHECK_ULPS: &str = "airr_check_ulps";
pub const ENTRY: &str = "airr_entry";

pub fn symbols() -> [(&'static str, *mut ()); 17] {
    [
        ("airr_utf8_view_v1", utf8_view as *mut ()),
        ("airr_slice_view_v1", interop::slice_view as *mut ()),
        ("airr_export_chunk_v1", interop::export_chunk as *mut ()),
        ("airr_import_chunk_v1", interop::import_chunk as *mut ()),
        (COLLECTION, collection as *mut ()),
        (
            "airr_word_entry_v1",
            collections::word_entry_by_handle as *mut (),
        ),
        (WORD_TABLE, collections::word_table as *mut ()),
        (WORD_ENTRY, hash::word_entry as *mut ()),
        (VECTOR_OPEN, vector_open as *mut ()),
        (VECTOR_PUBLISH, vector_publish as *mut ()),
        (VECTOR_GROW, vector_grow as *mut ()),
        (REPORT_INDEX, report_index as *mut ()),
        (REPORT_ARRAY_INDEX, report_array_index as *mut ()),
        (PRINT, print_value as *mut ()),
        (REPORT_COMPARISON, report_comparison as *mut ()),
        (CHECK_CLOSE, tolerance::check_close as *mut ()),
        (CHECK_ULPS, tolerance::check_ulps as *mut ()),
    ]
}
