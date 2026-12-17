//! Borrow frame storage for synchronous Rust calls and retain immutable chunks for async bodies.
use super::{Frame, buffers::Elements};
use bytes::Bytes;
use http_body::Body;
use std::{future::poll_fn, pin::Pin};

impl Frame<'_> {
    pub fn text(&self, id: u64) -> Option<&str> {
        self.data.heap.borrow_string(id)
    }
    pub fn byte_slice(&self, id: u64) -> Option<&[u8]> {
        match self.data.heap.slice_data(id)? {
            Elements::Bytes(b) => Some(b),
            _ => None,
        }
    }
    pub fn i64_slice(&self, id: u64) -> Option<&[i64]> {
        let Elements::Words(w) = self.data.heap.slice_data(id)? else {
            return None;
        };
        // SAFETY: word columns and i64 have identical alignment and size.
        // Every bit pattern is a valid i64; the slice borrows the frame.
        Some(unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) })
    }
    pub fn f64_slice(&self, id: u64) -> Option<&[f64]> {
        let Elements::Words(w) = self.data.heap.slice_data(id)? else {
            return None;
        };
        const {
            assert!(size_of::<f64>() == size_of::<u64>());
            assert!(align_of::<f64>() == align_of::<u64>());
        }
        // SAFETY: the target layout checks above permit reading each word as f64.
        // Columns store native IEEE-754 bits and the frame pins their allocation.
        Some(unsafe { std::slice::from_raw_parts(w.as_ptr().cast(), w.len()) })
    }

    /// Retain the selected byte interval, including arbitrary binary data.
    pub fn http_chunk(&mut self, id: u64) -> Option<Bytes> {
        self.data.heap.share_bytes(id)
    }
    /// Import an HTTP data frame as an AirR read-only ByteView.
    pub fn import_chunk(&mut self, bytes: Bytes) -> u64 {
        self.data.heap.import_bytes(bytes)
    }
}

#[repr(C)]
pub struct SliceView {
    pub ptr: *const u8,
    pub len: usize,
}

/// Borrow a contiguous column until the calling adapter returns. The caller
/// supplies the checked parameter type (0 = u8, 1 = i64, 2 = f64). The length
/// counts elements, including when a subrange starts in the middle of a column.
#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_slice_view_v1"))]
pub extern "C" fn slice_view(frame: &Frame<'_>, id: u64, kind: u32, out: &mut SliceView) -> i32 {
    let span = match kind {
        0 => frame.byte_slice(id).map(|s| (s.as_ptr(), s.len())),
        1 => frame.i64_slice(id).map(|s| (s.as_ptr().cast(), s.len())),
        2 => frame.f64_slice(id).map(|s| (s.as_ptr().cast(), s.len())),
        _ => None,
    };
    let Some((ptr, len)) = span else { return 0 };
    *out = SliceView { ptr, len };
    1
}

/// C representation of a retained, immutable chunk. Each owner reference
/// balances one release on the adapter that created it.
#[repr(C)]
pub struct OwnedChunk {
    pub ptr: *const u8,
    pub len: usize,
    pub owner: *const std::ffi::c_void,
    pub retain: unsafe extern "C" fn(*const std::ffi::c_void),
    pub release: unsafe extern "C" fn(*const std::ffi::c_void),
}

unsafe extern "C" fn retain_bytes(owner: *const std::ffi::c_void) {
    // SAFETY: export_chunk hands out a live strong reference to this Arc<Bytes>.
    unsafe { std::sync::Arc::increment_strong_count(owner.cast::<Bytes>()) };
}
unsafe extern "C" fn release_bytes(owner: *const std::ffi::c_void) {
    // SAFETY: the caller gives back one owned reference to the original Arc.
    unsafe { std::sync::Arc::decrement_strong_count(owner.cast::<Bytes>()) };
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_export_chunk_v1"))]
pub extern "C" fn export_chunk(
    frame: &mut Frame<'_>,
    id: u64,
    out: &mut std::mem::MaybeUninit<OwnedChunk>,
) -> i32 {
    let Some(bytes) = frame.http_chunk(id) else {
        return 0;
    };
    out.write(OwnedChunk {
        ptr: bytes.as_ptr(),
        len: bytes.len(),
        owner: std::sync::Arc::into_raw(std::sync::Arc::new(bytes)).cast(),
        retain: retain_bytes,
        release: release_bytes,
    });
    1
}

struct ForeignChunk(OwnedChunk);
// SAFETY: import_chunk's ABI contract requires immutable data and thread-safe
// retain/release callbacks for the full lifetime of the retained owner.
unsafe impl Send for ForeignChunk {}
// SAFETY: all readers see immutable bytes and the adapter retains their owner.
unsafe impl Sync for ForeignChunk {}
impl AsRef<[u8]> for ForeignChunk {
    fn as_ref(&self) -> &[u8] {
        // SAFETY: the retained owner pins this initialized interval until Drop.
        unsafe { std::slice::from_raw_parts(self.0.ptr, self.0.len) }
    }
}
impl Drop for ForeignChunk {
    fn drop(&mut self) {
        // SAFETY: import_chunk acquired one reference through this same provider.
        unsafe { (self.0.release)(self.0.owner) };
    }
}

/// Importing a chunk retains a separate reference for this frame.
/// # Safety
/// The caller supplies a single live immutable allocation with `len` initialized
/// bytes at `ptr`. Its owner and callbacks must remain valid on all threads until
/// the last release, including if the originating Rust library is dynamic.
#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_import_chunk_v1"))]
pub unsafe extern "C" fn import_chunk(
    frame: &mut Frame<'_>,
    source: &OwnedChunk,
    out: &mut u64,
) -> i32 {
    if source.ptr.is_null() || source.len > isize::MAX as usize {
        return 0;
    }
    // SAFETY: the caller holds a reference and supplies the matching callback.
    unsafe { (source.retain)(source.owner) };
    let bytes = Bytes::from_owner(ForeignChunk(OwnedChunk {
        ptr: source.ptr,
        len: source.len,
        owner: source.owner,
        retain: source.retain,
        release: source.release,
    }));
    *out = frame.import_chunk(bytes);
    1
}

/// Await one HTTP data frame, retaining its allocation independently of the
/// producer. Trailer frames carry headers and have no byte payload.
pub async fn next_http_chunk<B: Body<Data = Bytes> + ?Sized>(
    mut body: Pin<&mut B>,
) -> Result<Option<Bytes>, B::Error> {
    loop {
        match poll_fn(|cx| body.as_mut().poll_frame(cx))
            .await
            .transpose()?
        {
            Some(frame) => {
                if let Ok(bytes) = frame.into_data() {
                    return Ok(Some(bytes));
                }
            }
            None => return Ok(None),
        }
    }
}
