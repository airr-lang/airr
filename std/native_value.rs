//! A temporary Rust value can have several SSA names but only one AirR owner.
use std::{
    cell::{Ref, RefCell, RefMut},
    rc::{Rc, Weak},
};

pub struct NativeValue<T>(Rc<RefCell<Option<T>>>);

/// Shared backing for native paths and their borrowed components. Offsets are
/// byte offsets, including when a Unix file name is not valid UTF-8.
pub struct NativePath {
    bytes: Rc<std::ffi::OsString>,
    range: std::ops::Range<usize>,
}

impl NativePath {
    pub fn new(path: impl Into<std::ffi::OsString>) -> Self {
        let bytes = Rc::new(path.into());
        Self {
            range: 0..bytes.len(),
            bytes,
        }
    }

    pub fn component(&self, part: &std::ffi::OsStr) -> Self {
        let start = part.as_encoded_bytes().as_ptr() as usize
            - self.bytes.as_encoded_bytes().as_ptr() as usize;
        let range = start..start + part.len();
        assert!(self.range.start <= start && range.end <= self.range.end);
        Self {
            bytes: self.bytes.clone(),
            range,
        }
    }

    pub fn into_os_string(self) -> std::ffi::OsString {
        if self.range == (0..self.bytes.len()) {
            Rc::unwrap_or_clone(self.bytes)
        } else {
            self.as_os_str().to_os_string()
        }
    }
    fn as_os_str(&self) -> &std::ffi::OsStr {
        let bytes = &self.bytes.as_encoded_bytes()[self.range.clone()];
        // SAFETY: new stores the full encoded string. Each subrange is
        // derived from an intact OsStr component in the same allocation.
        unsafe { std::ffi::OsStr::from_encoded_bytes_unchecked(bytes) }
    }
}

impl AsRef<std::ffi::OsStr> for NativePath {
    fn as_ref(&self) -> &std::ffi::OsStr {
        self.as_os_str()
    }
}

impl AsRef<std::path::Path> for NativePath {
    fn as_ref(&self) -> &std::path::Path {
        std::path::Path::new(self.as_os_str())
    }
}

impl std::fmt::Debug for NativePath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_os_str().fmt(f)
    }
}

impl<T> Clone for NativeValue<T> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<T> Default for NativeValue<T> {
    fn default() -> Self {
        Self(Rc::default())
    }
}

impl<T> NativeValue<T> {
    pub fn new(value: T) -> Self {
        Self(Rc::new(RefCell::new(Some(value))))
    }
    pub fn get(&self) -> Ref<'_, T> {
        Ref::map(self.0.borrow(), |v| v.as_ref().expect("live native value"))
    }
    pub fn get_mut(&self) -> RefMut<'_, T> {
        RefMut::map(self.0.borrow_mut(), |v| {
            v.as_mut().expect("live native value")
        })
    }
    pub fn take(&self) -> T {
        self.0.borrow_mut().take().expect("live native owner")
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for NativeValue<T> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&*self.get(), out)
    }
}

trait Slot {
    fn release(&self);
}
impl<T> Slot for RefCell<Option<T>> {
    fn release(&self) {
        self.borrow_mut().take();
    }
}
#[derive(Clone)]
pub struct NativeSlot(Weak<dyn Slot>);
impl<T: 'static> NativeValue<T> {
    pub fn slot(&self) -> NativeSlot {
        let slot: Rc<dyn Slot> = self.0.clone();
        NativeSlot(Rc::downgrade(&slot))
    }
}
#[derive(Default)]
pub struct NativeScopes(Vec<(NativeSlot, Option<usize>, bool)>);
impl NativeScopes {
    /// The caller still owns this value until the cell returns successfully.
    /// Rebinding a parameter or leaving an inner scope must not invalidate
    /// the worker's saved handle if a later statement returns an error.
    #[cfg(feature = "repl")]
    pub fn borrow_input(&mut self, slot: NativeSlot) {
        self.0.push((slot, None, false));
    }

    pub fn bind(&mut self, slot: NativeSlot, scope: usize, transfer: bool) {
        if let Some((_, owner, temporary)) = self.0.iter_mut().find(|(s, _, _)| s.0.ptr_eq(&slot.0))
        {
            if owner.is_some() && (transfer || *temporary) {
                *owner = Some(scope);
                *temporary = transfer;
            }
        } else {
            self.0.push((slot, Some(scope), transfer));
        }
    }
    pub fn release(&mut self, slot: NativeSlot) {
        if self.0.iter().any(|(s, owner, _)| owner.is_none() && s.0.ptr_eq(&slot.0)) {
            return;
        }
        self.0.retain(|(s, _, _)| !s.0.ptr_eq(&slot.0));
        if let Some(s) = slot.0.upgrade() {
            s.release();
        }
    }
    pub fn leave(&mut self, scope: usize, parent: usize, keep: &[NativeSlot]) {
        self.0.retain_mut(|(s, owner, _)| {
            let Some(value) = s.0.upgrade() else {
                return false;
            };
            if *owner != Some(scope) {
                return true;
            }
            if keep.iter().any(|k| k.0.ptr_eq(&s.0)) {
                *owner = Some(parent);
                return true;
            }
            value.release();
            false
        });
    }
}

/// The worker sends its frozen result. Conversion to the caller's local
/// representation happens only after joining, on the caller's thread.
pub trait NativeJoin<T> {
    fn join(self: Box<Self>) -> std::thread::Result<Result<T, String>>;
    fn is_finished(&self) -> bool;
    fn thread(&self) -> &std::thread::Thread;
}

impl<W, T> NativeJoin<T> for (std::thread::JoinHandle<Result<W, String>>, fn(W) -> T) {
    fn join(self: Box<Self>) -> std::thread::Result<Result<T, String>> {
        let (handle, receive) = *self;
        handle.join().map(|value| value.map(receive))
    }
    fn is_finished(&self) -> bool {
        self.0.is_finished()
    }
    fn thread(&self) -> &std::thread::Thread {
        self.0.thread()
    }
}

pub fn native_join<T: 'static, W: 'static>(
    handle: std::thread::JoinHandle<Result<W, String>>,
    receive: fn(W) -> T,
) -> Box<dyn NativeJoin<T>> {
    Box::new((handle, receive))
}

/// Backing for a Rust Chars that survives the source expression. Save the
/// remaining UTF-8 byte range, so advancing never rescans the consumed prefix.
#[derive(Debug)]
pub struct OwnedChars {
    text: String,
    range: std::ops::Range<usize>,
}
impl OwnedChars {
    pub fn new(chars: std::str::Chars<'_>) -> Self {
        let text = chars.as_str().to_owned();
        Self {
            range: 0..text.len(),
            text,
        }
    }
    pub fn as_chars(&self) -> std::str::Chars<'_> {
        self.text[self.range.clone()].chars()
    }
    pub fn with_chars<R>(&mut self, f: impl FnOnce(&mut std::str::Chars<'_>) -> R) -> R {
        let mut chars = self.as_chars();
        let result = f(&mut chars);
        let rest = chars.as_str();
        let start = (rest.as_ptr() as usize).checked_sub(self.text.as_ptr() as usize);
        if let Some(start) = start
            && self
                .text
                .get(start..)
                .is_some_and(|tail| rest.len() <= tail.len())
        {
            self.range = start..start + rest.len();
        } else {
            // A Rust callee can replace the cursor with one over external text.
            let text = rest.to_owned();
            self.range = 0..text.len();
            self.text = text;
        }
        result
    }
}

pub fn copy_string(source: &String) -> String {
    let mut result = String::with_capacity(source.capacity());
    result.push_str(source);
    result
}

pub fn copy_vec<T: Clone>(source: &Vec<T>) -> Vec<T> {
    let mut result = Vec::with_capacity(source.capacity());
    result.extend_from_slice(source);
    result
}

/// Holds the lock allocation for CFG values that cross Rust block boundaries.
/// Fields are dropped in declaration order. The guard must unlock first.
pub struct HeldLock<T: 'static> {
    guard: std::sync::MutexGuard<'static, T>,
    _owner: std::sync::Arc<std::sync::Mutex<T>>,
}

impl<T: 'static> HeldLock<T> {
    pub fn lock(owner: std::sync::Arc<std::sync::Mutex<T>>) -> Result<Self, Self> {
        // SAFETY: Arc pins this allocation until its last owner is dropped.
        // Both result paths move this Arc into the same object as the guard.
        // The only exposed references are reborrows tied to &self or &mut self.
        let mutex = unsafe { &*std::sync::Arc::as_ptr(&owner) };
        match mutex.lock() {
            Ok(guard) => Ok(Self {
                guard,
                _owner: owner,
            }),
            Err(error) => Err(Self {
                guard: error.into_inner(),
                _owner: owner,
            }),
        }
    }

    pub fn value(&self) -> &T {
        &self.guard
    }
    pub fn value_mut(&mut self) -> &mut T {
        &mut self.guard
    }
}
