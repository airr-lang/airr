use crate::runtime_error::{RuntimeError, SourceLocation};

/// Existing generated Rust passes diagnostic text. Current code passes a
/// source location and formats the diagnostic when it reaches the caller.
pub trait BoundsSite {
    type IndexError;
    type SliceError;

    fn index_error(self, index: i64, len: usize) -> Self::IndexError;
    fn slice_error(self) -> Self::SliceError;
}

impl<'a> BoundsSite for &'a str {
    type IndexError = String;
    type SliceError = &'a str;

    fn index_error(self, index: i64, len: usize) -> String {
        format!("{self}index {index} outside vector of length {len}")
    }

    fn slice_error(self) -> &'a str {
        self
    }
}

impl BoundsSite for &'static SourceLocation {
    type IndexError = RuntimeError;
    type SliceError = RuntimeError;

    fn index_error(self, index: i64, len: usize) -> RuntimeError {
        RuntimeError::Index(self, index, len)
    }

    fn slice_error(self) -> RuntimeError {
        RuntimeError::Slice(self)
    }
}

pub fn filled<T: Clone>(item: T, count: i64) -> Result<Vec<T>, String> {
    let n = usize::try_from(count).map_err(|_| format!("negative vector length {count}"))?;
    let mut items = Vec::new();
    items
        .try_reserve_exact(n)
        .map_err(|_| format!("cannot allocate vector of length {n}"))?;
    items.resize(n, item);
    Ok(items)
}

pub fn indices(count: i64) -> Result<Vec<i64>, String> {
    let n = usize::try_from(count).map_err(|_| format!("negative vector length {count}"))?;
    let mut items = Vec::new();
    items
        .try_reserve_exact(n)
        .map_err(|_| format!("cannot allocate vector of length {n}"))?;
    items.extend(0..count);
    Ok(items)
}

pub fn at<T: Clone, L: BoundsSite>(
    values: &[T],
    index: i64,
    location: L,
) -> Result<T, L::IndexError> {
    values
        .get(index as usize)
        .cloned()
        .ok_or_else(|| location.index_error(index, values.len()))
}

pub fn index<T, L: BoundsSite>(
    values: &[T],
    index: i64,
    location: L,
) -> Result<usize, L::IndexError> {
    let at = index as usize;
    if at < values.len() {
        Ok(at)
    } else {
        Err(location.index_error(index, values.len()))
    }
}

pub fn at_mut<T, L: BoundsSite>(
    values: &mut [T],
    at: i64,
    location: L,
) -> Result<&mut T, L::IndexError> {
    let len = values.len();
    values
        .get_mut(at as usize)
        .ok_or_else(|| location.index_error(at, len))
}

// AirR evaluates the replacement and index before taking the writable view.
pub fn set_at<T, L: BoundsSite>(
    value: T,
    at: i64,
    values: &mut [T],
    location: L,
) -> Result<(), L::IndexError> {
    *at_mut(values, at, location)? = value;
    Ok(())
}

pub fn slice<T, L: BoundsSite>(
    values: &[T],
    range: std::ops::Range<i64>,
    location: L,
) -> Result<&[T], L::SliceError> {
    values
        .get(range.start as usize..range.end as usize)
        .ok_or_else(|| location.slice_error())
}

pub fn slice_mut<T, L: BoundsSite>(
    values: &mut [T],
    range: std::ops::Range<i64>,
    location: L,
) -> Result<&mut [T], L::SliceError> {
    values
        .get_mut(range.start as usize..range.end as usize)
        .ok_or_else(|| location.slice_error())
}

pub fn replace_slice<T: Clone>(
    items: &[T],
    slice: &mut [T],
    error: &'static str,
) -> Result<(), &'static str> {
    if slice.len() != items.len() {
        return Err(error);
    }
    slice.clone_from_slice(items);
    Ok(())
}

pub fn set_slice<T: Clone, L: BoundsSite>(
    items: &[T],
    range: std::ops::Range<i64>,
    values: &mut [T],
    bounds: L,
    shape: &'static str,
) -> Result<(), L::SliceError>
where
    L::SliceError: From<&'static str>,
{
    replace_slice(items, slice_mut(values, range, bounds)?, shape).map_err(Into::into)
}

pub fn gather<T: Clone>(values: &[T], indices: &[i64], location: &str) -> Result<Vec<T>, String> {
    indices
        .iter()
        .map(|&i| index(values, i, location).map(|at| values[at].clone()))
        .collect()
}

fn check_mask(len: usize, keep: &[bool], location: &str) -> Result<(), String> {
    if len != keep.len() {
        return Err(format!(
            "{location}mask length {} differs from vector length {len}",
            keep.len()
        ));
    }
    Ok(())
}

pub fn mask_len(len: usize, keep: &[bool], location: &str) -> Result<i64, String> {
    check_mask(len, keep, location)?;
    Ok(keep.iter().filter(|&&b| b).count() as i64)
}

pub fn mask<T: Clone>(values: &[T], keep: &[bool], location: &str) -> Result<Vec<T>, String> {
    check_mask(values.len(), keep, location)?;
    Ok(values
        .iter()
        .zip(keep)
        .filter(|(_, b)| **b)
        .map(|(x, _)| x.clone())
        .collect())
}

pub fn compare<T>(
    a: &[T],
    b: &[T],
    pred: impl Fn(&T, &T) -> bool,
    location: &str,
) -> Result<Vec<bool>, String> {
    let len = match (a.len(), b.len()) {
        (1, n) | (n, 1) => n,
        (m, n) if m == n => n,
        (m, n) => {
            return Err(format!(
                "{location}cannot broadcast vector lengths {m} and {n}"
            ));
        }
    };
    Ok((0..len)
        .map(|i| {
            pred(
                &a[if a.len() == 1 { 0 } else { i }],
                &b[if b.len() == 1 { 0 } else { i }],
            )
        })
        .collect())
}

pub fn replace<T: Clone>(
    values: &[T],
    lo: i64,
    hi: i64,
    items: &[T],
    error: &'static str,
) -> Result<Vec<T>, &'static str> {
    let mut out = values.to_vec();
    set_slice(items, lo..hi, &mut out, error, error)?;
    Ok(out)
}

#[derive(Default)]
pub struct ByteView {
    bytes: Vec<u8>,
    range: std::ops::Range<usize>,
}

impl std::fmt::Debug for ByteView {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_bytes().fmt(f)
    }
}

impl Clone for ByteView {
    fn clone(&self) -> Self {
        Self::from_bytes(self.as_bytes().to_vec())
    }
}

impl From<&[u8]> for ByteView {
    fn from(bytes: &[u8]) -> Self {
        Self::from_bytes(bytes.to_vec())
    }
}

impl From<String> for ByteView {
    fn from(text: String) -> Self {
        Self::from_bytes(text.into_bytes())
    }
}

impl ByteView {
    fn from_bytes(bytes: Vec<u8>) -> Self {
        Self {
            range: 0..bytes.len(),
            bytes,
        }
    }
    pub fn len(&self) -> usize {
        self.range.len()
    }
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[self.range.clone()]
    }
    pub fn slice(&self, lo: i64, hi: i64) -> Option<Self> {
        self.as_bytes()
            .get(lo as usize..hi as usize)
            .map(|part| Self::from_bytes(part.to_vec()))
    }
    pub fn into_slice(mut self, lo: i64, hi: i64) -> Option<Self> {
        let (lo, hi) = (usize::try_from(lo).ok()?, usize::try_from(hi).ok()?);
        self.as_bytes().get(lo..hi)?;
        self.range = self.range.start + lo..self.range.start + hi;
        Some(self)
    }
}

impl PartialEq for ByteView {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl Eq for ByteView {}

impl std::hash::Hash for ByteView {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_bytes().hash(state);
    }
}

impl std::borrow::Borrow<[u8]> for ByteView {
    fn borrow(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// Each window reborrows the cursor. Advancing requires the prior loan to end.
pub struct WindowsMut<'a, T> {
    values: &'a mut [T],
    start: usize,
    width: usize,
}

impl<'a, T> WindowsMut<'a, T> {
    pub fn new(values: &'a mut [T], width: i64) -> Self {
        Self {
            values,
            start: 0,
            width: usize::try_from(width).unwrap_or(0),
        }
    }

    pub fn next(&mut self) -> Option<&mut [T]> {
        if self.width == 0 {
            return None;
        }
        let window = self.values.get_mut(self.start..)?.get_mut(..self.width)?;
        self.start += 1;
        Some(window)
    }
}
