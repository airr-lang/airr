//! Local values own their elements. Only frozen worker inputs share an allocation.
use std::sync::Arc;

enum Storage<T> {
    Local(Vec<T>),
    Frozen(Arc<Vec<T>>),
}

pub struct ScalarVector<T> {
    storage: Storage<T>,
    start: usize,
    len: usize,
}

impl<T: Clone> Clone for ScalarVector<T> {
    fn clone(&self) -> Self {
        match &self.storage {
            Storage::Local(_) => Self::from_vec(self.as_slice().to_vec()),
            Storage::Frozen(items) => Self {
                storage: Storage::Frozen(Arc::clone(items)),
                start: self.start,
                len: self.len,
            },
        }
    }
}

pub struct FrozenVector<T> {
    storage: Arc<Vec<T>>,
    start: usize,
    len: usize,
}

impl<T> FrozenVector<T> {
    pub fn into_local(self) -> ScalarVector<T> {
        ScalarVector {
            storage: Storage::Frozen(self.storage),
            start: self.start,
            len: self.len,
        }
    }
}

impl<T> Default for ScalarVector<T> {
    fn default() -> Self {
        Self::from_vec(Vec::new())
    }
}

impl<T> ScalarVector<T> {
    /// Native Vec methods expose spare capacity. Keep it through AirR's SSA
    /// aliases and snapshot only when the caller requests a writable Vec.
    pub fn from_native_vec(items:Vec<T>) -> Self {
        Self {len:items.len(),start:0,storage:Storage::Frozen(Arc::new(items))}
    }
    pub fn from_vec(items: Vec<T>) -> Self {
        Self {
            len: items.len(),
            storage: Storage::Local(items),
            start: 0,
        }
    }

    pub fn freeze(&mut self) -> FrozenVector<T> {
        let storage = match &mut self.storage {
            Storage::Frozen(items) => Arc::clone(items),
            Storage::Local(items) => {
                let shared = Arc::new(std::mem::take(items));
                self.storage = Storage::Frozen(Arc::clone(&shared));
                shared
            }
        };
        FrozenVector {
            storage,
            start: self.start,
            len: self.len,
        }
    }

    pub fn into_slice(mut self, lo: i64, hi: i64) -> Option<Self> {
        let (lo, hi) = (usize::try_from(lo).ok()?, usize::try_from(hi).ok()?);
        self.as_slice().get(lo..hi)?;
        self.start += lo;
        self.len = hi - lo;
        Some(self)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn as_slice(&self) -> &[T] {
        let items = match &self.storage {
            Storage::Local(v) => v,
            Storage::Frozen(v) => v.as_ref(),
        };
        &items[self.start..self.start + self.len]
    }
}

impl<T: Clone> ScalarVector<T> {
    /// An actual &Vec is required by some Rust inherent methods. A partial
    /// view needs its own Vec so the callee observes the selected length.
    pub fn native_vec(&self) -> std::borrow::Cow<'_, Vec<T>> {
        let v = match &self.storage {
            Storage::Local(v) => v,
            Storage::Frozen(v) => v.as_ref(),
        };
        if self.start == 0 && self.len == v.len() {
            std::borrow::Cow::Borrowed(v)
        } else {
            std::borrow::Cow::Owned(self.as_slice().to_vec())
        }
    }

    pub fn get(&self, i: usize) -> Option<T> {
        self.as_slice().get(i).cloned()
    }

    pub fn slice(&self, lo: i64, hi: i64) -> Option<Self> {
        let (lo, hi) = (usize::try_from(lo).ok()?, usize::try_from(hi).ok()?);
        let part = self.as_slice().get(lo..hi)?;
        Some(match &self.storage {
            Storage::Local(_) => Self::from_vec(part.to_vec()),
            Storage::Frozen(items) => Self {
                storage: Storage::Frozen(Arc::clone(items)),
                start: self.start + lo,
                len: part.len(),
            },
        })
    }

    pub fn into_vec(self) -> Vec<T> {
        if self.start != 0 {
            return self.as_slice().to_vec();
        }
        let mut items = match self.storage {
            Storage::Local(items) => items,
            Storage::Frozen(items) => match Arc::try_unwrap(items) {
                Ok(items) => items,
                Err(items) => {
                    let mut copy = Vec::with_capacity(items.capacity());
                    copy.extend_from_slice(&items[..self.len]);
                    return copy;
                }
            },
        };
        items.truncate(self.len);
        items
    }

    pub fn append(self, item: T) -> Self {
        let mut items = self.into_vec();
        items.push(item);
        Self::from_vec(items)
    }

    pub fn reserve_hint(self, additional: i64) -> Self {
        let mut items = self.into_vec();
        if let Ok(n) = usize::try_from(additional) {
            let _ = items.try_reserve_exact(n);
        }
        Self::from_vec(items)
    }

    pub fn empty_prefix(&self) -> Self {
        Self::default()
    }
    pub fn extend_prefix(self, item: T) -> Self {
        self.append(item)
    }

    pub fn set_element(&self, i: i64, item: T) -> Result<Self, String> {
        self.clone().store_element(i, item)
    }

    pub fn store_element(self, i: i64, item: T) -> Result<Self, String> {
        if i < 0 || i as usize >= self.len {
            return Err(format!("index {i} outside vector of length {}", self.len));
        }
        let mut items = self.into_vec();
        items[i as usize] = item;
        Ok(Self::from_vec(items))
    }

    pub fn replacing_range(
        self,
        lo: i64,
        hi: i64,
        items: &Self,
        error: &'static str,
    ) -> Result<Self, &'static str> {
        let range =
            usize::try_from(lo).map_err(|_| error)?..usize::try_from(hi).map_err(|_| error)?;
        if range.start > range.end || range.end > self.len || range.len() != items.len {
            return Err(error);
        }
        if range.is_empty() {
            return Ok(self);
        }
        let mut output = self.into_vec();
        output[range].clone_from_slice(items.as_slice());
        Ok(Self::from_vec(output))
    }
}

impl<T: PartialEq> PartialEq for ScalarVector<T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for ScalarVector<T> {}

impl<T> std::borrow::Borrow<[T]> for ScalarVector<T> {
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: std::hash::Hash> std::hash::Hash for ScalarVector<T> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}
