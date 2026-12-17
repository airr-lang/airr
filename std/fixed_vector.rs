// The owner stays in a dominating Rust local. Cell permits the proven
// compaction write while the source cursor can still read later elements.
#[derive(Clone, Copy, Default)]
pub struct FixedVector<'a, T> {
    items: &'a [std::cell::Cell<T>],
    len: usize,
}

impl<'a, T: Copy> FixedVector<'a, T> {
    pub fn borrow(items: &'a mut [T]) -> Self {
        let len = items.len();
        Self {
            items: std::cell::Cell::from_mut(items).as_slice_of_cells(),
            len,
        }
    }
    pub fn as_cells(&self) -> &'a [std::cell::Cell<T>] {
        &self.items[..self.len]
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn get(&self, i: usize) -> Option<T> {
        self.items[..self.len].get(i).map(std::cell::Cell::get)
    }
    pub fn iter_from(&self, index: i64) -> impl Iterator<Item = T> + use<'a, T> {
        self.items
            .get(index as usize..self.len)
            .unwrap_or_default()
            .iter()
            .map(std::cell::Cell::get)
    }
    pub fn slice(&self, lo: i64, hi: i64) -> Option<Self> {
        let (lo, hi) = (usize::try_from(lo).ok()?, usize::try_from(hi).ok()?);
        self.items[..self.len].get(lo..hi).map(|items| Self {
            items,
            len: items.len(),
        })
    }
    pub fn empty_prefix(&self) -> Self {
        Self { len: 0, ..*self }
    }
    pub fn extend_prefix(&self, value: T) -> Self {
        self.items[self.len].set(value);
        Self {
            len: self.len + 1,
            ..*self
        }
    }
    pub fn store_element(&self, i: i64, value: T) -> Result<Self, String> {
        let cell = self.items[..self.len]
            .get(i as usize)
            .ok_or_else(|| format!("index {i} outside vector of length {}", self.len))?;
        cell.set(value);
        Ok(*self)
    }
}

impl<T: Copy + PartialEq> PartialEq for FixedVector<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.iter_from(0).eq(other.iter_from(0))
    }
}
