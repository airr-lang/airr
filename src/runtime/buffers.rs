use crate::value::{SharedBytes, Text, Value};
use bytes::Bytes;
use serde::{Deserialize, Serialize, ser::SerializeMap};
use std::ops::{Index, Range};

// All prefixes use this stable header after a growing append. Length, capacity
// and offsets count elements. The type fixes the stride (one or eight bytes).
#[repr(C)]
pub struct ColumnHeader {
    pub data: *mut u8,
    pub initialized: std::cell::Cell<usize>,
    pub capacity: usize,
    pub storage: usize,
}

#[derive(Deserialize)]
#[serde(untagged)]
pub(super) enum Allocation {
    Words(Vec<u64>),
    Bytes { bytes: Vec<u8> },
    Text { text: Text },
    Shared { shared: Bytes },
}

#[derive(Clone, Copy)]
pub(super) enum Elements<'a> {
    Words(&'a [u64]),
    Bytes(&'a [u8]),
}

impl<'a> Elements<'a> {
    pub(super) fn len(self) -> usize {
        match self {
            Self::Words(w) => w.len(),
            Self::Bytes(b) => b.len(),
        }
    }

    pub(super) fn word(self, i: usize) -> Option<u64> {
        match self {
            Self::Words(w) => w.get(i).copied(),
            Self::Bytes(b) => b.get(i).copied().map(u64::from),
        }
    }

    fn slice(self, range: Range<usize>) -> Option<Self> {
        match self {
            Self::Words(w) => w.get(range).map(Self::Words),
            Self::Bytes(b) => b.get(range).map(Self::Bytes),
        }
    }

    pub(super) fn bytes(self) -> &'a [u8] {
        let Self::Bytes(bytes) = self else {
            unreachable!("expected byte column")
        };
        bytes
    }

    fn copy_with_capacity(self, capacity: usize) -> Option<Allocation> {
        fn copy<T: Copy>(values: &[T], capacity: usize) -> Option<Vec<T>> {
            let mut out = Vec::new();
            out.try_reserve_exact(capacity).ok()?;
            out.extend_from_slice(values);
            Some(out)
        }
        match self {
            Self::Words(words) => Some(Allocation::Words(copy(words, capacity)?)),
            Self::Bytes(bytes) => Some(Allocation::Bytes {
                bytes: copy(bytes, capacity)?,
            }),
        }
    }

    pub(super) fn select(self, indices: impl Iterator<Item = usize>) -> Result<Allocation, String> {
        fn gather<T: Copy>(
            source: &[T],
            indices: impl Iterator<Item = usize>,
        ) -> Result<Vec<T>, String> {
            indices
                .map(|i| {
                    source.get(i).copied().ok_or_else(|| {
                        format!(
                            "index {} outside vector of length {}",
                            i as i64,
                            source.len()
                        )
                    })
                })
                .collect()
        }
        Ok(match self {
            Self::Words(w) => Allocation::Words(gather(w, indices)?),
            Self::Bytes(b) => Allocation::Bytes {
                bytes: gather(b, indices)?,
            },
        })
    }
}

pub(super) struct Column {
    pub(super) header: ColumnHeader,
    allocation: Allocation,
}

impl Column {
    fn new(mut allocation: Allocation, storage: usize) -> Self {
        let (data, len, capacity) = match &mut allocation {
            Allocation::Words(w) => (w.as_mut_ptr().cast(), w.len(), w.capacity()),
            Allocation::Bytes { bytes } => (bytes.as_mut_ptr(), bytes.len(), bytes.capacity()),
            // ByteView permits only reads. It shares the text owner across
            // moves, arena growth and frame boundaries.
            Allocation::Shared { shared } => {
                (shared.as_ptr().cast_mut(), shared.len(), shared.len())
            }
            Allocation::Text { text } => (text.as_ptr().cast_mut(), text.len(), text.len()),
        };
        Self {
            header: ColumnHeader {
                data,
                initialized: len.into(),
                capacity,
                storage,
            },
            allocation,
        }
    }

    fn elements(&self) -> Elements<'_> {
        fn initialized<T>(allocation: &Vec<T>, len: usize) -> &[T] {
            debug_assert!(len <= allocation.capacity());
            // SAFETY: native appends initialize each element before publishing
            // the new length, and cannot write while this runtime call reads.
            unsafe { std::slice::from_raw_parts(allocation.as_ptr(), len) }
        }
        let len = self.header.initialized.get();
        match &self.allocation {
            Allocation::Words(w) => Elements::Words(initialized(w, len)),
            Allocation::Bytes { bytes } => Elements::Bytes(initialized(bytes, len)),
            Allocation::Shared { shared } => Elements::Bytes(shared.as_ref()),
            Allocation::Text { text } => Elements::Bytes(text.as_bytes()),
        }
    }

    fn push(&mut self, word: u64) {
        fn append<T>(v: &mut Vec<T>, len: usize, value: T) -> (*mut u8, usize) {
            // SAFETY: the header counts exactly the initialized elements,
            // including native appends into the allocation's spare capacity.
            unsafe { v.set_len(len) }
            v.push(value);
            (v.as_mut_ptr().cast(), v.capacity())
        }
        let len = self.header.initialized.get();
        (self.header.data, self.header.capacity) = match &mut self.allocation {
            Allocation::Words(w) => append(w, len, word),
            Allocation::Bytes { bytes } => append(bytes, len, word as u8),
            Allocation::Shared { .. } | Allocation::Text { .. } => {
                unreachable!("byte views are read-only")
            }
        };
        self.header.initialized.set(len + 1);
    }
}

impl Clone for Column {
    fn clone(&self) -> Self {
        let allocation = match &self.allocation {
            Allocation::Shared { shared } => Allocation::Shared {
                shared: shared.clone(),
            },
            Allocation::Text { text } => Allocation::Text { text: text.clone() },
            _ => self
                .elements()
                .copy_with_capacity(self.header.initialized.get())
                .expect("clone column"),
        };
        Self::new(allocation, self.header.storage)
    }
}

impl Serialize for Column {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self.elements() {
            Elements::Words(w) => w.serialize(serializer),
            Elements::Bytes(b) => {
                let mut map = serializer.serialize_map(Some(1))?;
                if let Allocation::Text { text } = &self.allocation {
                    map.serialize_entry("text", text)?;
                } else if let Allocation::Shared { shared } = &self.allocation {
                    map.serialize_entry("shared", shared)?;
                } else {
                    map.serialize_entry("bytes", b)?;
                }
                map.end()
            }
        }
    }
}

#[allow(clippy::vec_box)] // Generated code retains header addresses across arena growth.
fn read_columns<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<Box<Column>>, D::Error> {
    let columns = Vec::<Allocation>::deserialize(d)?;
    Ok(columns
        .into_iter()
        .enumerate()
        .map(|(i, v)| Box::new(Column::new(v, i)))
        .collect())
}

#[derive(Default, Clone, Serialize, Deserialize)]
pub(super) struct Buffers {
    #[allow(clippy::vec_box)]
    #[serde(deserialize_with = "read_columns")]
    pub(super) storage: Vec<Box<Column>>,
    pub(super) prefixes: Vec<(usize, usize, usize)>,
}

impl Buffers {
    pub(super) fn prefix(&mut self, storage: usize, start: usize, len: usize) -> u64 {
        let id = self.prefixes.len() as u64;
        self.prefixes.push((storage, start, len));
        id
    }

    fn allocate(&mut self, allocation: Allocation) -> usize {
        let id = self.storage.len();
        self.storage.push(Box::new(Column::new(allocation, id)));
        id
    }

    pub(super) fn insert_allocation(&mut self, allocation: Allocation) -> u64 {
        let id = self.allocate(allocation);
        self.prefix(id, 0, self.storage[id].header.initialized.get())
    }

    pub(super) fn insert(&mut self, words: Vec<u64>) -> u64 {
        self.insert_allocation(Allocation::Words(words))
    }

    pub(super) fn insert_bytes(&mut self, bytes: Vec<u8>) -> u64 {
        self.insert_allocation(Allocation::Bytes { bytes })
    }

    pub(super) fn text_view(&mut self, text: Text, start: usize, len: usize) -> u64 {
        let id = self.allocate(Allocation::Text { text });
        self.prefix(id, start, len)
    }

    pub(super) fn view_value(&self, handle: usize) -> Option<Value> {
        let &(id, start, len) = self.prefixes.get(handle)?;
        match &self.storage.get(id)?.allocation {
            Allocation::Text { text } => Some(Value::ByteView(text.clone(), start, len)),
            Allocation::Shared { shared } => Some(Value::SharedView(SharedBytes(
                shared.slice(start..start + len),
            ))),
            _ => None,
        }
    }

    pub(super) fn share_bytes(&mut self, handle: usize) -> Option<Bytes> {
        let &(id, start, len) = self.prefixes.get(handle)?;
        let column = self.storage.get_mut(id)?;
        let bytes = match &mut column.allocation {
            Allocation::Words(_) => return None,
            Allocation::Text { text } => Bytes::from_owner(text.clone()),
            Allocation::Shared { shared } => shared.clone(),
            Allocation::Bytes { bytes } => {
                let mut owned = std::mem::take(bytes);
                // SAFETY: native appends publish each initialized byte in the
                // header before entering a Rust adapter with exclusive frame access.
                unsafe { owned.set_len(column.header.initialized.get()) };
                let bytes = Bytes::from(owned);
                column.allocation = Allocation::Shared {
                    shared: bytes.clone(),
                };
                column.header.capacity = bytes.len();
                bytes
            }
        };
        Some(bytes.slice(start..start + len))
    }

    pub(super) fn elements(&self, id: usize) -> Option<Elements<'_>> {
        let &(storage, start, len) = self.prefixes.get(id)?;
        self.storage
            .get(storage)?
            .elements()
            .slice(start..start.checked_add(len)?)
    }

    pub(super) fn get(&self, id: usize) -> Option<&[u64]> {
        match self.elements(id)? {
            Elements::Words(w) => Some(w),
            _ => None,
        }
    }

    // Called on fresh mutable allocations by generated Rust after the alias check.
    pub(super) fn store(&mut self, storage: usize, index: usize, word: u64) {
        match &mut self.storage[storage].allocation {
            Allocation::Words(words) => words[index] = word,
            Allocation::Bytes { bytes } => bytes[index] = word as u8,
            _ => unreachable!("checked writable vector"),
        }
    }

    pub(super) fn grow(&mut self, storage: usize, start: usize, len: usize, word: u64) -> usize {
        let column = &self.storage[storage];
        let extendable = matches!(
            column.allocation,
            Allocation::Words(_) | Allocation::Bytes { .. }
        );
        let storage = if extendable && start == 0 && column.header.initialized.get() == len {
            storage
        } else {
            let values = column
                .elements()
                .slice(start..start + len)
                .expect("valid prefix");
            self.allocate(
                values
                    .copy_with_capacity(len.saturating_mul(2).max(4))
                    .expect("grow column"),
            )
        };
        self.storage[storage].push(word);
        storage
    }

    pub(super) fn append(&mut self, id: usize, word: u64) -> u64 {
        let (storage, start, len) = self.prefixes[id];
        let storage = self.grow(storage, start, len, word);
        self.prefix(storage, 0, len + 1)
    }

    pub(super) fn reserve_hint(&mut self, id: u64, additional: i64) -> u64 {
        let Ok(additional) = usize::try_from(additional) else {
            return id;
        };
        let (storage, start, len) = self.prefixes[id as usize];
        let h = &self.storage[storage].header;
        let Some(capacity) = len.checked_add(additional) else {
            return id;
        };
        if additional == 0 || (start == 0 && h.initialized.get() == len && h.capacity >= capacity) {
            return id;
        }
        match self
            .elements(id as usize)
            .unwrap()
            .copy_with_capacity(capacity)
        {
            Some(data) => self.insert_allocation(data),
            None => id,
        }
    }
}

impl Index<usize> for Buffers {
    type Output = [u64];
    fn index(&self, id: usize) -> &Self::Output {
        self.get(id).expect("valid word buffer handle")
    }
}
