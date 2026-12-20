use super::buffers::{Buffers, ColumnHeader, Elements};
use super::hash::{Pair, Tables, WordTable};
use crate::value::{BigOp, CharOp, NatOp, NatResult, Pattern, RegexOp, UnicodeScalar};
use crate::value::{Element, HashOp, IoOp, Operator, OwnerAction, Stream, Text, Ty, Value, Values};
use indexmap::IndexSet;
use num_bigint::BigInt;
use std::borrow::Cow;
use std::cmp::Ordering;
/// A frame owns its column headers and shares immutable UTF-8 allocations.
#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub struct Heap {
    #[serde(default)]
    patterns: IndexSet<Pattern>,
    #[serde(default)]
    numbers: Vec<BigInt>,
    #[serde(default)]
    naturals: Vec<num_bigint::BigUint>,
    types: IndexSet<Ty>,
    strings: IndexSet<Text>,
    buffers: Buffers,
    #[serde(default)]
    tables: Tables,
}

// One table has a fixed key layout. Frame variable-length fields and include
// the active tag, so distinct keys never alias even when their bytes concatenate
// to the same string. Heap handles and inactive variant storage are irrelevant.
fn write_key(strings: &IndexSet<Text>, buffers: &Buffers, ty: &Ty, id: u64, out: &mut Vec<u8>) {
    let mut blob = |bytes: &[u8]| {
        out.extend_from_slice(&bytes.len().to_le_bytes());
        out.extend_from_slice(bytes);
    };
    match ty {
        Ty::String => blob(strings[id as usize].as_bytes()),
        Ty::ByteView | Ty::Vector(Element::U8) => {
            blob(buffers.elements(id as usize).expect("checked key").bytes());
        }
        Ty::Vector(el) => {
            let words = &buffers[id as usize];
            out.extend_from_slice(&words.len().to_le_bytes());
            let item = el.ty();
            for &word in words {
                write_key(strings, buffers, &item, word, out);
            }
        }
        Ty::Struct(s) => {
            for (field, &word) in s.0.fields.iter().zip(&buffers[id as usize][..]) {
                write_key(strings, buffers, &field.ty, word, out);
            }
        }
        Ty::Enum(e) => {
            let words = &buffers[id as usize];
            out.extend_from_slice(&words[0].to_le_bytes());
            for (field, &word) in e.0.variants[words[0] as usize]
                .fields
                .iter()
                .zip(&words[1..])
            {
                write_key(strings, buffers, field, word, out);
            }
        }
        _ => out.extend_from_slice(&id.to_le_bytes()),
    }
}

fn key_bytes<'a>(
    strings: &'a IndexSet<Text>,
    buffers: &'a Buffers,
    ty: &Ty,
    id: u64,
    scalar: &'a [u8; 8],
) -> Cow<'a, [u8]> {
    Cow::Borrowed(match ty {
        Ty::String => strings[id as usize].as_bytes(),
        Ty::ByteView | Ty::Vector(Element::U8) => {
            buffers.elements(id as usize).expect("checked key").bytes()
        }
        Ty::Vector(_) | Ty::Struct(_) | Ty::Enum(_) => {
            let mut out = Vec::new();
            // An array and its borrowed slice must use the same table key.
            if let Some((element, len)) = ty.array_parts() {
                if element == &Ty::U8 {
                    return Cow::Owned(buffers[id as usize].iter().map(|&word| word as u8).collect());
                }
                out.extend_from_slice(&len.to_le_bytes());
            }
            write_key(strings, buffers, ty, id, &mut out);
            return Cow::Owned(out);
        }
        _ => scalar,
    })
}

#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_word_entry_v1"))]
pub(super) extern "C" fn word_entry_by_handle(
    frame: &mut super::Frame<'_>,
    map: u64,
    key: u64,
    default: u64,
) -> *mut u64 {
    use std::hash::BuildHasher;
    let words = frame.data.heap.tables.words(map);
    let hash = words.hasher().hash_one(key);
    super::hash::word_entry(words, hash, key, default)
}

/// The boxed header stays at this address across arena growth. The compiler
/// proves any persistent edit takes place after the final native lookup.
#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_word_table_v1"))]
pub(super) extern "C" fn word_table(
    frame: &mut super::Frame<'_>,
    map: u64,
    keys: &mut [u64; 2],
) -> *mut WordTable {
    let words = frame.data.heap.tables.words(map);
    *keys = words.hasher().keys;
    Box::as_mut_ptr(words)
}

impl Heap {
    pub(super) fn import_bytes(&mut self, bytes: bytes::Bytes) -> u64 {
        self.buffers
            .insert_allocation(super::buffers::Allocation::Shared { shared: bytes })
    }
    pub(super) fn share_bytes(&mut self, bits: u64) -> Option<bytes::Bytes> {
        self.buffers.share_bytes(bits as usize)
    }
    pub(super) fn slice_data(&self, bits: u64) -> Option<Elements<'_>> {
        self.buffers.elements(bits as usize)
    }
    pub(super) fn vector_data(&self, bits: u64) -> Elements<'_> {
        self.buffers
            .elements(bits as usize)
            .expect("checked vector")
    }
    pub(super) fn scope_task(&self, bits: u64) -> usize {
        self.buffers[bits as usize][1] as usize
    }
    pub(super) fn box_owner(&self, bits: u64) -> u64 {
        self.buffers[bits as usize][0]
    }
    pub(super) fn owned_handles(&self, ty: &Ty, bits: u64, out: &mut Vec<u64>) {
        if !ty.owns_resources() {
            return;
        }
        match ty {
            Ty::Struct(s) if s.is_box() || s.is_join_handle() => out.push(self.box_owner(bits)),
            Ty::Hash(t) => {
                if let Some(value) = t.value()
                    && value.owns_resources()
                {
                    for pair in self.tables.pairs(bits) {
                        self.owned_handles(value, pair.value, out);
                    }
                }
            }
            Ty::Stream(Stream::File) => out.push(bits),
            Ty::Enum(e) => {
                let words = &self.buffers[bits as usize];
                for (ty, word) in e.0.variants[words[0] as usize]
                    .fields
                    .iter()
                    .zip(&words[1..])
                {
                    if ty.owns_resources() {
                        self.owned_handles(ty, *word, out);
                    }
                }
            }
            _ => {
                if let Some(fields) = ty.fields() {
                    for (f, word) in fields.iter().zip(&self.buffers[bits as usize][..]) {
                        if f.ty.owns_resources() {
                            self.owned_handles(&f.ty, *word, out);
                        }
                    }
                }
            }
        }
    }
    pub fn words(&mut self, values: Vec<u64>) -> u64 {
        self.buffers.insert(values)
    }
    pub fn bytes(&mut self, bytes: Vec<u8>) -> u64 {
        self.buffers.insert_bytes(bytes)
    }
    pub(super) fn borrow_bytes(&self, id: u64) -> &[u8] {
        self.buffers
            .elements(id as usize)
            .expect("checked byte buffer")
            .bytes()
    }
    pub(super) fn open_vector(&self, handle: usize, view: &mut [usize; 2]) -> *const ColumnHeader {
        let (id, start, len) = self.buffers.prefixes[handle];
        *view = [len, start];
        &self.buffers.storage[id].header
    }

    pub(super) fn publish_vector(&mut self, id: usize, start: usize, len: usize) -> u64 {
        self.buffers.prefix(id, start, len)
    }

    pub(super) fn grow_vector(
        &mut self,
        id: usize,
        start: usize,
        len: usize,
        word: u64,
    ) -> *const ColumnHeader {
        let new_id = self.buffers.grow(id, start, len, word);
        &self.buffers.storage[new_id].header
    }

    pub fn new_word_map(&mut self) -> u64 {
        self.tables.empty_words()
    }

    pub fn read_word_entry(&mut self, map: u64, key: u64, default: u64) -> u64 {
        *self.tables.words(map).entry(key).or_insert(default)
    }

    pub fn write_word_entry(&mut self, map: u64, key: u64, value: u64) -> u64 {
        *self
            .tables
            .words(map)
            .get_mut(&key)
            .expect("paired entry read") = value;
        map
    }

    pub fn field(&self, value: u64, index: usize) -> u64 {
        self.buffers[value as usize][index]
    }

    pub fn element(&self, vector: u64, index: u64) -> Result<u64, String> {
        let source = self.vector_data(vector);
        source.word(index as usize).ok_or_else(|| {
            format!(
                "index {} outside vector of length {}",
                index as i64,
                source.len()
            )
        })
    }

    pub fn vector_len(&self, vector: u64) -> u64 {
        self.vector_data(vector).len() as u64
    }

    pub fn slice(&mut self, vector: u64, lo: u64, hi: u64) -> Option<u64> {
        let (storage, start, len) = self.buffers.prefixes[vector as usize];
        let (lo, hi) = (lo as usize, hi as usize);
        (lo <= hi && hi <= len).then(|| self.buffers.prefix(storage, start + lo, hi - lo))
    }

    pub fn append(&mut self, vector: u64, item: u64) -> u64 {
        self.buffers.append(vector as usize, item)
    }

    pub fn empty_prefix(&mut self, vector: u64) -> u64 {
        let (storage, start, _) = self.buffers.prefixes[vector as usize];
        self.buffers.prefix(storage, start, 0)
    }

    pub fn extend_prefix(&mut self, vector: u64, item: u64) -> u64 {
        let (storage, start, len) = self.buffers.prefixes[vector as usize];
        self.buffers.store(storage, start + len, item);
        self.buffers.prefix(storage, start, len + 1)
    }

    pub fn store_element(&mut self, vector: u64, index: u64, item: u64) -> Result<u64, String> {
        let (storage, start, len) = self.buffers.prefixes[vector as usize];
        if index as usize >= len {
            return Err(format!(
                "index {} outside vector of length {len}",
                index as i64
            ));
        }
        self.buffers.store(storage, start + index as usize, item);
        Ok(vector)
    }

    pub fn type_id(&mut self, ty: &Ty) -> u64 {
        self.types.insert_full(ty.clone()).0 as u64
    }

    pub fn string(&mut self, value: String) -> u64 {
        self.strings.insert_full(value.into()).0 as u64
    }

    pub(super) fn borrow_string(&self, handle: u64) -> Option<&str> {
        self.strings.get_index(handle as usize).map(|s| s.as_str())
    }

    pub fn encode(&mut self, value: &Value) -> u64 {
        match value {
            Value::Regex(pattern) => self.patterns.insert_full(pattern.clone()).0 as u64,
            Value::Nat(text) => {
                self.naturals
                    .push(text.parse().expect("checked Nat literal"));
                (self.naturals.len() - 1) as u64
            }
            Value::BigInt(text) => {
                self.numbers
                    .push(text.parse().expect("checked integer literal"));
                (self.numbers.len() - 1) as u64
            }
            Value::Hash(t, stamp, entries) => {
                let mut table = self.tables.empty();
                for entry in entries.0.chunks(t.0.len()) {
                    let key = self.encode(&entry[0]);
                    let value = entry.get(1).map_or(0, |v| self.encode(v));
                    table = self.tables.set(
                        table,
                        &key_bytes(
                            &self.strings,
                            &self.buffers,
                            t.key(),
                            key,
                            &key.to_le_bytes(),
                        ),
                        Some(Pair { key, value }),
                    );
                }
                self.tables.restore_stamp(table, *stamp);
                table
            }
            Value::Stream(_, handle) => *handle,
            Value::U8(n) => u64::from(*n),
            Value::Char(ch) => u64::from(ch.0),
            Value::SharedView(bytes) => self.import_bytes(bytes.0.clone()),
            Value::ByteView(text, start, len) => self.buffers.text_view(text.clone(), *start, *len),
            Value::Usize(n) => *n as u64,
            Value::I64(n) => *n as u64,
            Value::I32(n) => i64::from(*n) as u64,
            Value::I8(_) | Value::I16(_) | Value::Isize(_) | Value::I128(_)
            | Value::U16(_) | Value::U128(_) | Value::F32(_) => {
                unreachable!("native scalar values stay in generated Rust")
            }
            Value::U64(n) => *n,
            Value::U32(n) => u64::from(*n),
            Value::F64(bits) => *bits,
            Value::Bool(b) => u64::from(*b),
            Value::Null => 0,
            Value::Type(ty) => self.type_id(ty),
            Value::String(s) => self.strings.insert_full(s.clone()).0 as u64,
            Value::Variant(e, tag, items) => {
                let mut words = vec![*tag as u64];
                words.extend(items.0.iter().map(|v| self.encode(v)));
                words.resize(Ty::Enum(e.clone()).aggregate_words().unwrap(), 0);
                self.buffers.insert(words)
            }
            Value::Vector(Element::U8, items) => self.buffers.insert_bytes(
                items
                    .0
                    .iter()
                    .map(|v| {
                        let Value::U8(b) = v else {
                            unreachable!("verified byte vector")
                        };
                        *b
                    })
                    .collect(),
            ),
            Value::Vector(_, items) | Value::Struct(_, items) | Value::Closure(_, items) => {
                let values = items.0.iter().map(|v| self.encode(v)).collect();
                self.buffers.insert(values)
            }
        }
    }

    pub fn read(&self, tag: u64, bits: u64) -> Option<Value> {
        self.decode(self.types.get_index(tag as usize)?, bits)
    }

    pub(super) fn write_value(
        &self,
        output: &mut dyn std::io::Write,
        tag: u64,
        bits: u64,
    ) -> std::io::Result<()> {
        let invalid = || std::io::Error::other("invalid value returned by JIT");
        let ty = self.types.get_index(tag as usize).ok_or_else(invalid)?;
        if *ty == Ty::String {
            let text = self.borrow_string(bits).ok_or_else(invalid)?;
            return writeln!(output, "{text:?}");
        }
        let value = self.decode(ty, bits).ok_or_else(invalid)?;
        writeln!(output, "{value}")
    }

    pub fn decode(&self, ty: &Ty, bits: u64) -> Option<Value> {
        let id = bits as usize;
        Some(match ty {
            Ty::Regex => Value::Regex(self.patterns.get_index(id)?.clone()),
            Ty::Nat => Value::Nat(self.naturals.get(id)?.to_string().into()),
            Ty::BigInt => Value::BigInt(self.numbers.get(id)?.to_string().into()),
            Ty::Hash(t) => {
                let mut entries = Vec::new();
                for p in self.tables.pairs(bits) {
                    entries.push(self.decode(t.key(), p.key)?);
                    if let Some(v) = t.value() {
                        entries.push(self.decode(v, p.value)?);
                    }
                }
                Value::Hash(t.clone(), self.tables.stamp(bits), Values(entries))
            }
            Ty::Stream(s) => Value::Stream(*s, bits),
            Ty::U8 => Value::U8(u8::try_from(bits).ok()?),
            Ty::Char => Value::Char(UnicodeScalar(char::from_u32(u32::try_from(bits).ok()?)?)),
            Ty::ByteView => self.buffers.view_value(id)?,
            Ty::Usize => Value::Usize(bits as usize),
            Ty::RustNumber(crate::value::RustNumber::I32) => Value::I32(bits as i32),
            Ty::RustNumber(crate::value::RustNumber::U64) => Value::U64(bits),
            Ty::RustNumber(crate::value::RustNumber::U32) => Value::U32(u32::try_from(bits).ok()?),
            Ty::RustNumber(_) | Ty::RustObject(_) => return None, // native host values stay in generated Rust
            Ty::I64 => Value::I64(bits as i64),
            Ty::F64 => Value::F64(bits),
            Ty::Bool => Value::Bool(bits != 0),
            Ty::Null => Value::Null,
            Ty::Type => Value::Type(self.types.get_index(id)?.clone()),
            Ty::String => Value::String(self.strings.get_index(id)?.clone()),
            Ty::Vector(Element::U8) => Value::Vector(
                Element::U8,
                Values(
                    self.buffers
                        .elements(id)?
                        .bytes()
                        .iter()
                        .copied()
                        .map(Value::U8)
                        .collect(),
                ),
            ),
            Ty::Vector(el) => {
                let ty = el.ty();
                let items = self
                    .buffers
                    .get(id)?
                    .iter()
                    .map(|&v| self.decode(&ty, v))
                    .collect::<Option<_>>()?;
                Value::Vector(el.clone(), Values(items))
            }
            Ty::Enum(e) => {
                let words = self.buffers.get(id)?;
                let tag = *words.first()? as usize;
                let layout = e.0.variants.get(tag)?;
                let fields = layout
                    .fields
                    .iter()
                    .zip(words.get(1..=layout.fields.len())?)
                    .map(|(ty, &v)| self.decode(ty, v))
                    .collect::<Option<_>>()?;
                Value::Variant(e.clone(), tag, Values(fields))
            }
            Ty::Future(_) | Ty::Errors(_) | Ty::Infer(_) | Ty::InferredVector(_) => return None,
            Ty::Struct(_) | Ty::Closure(_) => {
                let fields = self.buffers.get(id)?;
                let layout = match ty {
                    Ty::Struct(record) => &record.0.fields,
                    Ty::Closure(ty) => &ty.0.captures,
                    _ => unreachable!(),
                };
                if fields.len() != layout.len() {
                    return None;
                }
                let items = layout
                    .iter()
                    .zip(fields)
                    .map(|(f, &v)| self.decode(&f.ty, v))
                    .collect::<Option<_>>()?;
                match ty {
                    Ty::Struct(r) => Value::Struct(r.clone(), Values(items)),
                    Ty::Closure(c) => Value::Closure(c.clone(), Values(items)),
                    _ => unreachable!(),
                }
            }
        })
    }

    fn equal(&self, ty: &Ty, a: u64, b: u64) -> bool {
        match ty {
            Ty::Nat => self.naturals[a as usize] == self.naturals[b as usize],
            Ty::BigInt => self.numbers[a as usize] == self.numbers[b as usize],
            Ty::Hash(t) => {
                self.tables.len(a) == self.tables.len(b)
                    && self.tables.pairs(a).all(|p| {
                        let scalar = p.key.to_le_bytes();
                        let key = key_bytes(&self.strings, &self.buffers, t.key(), p.key, &scalar);
                        self.tables.get(b, &key).is_some_and(|other| {
                            t.value()
                                .is_none_or(|ty| self.equal(ty, p.value, other.value))
                        })
                    })
            }
            Ty::F64 => f64::from_bits(a) == f64::from_bits(b),
            Ty::ByteView | Ty::Vector(Element::U8) => {
                self.buffers.elements(a as usize).unwrap().bytes()
                    == self.buffers.elements(b as usize).unwrap().bytes()
            }
            Ty::Vector(el) => {
                let (a, b) = (&self.buffers[a as usize], &self.buffers[b as usize]);
                if *el == Element::F64 || el.is_aggregate() {
                    let ty = el.ty();
                    a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| self.equal(&ty, x, y))
                } else {
                    a == b
                }
            }
            Ty::Struct(record) => {
                let (a, b) = (&self.buffers[a as usize], &self.buffers[b as usize]);
                record
                    .0
                    .fields
                    .iter()
                    .enumerate()
                    .all(|(i, f)| self.equal(&f.ty, a[i], b[i]))
            }
            Ty::Enum(e) => {
                let (a, b) = (&self.buffers[a as usize], &self.buffers[b as usize]);
                a[0] == b[0]
                    && e.0.variants[a[0] as usize]
                        .fields
                        .iter()
                        .enumerate()
                        .all(|(i, ty)| self.equal(ty, a[i + 1], b[i + 1]))
            }
            _ => a == b,
        }
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub enum Kernel {
    Thread(crate::value::ThreadOp, Vec<Ty>),
    Char(CharOp),
    Regex(RegexOp),
    Big(BigOp),
    Nat(NatOp),
    CloneBox(crate::value::CloneOp, Ty),
    BoxNew(usize, Ty),
    BoxRead,
    BoxTake(usize),
    BoxWrite(Ty),
    Hash(HashOp, Option<Ty>),
    StringCmp,
    Io(IoOp, usize),
    Owners(OwnerAction, Vec<Ty>),
    Pack,
    PackBytes,
    AsBytes,
    CopyBytes,
    FromUtf8,
    Field(usize),
    Index,
    Gather,
    SetElement,
    SetRange,
    Mask,
    Compare {
        op: Operator,
        left: Ty,
        right: Ty,
    },
    Length,
    Append,
    ReserveHint,
    Indices,
    IndexRange,
    Filled(Element),
    Nchar,
    StringLen,
    Paste0(Vec<Ty>),
    Format(crate::value::FormatPlan, Vec<Ty>),
    PrintFormatted(crate::value::PrintMacro, crate::value::FormatPlan, Vec<Ty>),
    Panic,
    CheckResult {
        error: Ty,
        diagnostic: crate::value::ResultDiagnostic,
    },
    JoinText,
    ParseInt,
    ParseIntParts,
    ParseUsizeParts,
    ParseFloat,
    FormatFixed(Ty),
    Equal(Ty),
    NewWordMap,
    StartsWith,
    StringRange,
    SliceFirst,
    SliceSlot,
    BoxTag(Vec<Ty>),
    BoxCase(Ty),
}

impl Kernel {
    pub fn error_kind(&self, arity: usize) -> Option<&'static str> {
        match self {
            Self::Thread(
                crate::value::ThreadOp::Collect(..)
                | crate::value::ThreadOp::Reduce(..)
                | crate::value::ThreadOp::Fork(..),
                _,
            ) => Some("ThreadError"),
            Self::Thread(
                crate::value::ThreadOp::Spawn(..)
                | crate::value::ThreadOp::Join(_)
                | crate::value::ThreadOp::ScopedSpawn(..)
                | crate::value::ThreadOp::ScopeWait(_),
                _,
            ) => Some("ThreadError"),
            Self::Thread(crate::value::ThreadOp::ScopeMerge(_), _) => Some("ShapeError"),
            Self::Regex(RegexOp::Compile) => Some("RegexError"),
            Self::Big(op) => op.error(),
            Self::Io(op, _) => op.error_kind(),
            Self::Index | Self::Gather | Self::SetElement => Some("IndexError"),
            Self::SetRange
            | Self::Mask
            | Self::Compare {
                left: Ty::Vector(_),
                right: Ty::Vector(_),
                ..
            } => Some("ShapeError"),
            Self::Filled(_) | Self::IndexRange => Some("LengthError"),
            Self::Nchar if arity == 2 => Some("ArgumentError"),
            Self::ParseInt | Self::ParseFloat => Some("ParseError"),
            Self::FormatFixed(_) => Some("ArgumentError"),
            Self::Panic | Self::PrintFormatted(..) => Some("Panic"),
            Self::CheckResult { diagnostic, .. } => Some(diagnostic.kind()),
            Self::FromUtf8 => Some("Utf8Error"),
            _ => None,
        }
    }

    // The collection ABI is the sole caller. Inlining keeps its successful
    // word result in a register across the call to the selected kernel.
    #[inline(always)]
    pub(super) fn run(&self, heap: &mut Heap, args: &[u64]) -> Result<u64, String> {
        Ok(match self {
            Self::Char(CharOp::Next) => {
                let text = &heap.strings[args[0] as usize];
                let (end, ch) = crate::host_std::next_char(text, args[1] as i64);
                heap.words(vec![end as u64, u64::from(ch)])
            }
            Self::Char(op) => {
                let ch = char::from_u32(args[0] as u32).expect("verified char operand");
                match op {
                    CharOp::IsAlphabetic => u64::from(ch.is_alphabetic()),
                    CharOp::IsAlphanumeric => u64::from(ch.is_alphanumeric()),
                    CharOp::IsAsciiAlphabetic => u64::from(ch.is_ascii_alphabetic()),
                    CharOp::IsAsciiAlphanumeric => u64::from(ch.is_ascii_alphanumeric()),
                    CharOp::LenUtf8 => ch.len_utf8() as u64,
                    CharOp::ToString => heap.string(ch.to_string()),
                    CharOp::Next => unreachable!("handled with the source string"),
                }
            }
            Self::Regex(RegexOp::Compile) => {
                let source = &heap.strings[args[0] as usize];
                if let Some(id) = heap.patterns.get_index_of(source.as_str()) {
                    id as u64
                } else {
                    let pattern = Pattern::new(source.clone());
                    pattern.regex()?;
                    heap.patterns.insert_full(pattern).0 as u64
                }
            }
            Self::Regex(op) => {
                let re = heap.patterns[args[0] as usize].regex()?;
                let text = heap.strings[args[1] as usize].as_str();
                match op {
                    RegexOp::Test => u64::from(re.is_match(text)),
                    RegexOp::Next => {
                        let (lo, hi) = crate::host_std::pattern::next_match(
                            re,
                            text,
                            args[2] as i64,
                            args[3] as i64,
                        );
                        heap.words(vec![lo as u64, hi as u64])
                    }
                    RegexOp::Replace | RegexOp::ReplaceAll => {
                        let replacement = heap.strings[args[2] as usize].as_str();
                        heap.string(super::scalars::replace(*op, re, text, replacement))
                    }
                    RegexOp::Compile => unreachable!(),
                }
            }
            Self::Nat(NatOp::FromIndex) => {
                let n = u64::try_from(args[0] as i64).map_err(|_| "negative Nat index")?;
                heap.naturals.push(n.into());
                (heap.naturals.len() - 1) as u64
            }
            Self::Nat(op) => {
                let a = &heap.naturals[args[0] as usize];
                let b = args.get(1).map(|id| &heap.naturals[*id as usize]);
                match op.apply(a, b) {
                    NatResult::Number(n) => {
                        heap.naturals.push(n);
                        (heap.naturals.len() - 1) as u64
                    }
                    NatResult::Tag(tag) => tag as u64,
                    NatResult::Index(i) => i.ok_or("Nat index exceeds usize")? as u64,
                    NatResult::Flag(value) => u64::from(value),
                }
            }
            Self::Big(BigOp::Parse | BigOp::FromInt) => {
                let number = if matches!(self, Self::Big(BigOp::Parse)) {
                    heap.strings[args[0] as usize]
                        .parse::<BigInt>()
                        .map_err(|e| e.to_string())?
                } else {
                    BigInt::from(args[0] as i64)
                };
                heap.numbers.push(number);
                (heap.numbers.len() - 1) as u64
            }
            Self::Big(BigOp::Text) => heap.string(heap.numbers[args[0] as usize].to_string()),
            Self::Big(op) => {
                if matches!(op, BigOp::Div | BigOp::Rem)
                    && super::scalars::zero(&heap.numbers[args[1] as usize])
                {
                    return Err("integer division by zero".into());
                }
                super::scalars::bigint(*op, &mut heap.numbers, args)
            }
            Self::Hash(op, key_ty) => match op {
                HashOp::Finish => crate::host_std::hash_finish(heap.borrow_bytes(args[0])),
                HashOp::Bytes => {
                    let mut out = vec![];
                    heap.decode(key_ty.as_ref().expect("checked hash input"), args[0])
                        .and_then(|v| v.hash_input(&mut out))
                        .ok_or("invalid hash input")?;
                    heap.bytes(out)
                }
                HashOp::Keys => heap.words(heap.tables.pairs(args[0]).map(|p| p.key).collect()),
                HashOp::New(_) => heap.tables.empty(),
                HashOp::Rebind => heap.tables.renew(args[0]),
                HashOp::Entries => {
                    let entries = heap
                        .tables
                        .pairs(args[0])
                        .map(|pair| heap.buffers.insert(vec![pair.key, pair.value]))
                        .collect();
                    heap.words(entries)
                }
                HashOp::Len => heap.tables.len(args[0]) as u64,
                HashOp::Entry(_, source) => {
                    let name = heap.string(source.clone());
                    heap.buffers
                        .insert(vec![args[1], name, heap.tables.stamp(args[0])])
                }
                _ => {
                    let scalar = args[1].to_le_bytes();
                    let key = key_bytes(
                        &heap.strings,
                        &heap.buffers,
                        key_ty.as_ref().expect("checked query"),
                        args[1],
                        &scalar,
                    );
                    let key = key.as_ref();
                    match op {
                        HashOp::Contains => u64::from(heap.tables.get(args[0], key).is_some()),
                        HashOp::SetInsert | HashOp::SetRemove => {
                            let item = matches!(op, HashOp::SetInsert).then_some(Pair {
                                key: args[1],
                                value: 0,
                            });
                            let (next, changed) = heap.tables.edit(args[0], key, item, false);
                            heap.buffers.insert(vec![u64::from(changed), next])
                        }
                        HashOp::GetOrDefault => heap
                            .tables
                            .get(args[0], key)
                            .map_or(args[2], |pair| pair.value),
                        HashOp::Get(e, _) | HashOp::Previous(e) => {
                            let some =
                                e.0.variants
                                    .iter()
                                    .position(|v| v.name == "Some")
                                    .expect("checked Option");
                            let mut words = vec![(1 - some) as u64, 0];
                            if let Some(pair) = heap.tables.get(args[0], key) {
                                words[0] = some as u64;
                                words[1] = if let HashOp::Get(_, source) = op {
                                    let name = heap.string(source.clone());
                                    heap.buffers.insert(vec![
                                        pair.value,
                                        name,
                                        heap.tables.stamp(args[0]),
                                    ])
                                } else {
                                    pair.value
                                };
                            }
                            heap.buffers.insert(words)
                        }
                        HashOp::SlotValue => {
                            heap.tables
                                .get(args[0], key)
                                .ok_or("map entry is no longer present")?
                                .value
                        }
                        HashOp::Ensure if heap.tables.get(args[0], key).is_some() => {
                            heap.tables.renew(args[0])
                        }
                        HashOp::Put | HashOp::Replace | HashOp::Ensure => heap.tables.set(
                            args[0],
                            key,
                            Some(Pair {
                                key: args[1],
                                value: args.get(2).copied().unwrap_or(0),
                            }),
                        ),
                        HashOp::Remove => heap.tables.set(args[0], key, None),
                        _ => unreachable!(),
                    }
                }
            },
            Self::NewWordMap => heap.new_word_map(),
            Self::SliceSlot => {
                let index = args[1];
                let words = if index < heap.vector_data(args[0]).len() as u64 {
                    vec![0, heap.buffers.insert(vec![index])]
                } else {
                    vec![1, 0]
                };
                heap.buffers.insert(words)
            }
            Self::SliceFirst => {
                let words = if let Some(value) = heap.vector_data(args[0]).word(0) {
                    let source = heap.string(String::new());
                    let reference = heap.buffers.insert(vec![value, source, 0]);
                    vec![0, reference]
                } else {
                    vec![1, 0]
                };
                heap.buffers.insert(words)
            }
            Self::StringRange => {
                let text = heap.strings[args[0] as usize]
                    .get(args[1] as usize..args[2] as usize)
                    .map(str::to_owned);
                let words = if let Some(text) = text {
                    let value = heap.string(text);
                    let source = heap.string(String::new());
                    let reference = heap.buffers.insert(vec![value, source, 0]);
                    vec![0, reference]
                } else {
                    vec![1, 0]
                };
                heap.buffers.insert(words)
            }
            Self::StartsWith => u64::from(
                heap.strings[args[0] as usize].starts_with(heap.strings[args[1] as usize].as_str()),
            ),
            Self::StringCmp => heap.strings[args[0] as usize]
                .as_str()
                .cmp(heap.strings[args[1] as usize].as_str()) as i64
                as u64,
            Self::Thread(..)
            | Self::CloneBox(..)
            | Self::Io(..)
            | Self::PrintFormatted(..)
            | Self::Owners(..)
            | Self::BoxNew(..)
            | Self::BoxRead
            | Self::BoxTag(_)
            | Self::BoxCase(_)
            | Self::BoxWrite(_)
            | Self::BoxTake(_) => {
                unreachable!("I/O uses the invocation's process and streams")
            }
            Self::Pack => heap.buffers.insert(args.to_vec()),
            Self::PackBytes => heap
                .buffers
                .insert_bytes(args.iter().map(|&word| word as u8).collect()),
            Self::AsBytes => {
                let text = &heap.strings[args[0] as usize];
                heap.buffers.text_view(text.clone(), 0, text.len())
            }
            Self::CopyBytes => {
                let bytes = heap
                    .buffers
                    .elements(args[0] as usize)
                    .unwrap()
                    .bytes()
                    .to_vec();
                heap.buffers.insert_bytes(bytes)
            }
            Self::FromUtf8 => {
                let bytes = heap.buffers.elements(args[0] as usize).unwrap().bytes();
                let text = std::str::from_utf8(bytes)
                    .map_err(|e| e.to_string())?
                    .to_owned();
                heap.string(text)
            }
            Self::Append => heap.buffers.append(args[0] as usize, args[1]),
            Self::ReserveHint => heap.buffers.reserve_hint(args[0], args[1] as i64),
            Self::SetRange => {
                let source = heap.buffers.elements(args[0] as usize).unwrap();
                let items = heap.buffers.elements(args[3] as usize).unwrap();
                let range = args[1] as usize..args[2] as usize;
                if range.end.checked_sub(range.start) != Some(items.len())
                    || range.end > source.len()
                {
                    return Err(
                        "replacement must have the same length as the borrowed slice".into(),
                    );
                }
                fn replace<T: Copy>(
                    source: &[T],
                    range: std::ops::Range<usize>,
                    items: &[T],
                ) -> Vec<T> {
                    let mut out = source.to_vec();
                    out[range].copy_from_slice(items);
                    out
                }
                match (source, items) {
                    (Elements::Words(w), Elements::Words(other)) => {
                        heap.buffers.insert(replace(w, range, other))
                    }
                    (Elements::Bytes(b), Elements::Bytes(other)) => {
                        heap.buffers.insert_bytes(replace(b, range, other))
                    }
                    _ => unreachable!("verified range element types"),
                }
            }
            Self::SetElement => {
                let source = heap.buffers.elements(args[0] as usize).unwrap();
                let i = args[1] as usize;
                if i >= source.len() {
                    return Err(format!(
                        "index {} outside vector of length {}",
                        i as i64,
                        source.len()
                    ));
                }
                match source {
                    Elements::Words(w) => {
                        let mut out = w.to_vec();
                        out[i] = args[2];
                        heap.buffers.insert(out)
                    }
                    Elements::Bytes(b) => {
                        let mut out = b.to_vec();
                        out[i] = args[2] as u8;
                        heap.buffers.insert_bytes(out)
                    }
                }
            }
            Self::Field(i) => heap.field(args[0], *i),
            Self::Index => heap.element(args[0], args[1])?,
            Self::Gather => {
                let source = heap.vector_data(args[0]);
                let positions = &heap.buffers[args[1] as usize];
                let selected = source.select(positions.iter().map(|&i| i as usize))?;
                heap.buffers.insert_allocation(selected)
            }
            Self::Length => heap.vector_len(args[0]),
            Self::Mask => {
                let source = heap.buffers.elements(args[0] as usize).unwrap();
                let mask = &heap.buffers[args[1] as usize];
                if source.len() != mask.len() {
                    return Err(format!(
                        "mask length {} differs from vector length {}",
                        mask.len(),
                        source.len()
                    ));
                }
                let selected = source.select(
                    mask.iter()
                        .enumerate()
                        .filter_map(|(i, &keep)| (keep != 0).then_some(i)),
                )?;
                heap.buffers.insert_allocation(selected)
            }
            Self::Compare { op, left, right } => {
                let elements = |ty: &Ty, at: usize| match ty {
                    Ty::Vector(_) => heap.buffers.elements(args[at] as usize).unwrap(),
                    _ => Elements::Words(&args[at..=at]),
                };
                let (a, b) = (elements(left, 0), elements(right, 1));
                let len = match (a.len(), b.len()) {
                    (1, n) | (n, 1) => n,
                    (m, n) if m == n => m,
                    (m, n) => return Err(format!("cannot broadcast vector lengths {m} and {n}")),
                };
                let ta = left.column_element().expect("verified comparison").ty();
                let tb = right.column_element().expect("verified comparison").ty();
                let predicate = (0..len)
                    .map(|i| {
                        let a = a.word(if a.len() == 1 { 0 } else { i }).unwrap();
                        let b = b.word(if b.len() == 1 { 0 } else { i }).unwrap();
                        let order = compare_elements(heap, &ta, a, &tb, b);
                        u64::from(match op {
                            Operator::Eq => order == Some(Ordering::Equal),
                            Operator::Ne => order != Some(Ordering::Equal),
                            Operator::Lt => order == Some(Ordering::Less),
                            Operator::Le => order.is_some_and(Ordering::is_le),
                            Operator::Gt => order == Some(Ordering::Greater),
                            Operator::Ge => order.is_some_and(Ordering::is_ge),
                            _ => unreachable!("verified comparison"),
                        })
                    })
                    .collect();
                heap.buffers.insert(predicate)
            }
            Self::Indices => {
                let n = heap.buffers.elements(args[0] as usize).unwrap().len() as u64;
                heap.buffers.insert((0..n).collect())
            }
            Self::Filled(_) | Self::IndexRange => {
                let (&count, seed) = args.split_last().expect("verified fill arguments");
                let n = usize::try_from(count as i64)
                    .map_err(|_| format!("negative vector length {}", count as i64))?;
                if matches!(self, Self::Filled(Element::U8)) {
                    let mut bytes = Vec::new();
                    bytes
                        .try_reserve_exact(n)
                        .map_err(|_| format!("cannot allocate vector of length {n}"))?;
                    bytes.resize(n, seed.first().copied().unwrap_or(0) as u8);
                    return Ok(heap.buffers.insert_bytes(bytes));
                }
                let mut values = Vec::new();
                values
                    .try_reserve_exact(n)
                    .map_err(|_| format!("cannot allocate vector of length {n}"))?;
                if matches!(self, Self::IndexRange) {
                    values.extend(0..n as u64);
                } else {
                    let word = if let [value] = seed {
                        *value
                    } else if matches!(self, Self::Filled(Element::String)) {
                        heap.string(String::new())
                    } else {
                        0
                    };
                    values.resize(n, word);
                }
                heap.buffers.insert(values)
            }
            Self::StringLen => heap.borrow_string(args[0]).expect("valid JIT string handle").len() as u64,
            Self::Nchar => {
                let text = heap
                    .borrow_string(args[0])
                    .expect("valid JIT string handle");
                let mode = args
                    .get(1)
                    .map(|&mode| heap.borrow_string(mode).expect("valid JIT string handle"))
                    .unwrap_or("chars");
                crate::host_std::nchar(text, mode)? as u64
            }
            Self::ParseInt => {
                let text = &heap.strings[args[0] as usize];
                text.parse::<i64>()
                    .map_err(|e| format!("invalid i64 {text:?}: {e}"))? as u64
            }
            Self::ParseIntParts | Self::ParseUsizeParts => {
                let text = &heap.strings[args[0] as usize];
                let (value, kind) = if matches!(self, Self::ParseUsizeParts) {
                    let (n, kind) = crate::host_std::parse_integer_parts::<usize>(text);
                    (n as u64, kind)
                } else {
                    let (n, kind) = crate::host_std::parse_integer_parts::<i64>(text);
                    (n as u64, kind)
                };
                heap.words(vec![value, kind as u64])
            }
            Self::ParseFloat => {
                let text = &heap.strings[args[0] as usize];
                text.parse::<f64>()
                    .map_err(|e| format!("invalid f64 {text:?}: {e}"))?
                    .to_bits()
            }
            Self::FormatFixed(ty) => {
                // Rust's formatter represents precision with a u16.
                let digits = u16::try_from(args[1] as i64).map_err(|_| {
                    format!(
                        "digits must be between 0 and {}, received {}",
                        u16::MAX,
                        args[1] as i64
                    )
                })? as usize;
                let text = match ty {
                    Ty::I64 => {
                        let mut text = (args[0] as i64).to_string();
                        if digits > 0 {
                            text.push('.');
                            text.extend(std::iter::repeat_n('0', digits));
                        }
                        text
                    }
                    Ty::F64 => {
                        let number = f64::from_bits(args[0]);
                        if number.is_finite() {
                            format!("{number:.digits$}")
                        } else {
                            Value::F64(args[0]).to_string()
                        }
                    }
                    _ => unreachable!("verified numeric format operand"),
                };
                heap.string(text)
            }
            Self::Paste0(types) => {
                use std::fmt::Write;
                let mut text = String::new();
                for (ty, &id) in types.iter().zip(args) {
                    match ty {
                        Ty::String => text.push_str(&heap.strings[id as usize]),
                        Ty::Char => text.push(char::from_u32(id as u32).expect("checked char")),
                        _ => write!(text, "{}", heap.decode(ty, id).expect("checked scalar"))
                            .unwrap(),
                    }
                }
                heap.string(text)
            }
            Self::Format(plan, types) => {
                let text = super::format::render(plan, heap, types, args);
                heap.string(text)
            }
            Self::Panic => return Err(heap.strings[args[0] as usize].to_string()),
            Self::CheckResult { error, diagnostic } => {
                if args[0] != 0 {
                    let value = heap.decode(error, args[1]).ok_or("invalid Result error")?;
                    return Err(diagnostic.message(&value));
                }
                0
            }
            Self::JoinText => {
                let mut text = String::new();
                let separator = &heap.strings[args[1] as usize];
                for i in 0..heap.vector_len(args[0]) {
                    if i != 0 {
                        text.push_str(separator);
                    }
                    let id = heap.element(args[0], i)?;
                    text.push_str(&heap.strings[id as usize]);
                }
                heap.string(text)
            }
            Self::Equal(ty) => u64::from(heap.equal(ty, args[0], args[1])),
        })
    }
}

fn compare_elements(heap: &Heap, ta: &Ty, a: u64, tb: &Ty, b: u64) -> Option<Ordering> {
    match (ta, tb) {
        (Ty::I64, Ty::I64) => Some((a as i64).cmp(&(b as i64))),
        (Ty::F64, Ty::F64) => f64::from_bits(a).partial_cmp(&f64::from_bits(b)),
        (Ty::Struct(_) | Ty::Enum(_), _) => heap.equal(ta, a, b).then_some(Ordering::Equal),
        _ => Some(a.cmp(&b)), // Interned strings and booleans accept equality tests.
    }
}

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub struct CallSite {
    pub kernel: Kernel,
    pub arity: usize,
}

#[derive(Default, Clone, serde::Serialize, serde::Deserialize)]
pub struct Data {
    #[serde(default)]
    pub workers: Vec<super::workers::Worker>,
    pub heap: Heap,
    pub sites: Vec<CallSite>,
}

impl Data {
    pub fn scratch_words(&self, external: usize) -> usize {
        self.sites
            .iter()
            .map(|s| s.arity)
            .max()
            .unwrap_or(0)
            .max(external)
            .max(2)
    }
}
