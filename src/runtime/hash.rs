use hashbrown::hash_map::{RawEntryMut, RawVacantEntryMut};
use serde::{Deserialize, Serialize};
use siphasher::sip::SipHasher13;
use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};

#[derive(Clone, Copy, Serialize, Deserialize)]
pub(super) struct Pair {
    pub key: u64,
    pub value: u64,
}

type Changes = Vec<(usize, Option<Pair>)>;

#[derive(Clone)]
pub(super) struct WordState {
    pub(super) keys: [u64; 2],
}

impl Default for WordState {
    fn default() -> Self {
        // Derive two per-map SipHash keys without exposing RandomState's layout.
        let seed = RandomState::new();
        Self {
            keys: [seed.hash_one(0_u64), seed.hash_one(1_u64)],
        }
    }
}

impl BuildHasher for WordState {
    type Hasher = SipHasher13;

    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        SipHasher13::new_with_keys(self.keys[0], self.keys[1])
    }
}

pub(super) type WordTable = hashbrown::HashMap<u64, u64, WordState>;

/// Native code computes the hash. Only its paired load and store may access
/// this bucket before the next lookup, which could grow the table.
#[cfg_attr(feature = "compiler", unsafe(export_name = "airr_word_entry_v2"))]
pub(super) extern "C" fn word_entry(
    words: &mut WordTable,
    hash: u64,
    key: u64,
    default: u64,
) -> *mut u64 {
    debug_assert_eq!(hash, words.hasher().hash_one(key));
    match words.raw_entry_mut().from_key_hashed_nocheck(hash, &key) {
        RawEntryMut::Occupied(entry) => entry.into_mut(),
        RawEntryMut::Vacant(entry) => insert_word(entry, hash, key, default),
    }
}

// Keep insertion and growth out of the hit path, including the registers
// that those operations would otherwise save on every lookup.
#[cold]
#[inline(never)]
fn insert_word(
    entry: RawVacantEntryMut<'_, u64, u64, WordState>,
    hash: u64,
    key: u64,
    default: u64,
) -> &mut u64 {
    entry.insert_hashed_nocheck(hash, key, default).1
}

// Persistent edits append revisions. Mutating a saved revision forks its
// visible rows once. Local scalar maps keep only the current value for each key.
#[derive(Clone, Default, Serialize, Deserialize)]
struct Table {
    #[serde(with = "entries")]
    rows: HashMap<Box<[u8]>, Changes>,
    revision: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    // Native loops keep this address while unrelated maps can grow the arena.
    words: Option<Box<WordTable>>,
}

impl Table {
    // The local table can be returned or published normally. Its first
    // persistent edit establishes revision zero for all existing snapshots.
    fn keep_history(&mut self) {
        if let Some(words) = self.words.take() {
            self.rows = (*words)
                .into_iter()
                .map(|(key, value)| {
                    (
                        Box::from(key.to_le_bytes().as_slice()),
                        vec![(0, Some(Pair { key, value }))],
                    )
                })
                .collect();
        }
    }
}
mod entries {
    use super::*;
    pub fn serialize<S: serde::Serializer>(
        rows: &HashMap<Box<[u8]>, Changes>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(rows)
    }
    pub fn deserialize<'de, D: serde::Deserializer<'de>>(
        deserializer: D,
    ) -> Result<HashMap<Box<[u8]>, Changes>, D::Error> {
        Ok(Vec::<(Box<[u8]>, Changes)>::deserialize(deserializer)?
            .into_iter()
            .collect())
    }
}

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
struct Snapshot {
    table: usize,
    revision: usize,
    len: usize,
    stamp: u64,
}

#[derive(Clone, Default, Serialize, Deserialize)]
pub(super) struct Tables {
    tables: Vec<Table>,
    versions: Vec<Snapshot>,
}

fn visible(changes: &Changes, revision: usize) -> Option<Pair> {
    if let Some(&(last, pair)) = changes.last()
        && last <= revision
    {
        return pair;
    }
    let end = changes.partition_point(|(at, _)| *at <= revision);
    end.checked_sub(1).and_then(|i| changes[i].1)
}

impl Tables {
    fn save(&mut self, mut snapshot: Snapshot) -> u64 {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(1);
        snapshot.stamp = NEXT.fetch_add(1, Ordering::Relaxed);
        let id = self.versions.len();
        self.versions.push(snapshot);
        id as u64
    }

    pub(super) fn empty(&mut self) -> u64 {
        self.add_table(Table::default())
    }

    pub(super) fn empty_words(&mut self) -> u64 {
        self.add_table(Table {
            words: Some(Box::default()),
            ..Table::default()
        })
    }

    fn add_table(&mut self, data: Table) -> u64 {
        let table = self.tables.len();
        self.tables.push(data);
        self.save(Snapshot {
            table,
            ..Snapshot::default()
        })
    }

    #[inline(always)]
    pub(super) fn words(&mut self, handle: u64) -> &mut Box<WordTable> {
        let snapshot = self.versions[handle as usize];
        self.tables[snapshot.table]
            .words
            .as_mut()
            .expect("checked local word map")
    }

    pub(super) fn len(&self, handle: u64) -> usize {
        let s = &self.versions[handle as usize];
        self.tables[s.table]
            .words
            .as_ref()
            .map_or(s.len, |words| words.len())
    }

    fn snapshot_for_edit(&mut self, handle: u64) -> Snapshot {
        let s = &mut self.versions[handle as usize];
        if let Some(words) = &self.tables[s.table].words {
            s.len = words.len();
        }
        *s
    }

    pub(super) fn renew(&mut self, handle: u64) -> u64 {
        let s = self.snapshot_for_edit(handle);
        self.save(s)
    }
    pub(super) fn stamp(&self, handle: u64) -> u64 {
        self.versions[handle as usize].stamp
    }
    pub(super) fn restore_stamp(&mut self, handle: u64, stamp: u64) {
        self.versions[handle as usize].stamp = stamp;
    }

    pub(super) fn get(&self, handle: u64, key: &[u8]) -> Option<Pair> {
        let s = self.versions[handle as usize];
        let table = &self.tables[s.table];
        if let Some(words) = &table.words {
            let key = u64::from_le_bytes(key.try_into().ok()?);
            return words.get(&key).map(|&value| Pair { key, value });
        }
        visible(table.rows.get(key)?, s.revision)
    }

    pub(super) fn pairs(&self, handle: u64) -> impl Iterator<Item = Pair> + '_ {
        let s = self.versions[handle as usize];
        let table = &self.tables[s.table];
        table
            .rows
            .values()
            .filter_map(move |changes| visible(changes, s.revision))
            .chain(
                table
                    .words
                    .iter()
                    .flat_map(|words| words.iter())
                    .map(|(&key, &value)| Pair { key, value }),
            )
    }

    pub(super) fn set(&mut self, handle: u64, key: &[u8], pair: Option<Pair>) -> u64 {
        self.edit(handle, key, pair, true).0
    }

    // Return the new version and whether membership changed. A set keeps the
    // original representative on duplicate insertion, even in a saved version.
    pub(super) fn edit(
        &mut self,
        handle: u64,
        key: &[u8],
        pair: Option<Pair>,
        replace: bool,
    ) -> (u64, bool) {
        let mut s = self.snapshot_for_edit(handle);
        self.tables[s.table].keep_history();
        if s.revision != self.tables[s.table].revision {
            // Avoid copying a historical snapshot for a no-op.
            if (!replace || pair.is_none()) && self.get(handle, key).is_some() == pair.is_some() {
                return (self.save(s), false);
            }
            let rows = self.tables[s.table]
                .rows
                .iter()
                .filter_map(|(key, changes)| {
                    visible(changes, s.revision).map(|p| (key.clone(), vec![(0, Some(p))]))
                })
                .collect();
            s.table = self.tables.len();
            s.revision = 0;
            self.tables.push(Table {
                rows,
                ..Table::default()
            });
        }
        let table = &mut self.tables[s.table];
        let changes = match table.rows.get_mut(key) {
            Some(changes) => changes,
            None if pair.is_none() => return (self.save(s), false),
            None => table.rows.entry(key.into()).or_default(),
        };
        let present = changes.last().is_some_and(|(_, v)| v.is_some());
        match (present, pair.is_some()) {
            (false, false) => return (self.save(s), false),
            (true, true) if !replace => return (self.save(s), false),
            (true, false) => s.len -= 1,
            (false, true) => s.len += 1,
            (true, true) => {}
        }
        s.revision += 1;
        changes.push((s.revision, pair));
        table.revision = s.revision;
        (self.save(s), present != pair.is_some())
    }
}
