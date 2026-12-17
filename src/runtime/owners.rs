use super::{collections::Heap, process::OpenFile};
use crate::value::{OwnerAction, Ty, Value};
use std::{
    collections::{HashMap, HashSet},
    sync::{Arc, Mutex, MutexGuard},
};

enum Resource {
    Thread(super::workers::Handle),
    File(Arc<Mutex<OpenFile>>),
    Boxed(Arc<Value>),
}

struct Slot {
    scope: usize,
    temporary: bool,
    resource: Resource,
}

/// Box payloads own their AirR values independently of the allocating frame.
#[derive(Default)]
pub(super) struct Owners {
    slots: HashMap<u64, Slot>,
}

impl Owners {
    fn insert(&mut self, scope: usize, resource: Resource) -> u64 {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(3);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        self.slots.insert(
            id,
            Slot {
                scope,
                temporary: true,
                resource,
            },
        );
        id
    }

    pub fn thread(&mut self, scope: usize, handle: super::workers::Handle) -> u64 {
        self.insert(scope, Resource::Thread(handle))
    }

    pub fn join(&mut self, id: u64) -> Option<super::workers::Handle> {
        match self.slots.remove(&id)?.resource {
            Resource::Thread(handle) => Some(handle),
            _ => None,
        }
    }

    pub fn transfer(&mut self, value: &Value, scope: usize) -> Self {
        let mut result = Self::default();
        for id in self.contents(value) {
            if let Some(mut slot) = self.slots.remove(&id) {
                slot.scope = scope;
                slot.temporary = true;
                result.slots.insert(id, slot);
            }
        }
        result
    }

    pub fn share(&self, value: &Value, into: &mut Self) -> Result<(), String> {
        let mut work = vec![value];
        while let Some(value) = work.pop() {
            match value {
                Value::Stream(crate::value::Stream::File, id) => {
                    let Some(Slot {
                        resource: Resource::File(file),
                        ..
                    }) = self.slots.get(id)
                    else {
                        return Err("closed shared file".into());
                    };
                    into.slots.entry(*id).or_insert_with(|| Slot {
                        scope: 0,
                        temporary: false,
                        resource: Resource::File(file.clone()),
                    });
                }
                Value::Struct(s, v)
                    if s.is_box()
                        && let Value::I64(id) = v.0[0] =>
                {
                    let id = id as u64;
                    let Some(Slot {
                        resource: Resource::Boxed(payload),
                        ..
                    }) = self.slots.get(&id)
                    else {
                        return Err("expired shared box".into());
                    };
                    if let std::collections::hash_map::Entry::Vacant(slot) = into.slots.entry(id) {
                        slot.insert(Slot {
                            scope: 0,
                            temporary: false,
                            resource: Resource::Boxed(payload.clone()),
                        });
                        work.push(payload);
                    }
                }
                Value::Struct(_, v)
                | Value::Variant(_, _, v)
                | Value::Closure(_, v)
                | Value::Hash(_, _, v) => work.extend(&v.0),
                _ => {}
            }
        }
        Ok(())
    }

    pub fn receive(&mut self, mut other: Self, scope: usize) {
        for slot in other.slots.values_mut() {
            slot.scope = scope;
        }
        self.slots.extend(other.slots);
    }

    pub fn open_file(&mut self, scope: usize, file: OpenFile) -> u64 {
        self.insert(scope, Resource::File(Arc::new(Mutex::new(file))))
    }

    pub fn file(&self, id: u64) -> Option<MutexGuard<'_, OpenFile>> {
        match &self.slots.get(&id)?.resource {
            Resource::File(file) => file.lock().ok(),
            _ => None,
        }
    }

    pub fn take_file(&mut self, id: u64) -> Option<OpenFile> {
        match self.slots.remove(&id)?.resource {
            Resource::File(file) => Arc::try_unwrap(file).ok()?.into_inner().ok(),
            _ => None,
        }
    }

    fn reachable(&self, mut work: Vec<u64>) -> HashSet<u64> {
        let mut seen = HashSet::new();
        while let Some(id) = work.pop() {
            if seen.insert(id)
                && let Some(Slot {
                    resource: Resource::Boxed(value),
                    ..
                }) = self.slots.get(&id)
            {
                value.owned_handles(&mut |id| work.push(id));
            }
        }
        seen
    }

    fn contents(&self, value: &Value) -> HashSet<u64> {
        let mut roots = vec![];
        value.owned_handles(&mut |id| roots.push(id));
        self.reachable(roots)
    }

    fn adopt(&mut self, ids: &HashSet<u64>, scope: usize, temporary: bool) {
        for id in ids {
            if let Some(slot) = self.slots.get_mut(id) {
                slot.scope = scope;
                slot.temporary = temporary;
            }
        }
    }

    pub fn new_box(&mut self, scope: usize, value: Value) -> u64 {
        self.adopt(&self.contents(&value), scope, false);
        self.insert(scope, Resource::Boxed(Arc::new(value)))
    }

    pub fn read_box(&self, id: u64) -> Result<&Value, String> {
        match self.slots.get(&id).map(|s| &s.resource) {
            Some(Resource::Boxed(value)) => Ok(value),
            _ => Err("boxed value is no longer live".into()),
        }
    }

    pub fn write_box(&mut self, id: u64, value: Value) -> Result<(), String> {
        let old = self.contents(self.read_box(id)?);
        let keep = self.contents(&value);
        let slot = self.slots.get_mut(&id).expect("live box");
        let scope = slot.scope;
        let Resource::Boxed(place) = &mut slot.resource else {
            unreachable!()
        };
        *place = Arc::new(value);
        for id in old.difference(&keep) {
            self.slots.remove(id);
        }
        self.adopt(&keep, scope, false);
        Ok(())
    }

    pub fn take_box(&mut self, id: u64, scope: usize) -> Result<Value, String> {
        let Some(Slot {
            resource: Resource::Boxed(value),
            ..
        }) = self.slots.remove(&id)
        else {
            return Err("boxed value is no longer live".into());
        };
        self.adopt(&self.contents(&value), scope, true);
        Ok(Arc::unwrap_or_clone(value))
    }

    pub fn manage(&mut self, action: OwnerAction, heap: &Heap, types: &[Ty], args: &[u64]) {
        let mut roots = vec![];
        match action {
            OwnerAction::Transfer(scope) | OwnerAction::Bind(scope) => {
                for (ty, &bits) in types.iter().zip(args) {
                    heap.owned_handles(ty, bits, &mut roots);
                }
                for id in self.reachable(roots) {
                    if let Some(slot) = self.slots.get_mut(&id) {
                        if matches!(action, OwnerAction::Transfer(_)) {
                            slot.scope = scope;
                            slot.temporary = true;
                        } else if slot.temporary {
                            slot.scope = scope;
                            slot.temporary = false;
                        }
                    }
                }
            }
            OwnerAction::Release | OwnerAction::Leave(..) => {
                for ([_, ty], &[live, bits]) in
                    types.as_chunks::<2>().0.iter().zip(args.as_chunks::<2>().0)
                {
                    if live != 0 {
                        heap.owned_handles(ty, bits, &mut roots);
                    }
                }
                let keep = self.reachable(roots);
                if let OwnerAction::Leave(scope, parent) = action {
                    self.slots.retain(|id, slot| {
                        if slot.scope != scope {
                            return true;
                        }
                        slot.scope = parent;
                        keep.contains(id)
                    });
                } else {
                    for id in keep {
                        self.slots.remove(&id);
                    }
                }
            }
        }
    }
}
