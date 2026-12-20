//! Ordered counts and double-ended queues. The AirR wrapper fixes the item
//! type at construction. Only the private adapter crosses the erased ABI.
use indexmap::IndexMap;
use std::{
    any::Any,
    collections::VecDeque,
    hash::Hash,
    sync::{Arc, Mutex},
};
type Counts<T> = IndexMap<T, i64>;

#[path = "compat_queues.rs"]
mod compat_queues;

#[derive(Clone)]
pub struct Storage(Arc<Mutex<Items>>);

struct Items {
    data: Box<dyn Any + Send>,
    total: i64,
}

impl std::fmt::Debug for Storage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<collection>")
    }
}

impl Storage {
    fn new(inner: impl Any + Send) -> Self {
        Self(Arc::new(Mutex::new(Items {
            data: Box::new(inner),
            total: 0,
        })))
    }
    fn with<T: 'static, R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        let mut slot = self.0.lock().unwrap_or_else(|e| e.into_inner());
        f(slot.data.downcast_mut().expect("checked collection type"))
    }
    pub fn counter<T: Clone + Eq + Hash + Send + 'static>(values: &[T]) -> Self {
        let state = Self::new(Counts::<T>::new());
        state.update(values);
        state
    }
    pub fn update<T: Clone + Eq + Hash + 'static>(&self, values: &[T]) {
        let mut slot = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let counts = slot
            .data
            .downcast_mut::<Counts<T>>()
            .expect("checked counter type");
        for x in values {
            *counts.entry(x.clone()).or_default() += 1;
        }
        slot.total += values.len() as i64;
    }
    pub fn total(&self) -> i64 {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).total
    }
    pub fn most_common<T: Clone + 'static>(&self, n: i64) -> Vec<(T, i64)> {
        self.with(|counts: &mut Counts<T>| {
            let mut rows: Vec<_> = counts.iter().collect();
            rows.sort_by(|a, b| b.1.cmp(a.1));
            if n != -1 {
                rows.truncate(n.max(0) as usize);
            }
            rows.into_iter().map(|(k, v)| (k.clone(), *v)).collect()
        })
    }
    pub fn deque<T: Clone + Send + 'static>(values: &[T]) -> Self {
        Self::new(VecDeque::from(values.to_vec()))
    }
    pub fn push<T: 'static>(&self, item: T, left: bool) {
        self.with(|queue: &mut VecDeque<T>| {
            if left {
                queue.push_front(item)
            } else {
                queue.push_back(item)
            }
        })
    }
    pub fn pop<T: 'static>(&self, left: bool) -> Option<T> {
        self.with(|queue: &mut VecDeque<T>| {
            if left {
                queue.pop_front()
            } else {
                queue.pop_back()
            }
        })
    }
}

pub fn bisect_left<T: Ord>(xs: &[T], x: T) -> i64 {
    xs.partition_point(|v| v < &x) as i64
}
pub fn bisect_right<T: Ord>(xs: &[T], x: T) -> i64 {
    xs.partition_point(|v| v <= &x) as i64
}
pub fn insort_left<T: Ord>(xs: &mut Vec<T>, x: T) {
    xs.insert(xs.partition_point(|v| v < &x), x)
}
pub fn insort_right<T: Ord>(xs: &mut Vec<T>, x: T) {
    xs.insert(xs.partition_point(|v| v <= &x), x)
}
fn sink<T: Ord>(xs: &mut [T], mut i: usize) {
    while i < xs.len() / 2 {
        let mut child = 2 * i + 1;
        if child + 1 < xs.len() && xs[child + 1] < xs[child] {
            child += 1;
        }
        if xs[i] <= xs[child] {
            break;
        }
        xs.swap(i, child);
        i = child;
    }
}
pub fn heapify<T: Ord>(xs: &mut [T]) {
    for i in (0..xs.len() / 2).rev() {
        sink(xs, i);
    }
}
pub fn heappush<T: Ord>(xs: &mut Vec<T>, x: T) {
    xs.push(x);
    let mut i = xs.len() - 1;
    while i > 0 {
        let parent = (i - 1) / 2;
        if xs[parent] <= xs[i] {
            break;
        }
        xs.swap(i, parent);
        i = parent;
    }
}
pub fn heappop<T: Ord>(xs: &mut Vec<T>) -> Result<T, String> {
    if xs.is_empty() {
        return Err("heappop from empty heap".into());
    }
    let first = xs.swap_remove(0);
    sink(xs, 0);
    Ok(first)
}
fn select<T: Ord + Clone>(n: i64, xs: &[T], reverse: bool) -> Vec<T> {
    let n = (n.max(0) as usize).min(xs.len());
    if n == 0 {
        return vec![];
    }
    let mut items = xs.to_vec();
    let cmp = |a: &T, b: &T| if reverse { b.cmp(a) } else { a.cmp(b) };
    if n < items.len() {
        items.select_nth_unstable_by(n, cmp);
        items.truncate(n);
    }
    items.sort_by(cmp);
    items
}
pub fn nsmallest<T: Ord + Clone>(n: i64, xs: &[T]) -> Vec<T> {
    select(n, xs, false)
}
pub fn nlargest<T: Ord + Clone>(n: i64, xs: &[T]) -> Vec<T> {
    select(n, xs, true)
}
