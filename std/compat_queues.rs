//! Scalar queues for std::compat. Size and contents change under one lock.
use super::{Storage, VecDeque};
use std::collections::BinaryHeap;

enum Queue<T> {
    Deque(VecDeque<T>),
    Heap(BinaryHeap<T>),
}

impl Storage {
    pub fn queue<T: Clone + Send + Ord + 'static>(values: &[T], heap: bool) -> Self {
        let data = values.to_vec();
        let queue = Self::new(if heap {
            Queue::Heap(BinaryHeap::from(data))
        } else {
            Queue::Deque(VecDeque::from(data))
        });
        queue.0.lock().unwrap().total = values.len() as i64;
        queue
    }

    fn with_queue<T: 'static, R>(&self, f: impl FnOnce(&mut Queue<T>) -> R) -> R {
        let mut slot = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let queue = slot.data.downcast_mut().expect("checked queue type");
        let result = f(queue);
        slot.total = match queue {
            Queue::Deque(q) => q.len(),
            Queue::Heap(q) => q.len(),
        } as i64;
        result
    }

    pub fn queue_push<T: Ord + 'static>(&self, item: T, front: bool) {
        self.with_queue(|queue| match queue {
            Queue::Deque(q) if front => q.push_front(item),
            Queue::Deque(q) => q.push_back(item),
            Queue::Heap(q) => q.push(item),
        })
    }

    pub fn queue_read<T: Clone + Ord + 'static>(&self, front: bool, remove: bool) -> Option<T> {
        self.with_queue(|queue| match queue {
            Queue::Deque(q) => match (front, remove) {
                (true, true) => q.pop_front(),
                (false, true) => q.pop_back(),
                (true, false) => q.front().cloned(),
                (false, false) => q.back().cloned(),
            },
            Queue::Heap(q) if remove => q.pop(),
            Queue::Heap(q) => q.peek().cloned(),
        })
    }
}
