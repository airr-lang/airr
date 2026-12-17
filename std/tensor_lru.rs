//! Per-thread LRU shared by concrete graph plans and device code.
//! In-flight work holds its own handles across eviction.
use super::Error;
use std::{cell::RefCell, collections::VecDeque, rc::Rc};

const LIMIT: usize = 32;

pub(super) struct Cache<K, V>(RefCell<VecDeque<(K, Rc<V>)>>);

impl<K: Eq, V> Cache<K, V> {
    pub const fn new() -> Self {
        Self(RefCell::new(VecDeque::new()))
    }

    pub fn get(&self, key: K, build: impl FnOnce() -> Result<V, Error>) -> Result<Rc<V>, Error> {
        {
            let mut entries = self.0.borrow_mut();
            if let Some(i) = entries.iter().position(|(k, _)| k == &key) {
                let (_, value) = entries.remove(i).unwrap();
                entries.push_front((key, value.clone()));
                return Ok(value);
            }
        }
        let value = Rc::new(build()?);
        let mut entries = self.0.borrow_mut();
        entries.push_front((key, value.clone()));
        entries.truncate(LIMIT);
        Ok(value)
    }
}

impl<K: Eq, V> Default for Cache<K, V> {
    fn default() -> Self {
        Self::new()
    }
}
