//! Each scope owns its pending joins. Handles borrow the scope and identify
//! one result. Waiting drains all remaining workers in launch order.
use std::{
    any::Any,
    cell::{Cell, RefCell},
    collections::BTreeMap,
    marker::PhantomData,
};

type Finish<'s> = Box<dyn FnOnce() -> Result<Box<dyn Any>, String> + 's>;

trait Pending {
    fn finish(&self, id: usize) -> Result<Box<dyn Any>, String>;
}

pub struct Task<'g, T> {
    group: Option<&'g dyn Pending>,
    id: usize,
    result: PhantomData<fn() -> T>,
}

impl<T> Copy for Task<'_, T> {}
impl<T> Clone for Task<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Default for Task<'_, T> {
    fn default() -> Self {
        Self {
            group: None,
            id: 0,
            result: PhantomData,
        }
    }
}

impl<T: 'static> Task<'_, T> {
    pub fn join(&self) -> Result<T, String> {
        let result = self.group.ok_or("no scoped worker")?.finish(self.id)?;
        Ok(*result
            .downcast()
            .expect("task type agrees with its registered result"))
    }
}

#[derive(Default)]
pub struct Group<'s> {
    next: Cell<usize>,
    workers: RefCell<BTreeMap<usize, Finish<'s>>>,
}

impl Pending for Group<'_> {
    fn finish(&self, id: usize) -> Result<Box<dyn Any>, String> {
        let finish = self
            .workers
            .borrow_mut()
            .remove(&id)
            .ok_or("scoped worker already joined")?;
        finish()
    }
}

impl<'s> Group<'s> {
    pub fn register<T: 'static>(
        &self,
        finish: impl FnOnce() -> Result<T, String> + 's,
    ) -> Task<'_, T> {
        let id = self.next.get();
        self.next
            .set(id.checked_add(1).expect("exhausted scoped task IDs"));
        self.workers
            .borrow_mut()
            .insert(id, Box::new(|| Ok(Box::new(finish()?) as Box<dyn Any>)));
        Task {
            group: Some(self),
            id,
            result: PhantomData,
        }
    }

    pub fn wait(&self) -> Result<(), String> {
        let mut result = Ok(());
        for (_, finish) in self.workers.take() {
            result = result.and(finish().map(drop));
        }
        result
    }
}

impl Drop for Group<'_> {
    fn drop(&mut self) {
        let _ = self.wait();
    }
}

type Update<T> = Box<dyn FnOnce(T) -> Result<T, String>>;
pub struct Writes<T>(RefCell<Vec<Update<T>>>);
impl<T> Default for Writes<T> {
    fn default() -> Self {
        Self(RefCell::default())
    }
}

impl<T> Writes<T> {
    pub fn push(&self, patch: impl FnOnce(T) -> Result<T, String> + 'static) {
        self.0.borrow_mut().push(Box::new(patch));
    }
    pub fn apply(&self, value: T) -> Result<T, String> {
        self.0
            .borrow_mut()
            .drain(..)
            .try_fold(value, |root, patch| patch(root))
    }
}
