//! Compiled by the session's rustc. Only this process holds live user objects.
use std::any::{Any, type_name};
use std::collections::BTreeMap;

pub mod wire;

/// Called in the same dynamic library as the generated function, so panics
/// never unwind through the C entry point.
pub fn invoke<A: wire::Wire, R: wire::Wire>(
    bytes: &mut Vec<u8>,
    function: impl FnOnce(A) -> R,
) -> u32 {
    let run = || -> std::io::Result<()> {
        let signature = wire::signature::<A, R>();
        let Some(input) = bytes.strip_prefix(signature.as_slice()) else {
            return Err(std::io::Error::other(format!(
                "signature mismatch, expected {} -> {}",
                std::any::type_name::<A>(),
                std::any::type_name::<R>()
            )));
        };
        let args = wire::decode(input)?;
        bytes.clear();
        function(args).encode(bytes)
    };
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(run)) {
        Ok(Ok(())) => wire::OK,
        Ok(Err(e)) => {
            *bytes = e.to_string().into_bytes();
            wire::REJECT
        }
        Err(payload) => {
            let message = payload
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| payload.downcast_ref::<&str>().copied())
                .unwrap_or("non-string panic");
            *bytes = message.as_bytes()[..message.len().min(4096)].to_vec();
            wire::PANIC
        }
    }
}

#[derive(Default)]
pub struct Store {
    values: BTreeMap<u64, (&'static str, Box<dyn Any>)>,
    pub parameters: Vec<u64>,
    pub error: Option<String>,
    pub result: String,
    /// Opaque frontend data, separate from user output and Debug text.
    pub metadata: String,
}

impl Store {
    pub fn check<T: 'static>(&self, id: u64) -> bool {
        self.values.get(&id).is_some_and(|(_, x)| x.is::<T>())
    }

    pub fn take<T: 'static>(&mut self, id: u64) -> T {
        // Only called after all input slots have passed check::<T>.
        *self.values.remove(&id).unwrap().1.downcast::<T>().unwrap()
    }

    pub fn put<T: 'static>(&mut self, id: u64, value: T) {
        assert!(
            self.values
                .insert(id, (type_name::<T>(), Box::new(value)))
                .is_none()
        );
    }

    pub fn display<T: std::fmt::Debug + ?Sized>(&mut self, value: &T) {
        if type_name::<T>() != "()" {
            self.result = format!("{value:?}");
        }
    }

    pub fn types(&self) -> impl Iterator<Item = (u64, &'static str)> + '_ {
        self.values.iter().map(|(&id, (name, _))| (id, *name))
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        while let Some(value) = self.values.pop_last() {
            drop(value);
        }
    }
}
