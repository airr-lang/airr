//! Borrowed display adapters for AirR cells. Explicit print calls are unchanged.
use std::fmt::{self, Debug};

/// Like std.python's Enumerate, advance the signed index with wrapping_add.
/// A named type lets the worker retain the lazy zip across compiled cells.
#[derive(Clone)]
pub struct Indices(pub i64);

impl Iterator for Indices {
    type Item = i64;

    fn next(&mut self) -> Option<i64> {
        let current = self.0;
        self.0 = current.wrapping_add(1);
        Some(current)
    }
}

pub struct Text<'a>(pub &'a str);

impl Debug for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

pub struct Vector<'a, T>(pub &'a [T]);

impl<T: Debug> Debug for Vector<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = self.0.len();
        if n <= 20 {
            return self.0.fmt(f);
        }
        f.debug_list()
            .entries(&self.0[..5])
            .entry(&Text("..."))
            .entries(&self.0[n - 5..])
            .finish()?;
        write!(f, " (len={n}, {} omitted)", n - 10)
    }
}

/// Read only the ends of the slice, including for a zero-row schema request.
pub fn table_rows<T>(values: &[T], limit: usize) -> impl Iterator<Item = &T> {
    let n = values.len().min(limit);
    values[..n.div_ceil(2)]
        .iter()
        .chain(&values[values.len() - n / 2..])
}

/// Only the anonymous expression result needs cell contents. Named bindings
/// contribute their shape and a bounded list of names for later completions.
#[cfg(feature = "json")]
pub fn table<'a>(
    metadata: &mut String,
    binding: &str,
    limit: usize,
    (height, columns): (
        usize,
        impl ExactSizeIterator<Item = (&'a str, String, Vec<Option<String>>)> + DoubleEndedIterator,
    ),
) {
    let width = columns.len();
    let tail = if binding.is_empty() && width > limit {
        limit / 2
    } else {
        0
    };
    let mut columns = columns.map(|(name, dtype, values)| {
        let name: String = name.chars().take(129).collect();
        (name, dtype, values)
    });
    let mut sample: Vec<_> = columns.by_ref().take(limit - tail).collect();
    if tail > 0 {
        sample.extend(columns.rev().take(tail));
        sample[limit - tail..].reverse();
    }
    let entry = (binding, height, width, sample);
    metadata.push_str(&serde_json::to_string(&entry).unwrap());
    metadata.push('\n');
}

// A cell can retain different concrete iterator pipelines under one Rust type.
// Cloning copies the current position, as required by AirR's by-value adapters.
trait CloneIterator<T>: Iterator<Item = T> {
    fn snapshot(&self) -> Box<dyn CloneIterator<T>>;
}
impl<T, I: Iterator<Item = T> + Clone + 'static> CloneIterator<T> for I {
    fn snapshot(&self) -> Box<dyn CloneIterator<T>> {
        Box::new(self.clone())
    }
}
pub struct Iter<T>(Box<dyn CloneIterator<T>>);
impl<T> Clone for Iter<T> {
    fn clone(&self) -> Self {
        Self(self.0.snapshot())
    }
}
impl<T> Iterator for Iter<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        self.0.next()
    }
}
impl<T: 'static> Iter<T> {
    pub fn new(source: impl Iterator<Item = T> + Clone + 'static) -> Self {
        Self(Box::new(source))
    }
    pub fn islice(self, start: i64, stop: i64, step: i64) -> Result<Self, String> {
        if start < 0 || stop < 0 || step <= 0 {
            return Err("islice needs nonnegative bounds and a positive step".into());
        }
        Ok(Self::new(
            self.take(stop as usize)
                .skip(start as usize)
                .step_by(step as usize),
        ))
    }
    pub fn batched(mut self, n: i64) -> Result<Iter<Vec<T>>, String> {
        if n <= 0 {
            return Err("batch size must be positive".into());
        }
        Ok(Iter::new(std::iter::from_fn(move || {
            let group: Vec<_> = self.by_ref().take(n as usize).collect();
            (!group.is_empty()).then_some(group)
        })))
    }
    pub fn pairwise(mut self) -> Iter<(T, T)>
    where
        T: Clone,
    {
        let mut previous = None;
        Iter::new(std::iter::from_fn(move || {
            let a = previous.take().or_else(|| self.next())?;
            let b = self.next()?;
            previous = Some(b.clone());
            Some((a, b))
        }))
    }
}

/// Adapt range without collecting it or borrowing a previous cell.
pub fn range(start: i64, stop: i64, step: i64) -> impl Iterator<Item = i64> + Clone {
    std::iter::successors(Some(start), move |x| x.checked_add(step))
        .take_while(move |&x| (step > 0 && x < stop) || (step < 0 && x > stop))
}
