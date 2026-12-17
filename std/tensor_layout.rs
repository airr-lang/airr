//! Element strides and logical coordinates, byte offsets and storage bounds.
//! Construction checks the entire reachable interval before any access.
use super::{Element, Error};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    shape: Vec<i64>,
    strides: Vec<i64>,
    numel: usize,
    byte_offset: usize,
}

impl Layout {
    pub(super) fn dense<T: Element>(shape: &[i64]) -> Result<Self, Error> {
        let mut strides = vec![1; shape.len()];
        let mut product = 1i64;
        for axis in (0..shape.len()).rev() {
            let n = shape[axis];
            if n < 0 {
                return Err(Error::Shape(format!("axis {axis} has negative length {n}")));
            }
            strides[axis] = product;
            product = product
                .checked_mul(n)
                .ok_or(Error::Overflow("shape product"))?;
        }
        let numel = product as usize;
        if numel > isize::MAX as usize / size_of::<T>() {
            return Err(Error::Overflow("tensor byte size"));
        }
        Ok(Self {
            shape: shape.to_vec(),
            strides,
            numel,
            byte_offset: 0,
        })
    }

    pub fn shape(&self) -> &[i64] {
        &self.shape
    }
    pub fn strides(&self) -> &[i64] {
        &self.strides
    }
    pub fn numel(&self) -> usize {
        self.numel
    }
    pub fn byte_offset(&self) -> usize {
        self.byte_offset
    }

    /// The logical domain is the Cartesian product of the half-open axes.
    /// For an empty domain there is no last element, even at capacity.
    pub fn byte_range<T: Element>(&self) -> Result<std::ops::Range<usize>, Error> {
        let start = self.byte_offset;
        if self.numel == 0 {
            return Ok(start..start);
        }
        let mut span = 1usize;
        for (&n, &step) in self.shape.iter().zip(&self.strides) {
            span = (n as usize - 1)
                .checked_mul(step as usize)
                .and_then(|delta| span.checked_add(delta))
                .ok_or(Error::Overflow("layout span"))?;
        }
        let end = span
            .checked_mul(size_of::<T>())
            .and_then(|bytes| start.checked_add(bytes))
            .ok_or(Error::Overflow("view byte range"))?;
        Ok(start..end)
    }

    pub fn validate<T: Element>(
        &self,
        capacity: usize,
        access: Access,
    ) -> Result<(), Error> {
        if !self.byte_offset.is_multiple_of(size_of::<T>()) {
            return Err(Error::Shape(format!(
                "unaligned byte offset {}",
                self.byte_offset
            )));
        }
        let range = self.byte_range::<T>()?;
        if range.end > capacity {
            return Err(Error::Shape(format!(
                "byte range {range:?} exceeds storage of {capacity} bytes"
            )));
        }
        if access == Access::Write && self.numel > 1 {
            // Sufficient injectivity test for contiguous, transposed and padded
            // layouts. Each outer step must clear the full inner span.
            let mut axes: Vec<_> = self
                .strides
                .iter()
                .zip(&self.shape)
                .filter(|&(_, &n)| n > 1)
                .collect();
            axes.sort_unstable();
            let mut span = 1;
            for (&step, &n) in axes {
                if (step as usize) < span {
                    return Err(Error::Shape(
                        "overlapping or broadcast view is read-only".into(),
                    ));
                }
                // The checked byte range above bounds this partial sum.
                span += (n as usize - 1) * step as usize;
            }
        }
        Ok(())
    }

    pub fn strided<T: Element>(
        shape: &[i64],
        strides: &[i64],
        byte_offset: usize,
    ) -> Result<Self, Error> {
        if shape.len() != strides.len() || strides.iter().any(|&s| s < 0) {
            return Err(Error::Shape(format!(
                "invalid strides {strides:?} for shape {shape:?}"
            )));
        }
        let mut layout = Self::dense::<T>(shape)?;
        layout.strides.copy_from_slice(strides);
        layout.byte_offset = byte_offset;
        Ok(layout)
    }

    // Only called on bound, validated layouts. A flat index enumerates the
    // valid domain in logical order even when a physical stride is zero.
    pub(super) fn index<T: Element>(&self, mut flat: usize) -> Option<usize> {
        if flat >= self.numel {
            return None;
        }
        let mut index = self.byte_offset / size_of::<T>();
        for (&n, &step) in self.shape.iter().zip(&self.strides).rev() {
            index += (flat % n as usize) * step as usize;
            flat /= n as usize;
        }
        Some(index)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    Read,
    Write,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Device {
    Cpu,
    Cuda(u32),
}

/// A binding borrows the actual allocation. It cannot outlive or resize it.
/// Device bindings can add their context and completion event at this layer.
enum Storage<'a, T> {
    Read(&'a [T]),
    Write(&'a mut [T]),
}

pub struct TensorView<'a, T> {
    storage: Storage<'a, T>,
    layout: Layout,
}

impl<'a, T: Element> TensorView<'a, T> {
    pub fn read(data: &'a [T], layout: Layout) -> Result<Self, Error> {
        layout.validate::<T>(size_of_val(data), Access::Read)?;
        Ok(Self {
            storage: Storage::Read(data),
            layout,
        })
    }

    pub fn write(data: &'a mut [T], layout: Layout) -> Result<Self, Error> {
        layout.validate::<T>(size_of_val(data), Access::Write)?;
        Ok(Self {
            storage: Storage::Write(data),
            layout,
        })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }
    pub fn device(&self) -> Device {
        Device::Cpu
    }
    pub fn access(&self) -> Access {
        match self.storage {
            Storage::Read(_) => Access::Read,
            Storage::Write(_) => Access::Write,
        }
    }

    pub(super) fn data(&self) -> &[T] {
        match &self.storage {
            Storage::Read(data) => data,
            Storage::Write(data) => data,
        }
    }

    pub fn capacity_bytes(&self) -> usize {
        size_of_val(self.data())
    }

    /// Translate a child origin once, retaining the original storage. The
    /// returned shape is the valid intersection, excluding padded lanes.
    fn tile_layout(&self, origin: &[i64], shape: &[i64]) -> Result<Layout, Error> {
        let parent = &self.layout;
        if origin.len() != parent.shape.len() || shape.len() != origin.len() {
            return Err(Error::Shape("tile rank mismatch".into()));
        }
        let mut valid = Vec::with_capacity(shape.len());
        for ((&start, &n), &bound) in origin.iter().zip(shape).zip(&parent.shape) {
            if start < 0 || n < 0 {
                return Err(Error::Shape("negative tile origin or size".into()));
            }
            valid.push(n.min((bound - start).max(0)));
        }
        let mut offset = parent.byte_offset;
        if !valid.contains(&0) {
            for (&start, &stride) in origin.iter().zip(&parent.strides) {
                offset = (start as usize)
                    .checked_mul(stride as usize)
                    .and_then(|n| n.checked_mul(size_of::<T>()))
                    .and_then(|bytes| offset.checked_add(bytes))
                    .ok_or(Error::Overflow("tile offset"))?;
            }
        }
        Layout::strided::<T>(&valid, &parent.strides, offset)
    }

    pub fn tile(&self, origin: &[i64], shape: &[i64]) -> Result<TensorView<'_, T>, Error> {
        TensorView::read(self.data(), self.tile_layout(origin, shape)?)
    }

    /// Reborrow the parent exclusively. A read-only binding stays read-only
    /// even when the selected subdomain would have disjoint addresses.
    pub fn tile_mut(&mut self, origin: &[i64], shape: &[i64]) -> Result<TensorView<'_, T>, Error> {
        let layout = self.tile_layout(origin, shape)?;
        let Storage::Write(data) = &mut self.storage else {
            return Err(Error::Shape(
                "cannot write through a read-only tensor view".into(),
            ));
        };
        TensorView::write(data, layout)
    }

    pub fn get(&self, flat: usize) -> Option<T> {
        self.data().get(self.layout.index::<T>(flat)?).copied()
    }

    pub fn get_mut(&mut self, flat: usize) -> Option<&mut T> {
        let Storage::Write(data) = &mut self.storage else {
            return None;
        };
        data.get_mut(self.layout.index::<T>(flat)?)
    }
}
