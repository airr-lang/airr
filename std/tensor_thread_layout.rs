//! A thread/value layout maps a (lane, slot) pair into a logical tile.
//! It is deliberately distinct from a layout over bytes in a tensor.
use super::{Access, Error, Layout};

#[derive(Clone, Debug, Default)]
pub struct ThreadLayout {
    threads: Layout,
    values: Layout,
    size: usize,
}

impl ThreadLayout {
    pub fn new(threads: &Layout, values: &Layout) -> Result<Self, Error> {
        if threads.shape().is_empty() || threads.shape().len() != values.shape().len() {
            return Err(Error::Shape(
                "make_tv requires matching nonzero ranks".into(),
            ));
        }
        for layout in [threads, values] {
            // Invert the layout by dividing by each axis stride. Coverage
            // and injectivity together rule out holes and broadcasts.
            if layout.byte_offset() != 0
                || layout.numel() == 0
                || layout.cosize()? != layout.numel() as i64
            {
                return Err(Error::Shape(
                    "make_tv requires dense layouts starting at zero".into(),
                ));
            }
            layout.validate::<u8>(layout.numel(), Access::Write)?;
        }
        let size = (threads.numel() as i64)
            .checked_mul(values.numel() as i64)
            .ok_or(Error::Overflow("thread/value tile size"))?;
        Ok(Self {
            threads: threads.clone(),
            values: values.clone(),
            size: size as usize,
        })
    }

    pub fn numel(&self) -> usize {
        self.size
    }

    pub fn offset(&self, pair: &[i64]) -> Result<i64, Error> {
        let &[lane, slot] = pair else {
            return Err(Error::Shape("expected a (lane, value) pair".into()));
        };
        if !(0..self.threads.numel() as i64).contains(&lane)
            || !(0..self.values.numel() as i64).contains(&slot)
        {
            return Err(Error::Shape(format!(
                "thread/value index ({lane}, {slot}) outside layout"
            )));
        }
        let digit = |layout: &Layout, axis: usize, index: i64| {
            let n = layout.shape()[axis];
            if n == 1 {
                0
            } else {
                (index / layout.strides()[axis]) % n
            }
        };
        // CuTe numbers the first axis fastest. All intermediate products
        // are bounded by the checked tile size. The view's actual storage
        // strides are applied separately after clipping to the live domain.
        let mut offset = 0;
        for axis in (0..self.threads.shape().len()).rev() {
            offset = offset * self.threads.shape()[axis] + digit(&self.threads, axis, lane);
            offset = offset * self.values.shape()[axis] + digit(&self.values, axis, slot);
        }
        Ok(offset)
    }
}
