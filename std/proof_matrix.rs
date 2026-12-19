//! A dense row-major matrix of exact rationals with one positive denominator.
//! Field widths are checked before reading their magnitudes. No arithmetic
//! library is required to send, inspect or relay wide coefficients.
use super::{CandidateReader, MAX_MESSAGE_BYTES};
use std::io;

/// Minimal unsigned magnitude, least significant byte first. Zero has an
/// empty magnitude and a clear sign.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedMagnitude<'a> {
    pub negative: bool,
    pub magnitude: &'a [u8],
}

impl SignedMagnitude<'_> {
    pub fn to_i64(self) -> Option<i64> {
        let mut bytes = [0; 8];
        bytes
            .get_mut(..self.magnitude.len())?
            .copy_from_slice(self.magnitude);
        let n = i128::from(u64::from_le_bytes(bytes));
        i64::try_from(if self.negative { -n } else { n }).ok()
    }
}

/// Validated bytes and a compact index. Slot zero holds the denominator.
#[derive(Debug)]
pub struct ExactMatrix {
    columns: usize,
    offsets: Vec<u32>,
    data: Vec<u8>,
}

fn invalid(why: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, why.into())
}

impl ExactMatrix {
    pub const MAX_ENTRIES: usize = 65_536;
    pub const MAX_INTEGER_BYTES: usize = 512;

    fn count(rows: usize, columns: usize) -> io::Result<usize> {
        if !(1..=Self::MAX_ENTRIES).contains(&columns) {
            return Err(invalid("invalid matrix column count"));
        }
        rows.checked_mul(columns)
            .filter(|&n| n <= Self::MAX_ENTRIES)
            .ok_or_else(|| invalid("matrix exceeds entry limit"))
    }

    /// Space required for the index, in addition to the encoded bytes.
    pub fn index_bytes(rows: usize, columns: usize) -> io::Result<usize> {
        Ok((Self::count(rows, columns)? + 1) * size_of::<u32>())
    }

    fn new(rows: usize, columns: usize, count: usize) -> Self {
        let mut data = Vec::new();
        data.extend_from_slice(&(rows as u32).to_le_bytes());
        data.extend_from_slice(&(columns as u32).to_le_bytes());
        Self {
            columns,
            offsets: Vec::with_capacity(count + 1),
            data,
        }
    }

    fn field_error(&self, slot: usize, why: &str) -> io::Error {
        if slot == 0 {
            invalid(format!("matrix denominator: {why}"))
        } else {
            let i = slot - 1;
            invalid(format!(
                "matrix entry [{}, {}]: {why}",
                i / self.columns,
                i % self.columns
            ))
        }
    }

    fn push(&mut self, value: SignedMagnitude<'_>) -> io::Result<()> {
        let slot = self.offsets.len();
        let n = value.magnitude.len();
        if n > Self::MAX_INTEGER_BYTES {
            return Err(self.field_error(slot, "integer exceeds 4096 bits"));
        }
        if slot == 0 && (value.negative || n == 0) {
            return Err(self.field_error(slot, "expected a positive integer"));
        }
        if (n == 0 && value.negative) || value.magnitude.last() == Some(&0) {
            return Err(self.field_error(slot, "noncanonical integer"));
        }
        if self.data.len() + 2 + n > MAX_MESSAGE_BYTES {
            return Err(self.field_error(slot, "matrix exceeds message limit"));
        }
        self.offsets.push(self.data.len() as u32);
        let width = if value.negative {
            -(n as i16)
        } else {
            n as i16
        };
        self.data.extend_from_slice(&width.to_le_bytes());
        self.data.extend_from_slice(value.magnitude);
        Ok(())
    }

    fn for_entries(columns: usize, len: usize) -> io::Result<Self> {
        if columns == 0 || !len.is_multiple_of(columns) {
            return Err(invalid("expected complete matrix rows"));
        }
        let rows = len / columns;
        let count = Self::count(rows, columns)?;
        Ok(Self::new(rows, columns, count))
    }

    /// Encode exact signed numerators. The common denominator is preserved
    /// even if every fraction could be reduced.
    pub fn from_parts(
        columns: usize,
        denominator: &[u8],
        numerators: &[SignedMagnitude<'_>],
    ) -> io::Result<Self> {
        let mut result = Self::for_entries(columns, numerators.len())?;
        result.push(SignedMagnitude {
            negative: false,
            magnitude: denominator,
        })?;
        for &value in numerators {
            result.push(value)?;
        }
        Ok(result)
    }

    pub fn from_i64(columns: usize, denominator: i64, numerators: &[i64]) -> io::Result<Self> {
        let mut result = Self::for_entries(columns, numerators.len())?;
        for &n in std::iter::once(&denominator).chain(numerators) {
            let magnitude = n.unsigned_abs();
            let len = 8 - (magnitude.leading_zeros() / 8) as usize;
            result.push(SignedMagnitude {
                negative: n < 0,
                magnitude: &magnitude.to_le_bytes()[..len],
            })?;
        }
        Ok(result)
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.data
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.data
    }

    /// Decode an already bounded worker request or a saved payload.
    pub fn from_bytes(data: &[u8]) -> io::Result<Self> {
        if data.len() > MAX_MESSAGE_BYTES {
            return Err(invalid("matrix exceeds message limit"));
        }
        CandidateReader::from_slice(data, |r| Self::read(r, None))
    }

    /// Check the expected shape before allocating an index. The shape comes
    /// from the caller's problem, independently of any worker-supplied data.
    pub fn read(
        reader: &mut CandidateReader<'_>,
        expected: Option<(usize, usize)>,
    ) -> io::Result<Self> {
        if reader.remaining() < 8 {
            return Err(invalid("incomplete matrix dimensions"));
        }
        let mut word = [0; 4];
        reader.read_exact(&mut word)?;
        let rows = u32::from_le_bytes(word) as usize;
        reader.read_exact(&mut word)?;
        let columns = u32::from_le_bytes(word) as usize;
        let count = Self::count(rows, columns)?;
        if let Some((r, c)) = expected
            && (rows, columns) != (r, c)
        {
            return Err(invalid(format!(
                "expected {r}x{c} matrix, received {rows}x{columns}"
            )));
        }
        if reader.remaining() < (count + 1) * 2 + 1 {
            return Err(invalid("matrix dimensions exceed payload"));
        }
        let mut result = Self::new(rows, columns, count);
        let mut buf = [0; Self::MAX_INTEGER_BYTES];
        for slot in 0..=count {
            let mut size = [0; 2];
            reader.read_exact(&mut size)?;
            let width = i16::from_le_bytes(size);
            let len = width.unsigned_abs() as usize;
            if len > buf.len() {
                return Err(result.field_error(slot, "integer exceeds 4096 bits"));
            }
            if slot == 0 && width <= 0 {
                return Err(result.field_error(slot, "expected a positive integer"));
            }
            if len + 2 * (count - slot) > reader.remaining() {
                return Err(result.field_error(slot, "integer exceeds remaining payload"));
            }
            reader.read_exact(&mut buf[..len])?;
            result.push(SignedMagnitude {
                negative: width < 0,
                magnitude: &buf[..len],
            })?;
        }
        if reader.remaining() != 0 {
            return Err(invalid("trailing matrix data"));
        }
        Ok(result)
    }

    pub fn shape(&self) -> (usize, usize) {
        ((self.offsets.len() - 1) / self.columns, self.columns)
    }

    fn field(&self, slot: usize) -> SignedMagnitude<'_> {
        let offset = self.offsets[slot] as usize;
        let data = &self.data[offset..];
        let width = i16::from_le_bytes([data[0], data[1]]);
        SignedMagnitude {
            negative: width < 0,
            magnitude: &data[2..2 + width.unsigned_abs() as usize],
        }
    }

    pub fn denominator(&self) -> &[u8] {
        self.field(0).magnitude
    }

    pub fn numerator(&self, row: usize, column: usize) -> Option<SignedMagnitude<'_>> {
        (row < self.shape().0 && column < self.columns)
            .then(|| self.field(1 + row * self.columns + column))
    }

    /// Return the denominator followed by row-major numerators. Never truncate.
    pub fn scaled_values(&self) -> io::Result<Vec<i64>> {
        (0..self.offsets.len())
            .map(|slot| {
                self.field(slot)
                    .to_i64()
                    .ok_or_else(|| self.field_error(slot, "does not fit i64"))
            })
            .collect()
    }
}
