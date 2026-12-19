//! Ordered rows of integral polynomials. A repeated variable denotes a power.
//! The caller fixes the variable order and the meaning of each row.
use super::CandidateReader;
use std::{collections::BTreeMap, io};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SparsePolynomials {
    pub variables: u32,
    pub rows: Vec<BTreeMap<Vec<u32>, i64>>,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

#[derive(Default)]
struct Counts {
    terms: usize,
    factors: usize,
}

impl Counts {
    fn row(&mut self, n: usize, row: usize) -> io::Result<()> {
        if n > SparsePolynomials::MAX_TERMS - self.terms {
            return Err(invalid(format!("polynomial row {row} exceeds term limit")));
        }
        self.terms += n;
        Ok(())
    }

    fn term(&mut self, n: usize, row: usize, i: usize) -> io::Result<()> {
        if n > SparsePolynomials::MAX_DEGREE || n > SparsePolynomials::MAX_FACTORS - self.factors {
            return Err(invalid(format!(
                "polynomial row {row} term {i} exceeds degree or factor limit"
            )));
        }
        self.factors += n;
        Ok(())
    }
}

impl SparsePolynomials {
    pub const MAX_ROWS: usize = 1024;
    pub const MAX_VARIABLES: u32 = 65_536;
    pub const MAX_TERMS: usize = 16_384;
    pub const MAX_DEGREE: usize = 64;
    pub const MAX_FACTORS: usize = 65_536;

    fn shape(variables: u32, rows: usize) -> io::Result<()> {
        if variables > Self::MAX_VARIABLES || !(1..=Self::MAX_ROWS).contains(&rows) {
            return Err(invalid("invalid sparse polynomial dimensions"));
        }
        Ok(())
    }

    fn check(
        variables: u32,
        row: usize,
        i: usize,
        factors: &[u32],
        coefficient: i64,
    ) -> io::Result<()> {
        if coefficient == 0
            || !factors.is_sorted()
            || factors.last().is_some_and(|&x| x >= variables)
        {
            return Err(invalid(format!(
                "invalid coefficient or variable in polynomial row {row} term {i}"
            )));
        }
        Ok(())
    }

    /// The term and factor caps together bound the full encoding below 1 MiB.
    pub fn to_bytes(&self) -> io::Result<Vec<u8>> {
        Self::shape(self.variables, self.rows.len())?;
        let mut out = self.variables.to_le_bytes().to_vec();
        out.extend((self.rows.len() as u32).to_le_bytes());
        let mut counts = Counts::default();
        for (r, row) in self.rows.iter().enumerate() {
            counts.row(row.len(), r)?;
            out.extend((row.len() as u32).to_le_bytes());
            for (i, (xs, &c)) in row.iter().enumerate() {
                counts.term(xs.len(), r, i)?;
                Self::check(self.variables, r, i, xs, c)?;
                out.extend(c.to_le_bytes());
                out.extend((xs.len() as u32).to_le_bytes());
                for x in xs {
                    out.extend(x.to_le_bytes());
                }
            }
        }
        Ok(out)
    }

    pub fn from_bytes(data: &[u8]) -> io::Result<Self> {
        CandidateReader::from_slice(data, Self::read)
    }

    pub fn read(reader: &mut CandidateReader<'_>) -> io::Result<Self> {
        let variables = reader.word()?;
        let n = reader.word()? as usize;
        Self::shape(variables, n)?;
        let mut rows = Vec::new();
        let mut counts = Counts::default();
        for r in 0..n {
            let terms = reader.word()? as usize;
            counts.row(terms, r)?;
            if terms * 12 > reader.remaining() {
                return Err(invalid(format!("truncated polynomial row {r}")));
            }
            let mut row = BTreeMap::new();
            for i in 0..terms {
                let mut value = [0; 8];
                reader.read_exact(&mut value)?;
                let coefficient = i64::from_le_bytes(value);
                let degree = reader.word()? as usize;
                counts.term(degree, r, i)?;
                if degree * 4 > reader.remaining() {
                    return Err(invalid(format!("truncated polynomial row {r} term {i}")));
                }
                let xs = (0..degree)
                    .map(|_| reader.word())
                    .collect::<io::Result<Vec<_>>>()?;
                Self::check(variables, r, i, &xs, coefficient)?;
                if row.last_key_value().is_some_and(|(prev, _)| prev >= &xs) {
                    return Err(invalid(format!(
                        "unordered or duplicate monomial in polynomial row {r} term {i}"
                    )));
                }
                row.insert(xs, coefficient);
            }
            rows.push(row);
        }
        Ok(Self { variables, rows })
    }
}
