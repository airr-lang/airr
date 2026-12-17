use std::path::PathBuf;

#[derive(Clone)]
pub(crate) struct Document {
    #[cfg(feature = "lsp")]
    pub version: i64,
    pub path: PathBuf,
    pub text: String,
    starts: Vec<usize>,
    pub key: u64,
}

impl Document {
    pub fn new(path: PathBuf, text: String, _version: i64, key: u64) -> Self {
        let mut starts = vec![0];
        for (i, c) in text.bytes().enumerate() {
            if c == b'\n' || c == b'\r' && text.as_bytes().get(i + 1) != Some(&b'\n') {
                starts.push(i + 1);
            }
        }
        Self {
            #[cfg(feature = "lsp")]
            version: _version,
            path,
            text,
            starts,
            key,
        }
    }

    pub fn coordinate(&self, byte: usize) -> (usize, usize) {
        let row = self.starts.partition_point(|&start| start <= byte) - 1;
        (
            row,
            self.text[self.starts[row]..byte].encode_utf16().count(),
        )
    }

    pub fn byte_at(&self, line: usize, mut col: usize) -> Option<usize> {
        let Some(&start) = self.starts.get(line) else {
            return Some(self.text.len());
        };
        let end = self
            .starts
            .get(line + 1)
            .copied()
            .unwrap_or(self.text.len());
        let line = self.text[start..end].trim_end_matches(['\r', '\n']);
        for (offset, c) in line.char_indices() {
            if col < c.len_utf16() {
                return Some(start + offset);
            }
            col -= c.len_utf16();
        }
        Some(start + line.len())
    }

    #[cfg(feature = "query")]
    pub fn source_position(&self, byte: usize) -> (usize, usize) {
        let row = self.starts.partition_point(|&start| start <= byte) - 1;
        (
            row + 1,
            self.text[self.starts[row]..byte].chars().count() + 1,
        )
    }
    #[cfg(feature = "query")]
    pub fn source_byte(&self, line: usize, column: usize) -> Option<usize> {
        let row = line.checked_sub(1)?;
        let start = *self.starts.get(row)?;
        let end = self.starts.get(row + 1).copied().unwrap_or(self.text.len());
        let text = self.text[start..end].trim_end_matches(['\r', '\n']);
        text.char_indices()
            .map(|(i, _)| start + i)
            .chain([start + text.len()])
            .nth(column.checked_sub(1)?)
    }
}
