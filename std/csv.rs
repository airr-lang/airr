//! Streaming UTF-8 records with explicit plain and named row interfaces.
use ::csv::{Reader, ReaderBuilder, StringRecord, Terminator, Writer, WriterBuilder};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{self, Read, Write};
use std::sync::{Arc, Mutex};

type FileId = (u64, u64);
type NamedRow = Vec<(String, String)>;

fn file_id(file: &File) -> Result<FileId, String> {
    crate::file_id(file).map_err(|e| e.to_string())
}

fn dialect(delimiter: &str, quotechar: &str) -> Result<(u8, u8), String> {
    let single = |s: &str| match s.as_bytes() {
        [b] if b.is_ascii() && !matches!(*b, b'\r' | b'\n' | 0) => Ok(*b),
        _ => Err("expected a single ASCII delimiter and quotechar"),
    };
    let (d, q) = (single(delimiter)?, single(quotechar)?);
    if d == q {
        return Err("delimiter and quotechar must differ".into());
    }
    Ok((d, q))
}

fn unique(names: &[String]) -> Result<(), String> {
    let mut keys = HashSet::new();
    if let Some(key) = names.iter().find(|k| !keys.insert(*k)) {
        return Err(format!("duplicate CSV column {key:?}"));
    }
    Ok(())
}

#[derive(Clone)]
pub struct Input {
    reader: Arc<Mutex<Reader<Box<dyn Read + Send>>>>,
    fields: Arc<[String]>,
    file: Option<FileId>,
}

impl std::fmt::Debug for Input {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<csv reader>")
    }
}

pub fn input(
    path: &str,
    text: &str,
    delimiter: &str,
    quotechar: &str,
    named: bool,
    fieldnames: &[String],
) -> Result<Input, String> {
    let (d, q) = dialect(delimiter, quotechar)?;
    let (source, file): (Box<dyn Read + Send>, _) = if path.is_empty() {
        (Box::new(io::Cursor::new(text.as_bytes().to_vec())), None)
    } else {
        if !text.is_empty() {
            return Err("specify either a CSV path or text".into());
        }
        let source = File::open(path).map_err(|e| format!("{path}: {e}"))?;
        let id = file_id(&source)?;
        (Box::new(source), Some(id))
    };
    let header = named && fieldnames.is_empty();
    let mut reader = ReaderBuilder::new()
        .delimiter(d)
        .quote(q)
        .flexible(true)
        .has_headers(header)
        .from_reader(source);
    let fields = if header {
        reader
            .headers()
            .map_err(|e| e.to_string())?
            .iter()
            .map(str::to_owned)
            .collect()
    } else {
        fieldnames.to_vec()
    };
    unique(&fields)?;
    Ok(Input {
        reader: Arc::new(Mutex::new(reader)),
        fields: fields.into(),
        file,
    })
}

impl Input {
    pub fn names(&self) -> Vec<String> {
        self.fields.to_vec()
    }

    fn next_record(&self, row: &mut StringRecord) -> Result<bool, String> {
        self.reader
            .lock()
            .map_err(|_| "CSV reader lock failed")?
            .read_record(row)
            .map_err(|e| e.to_string())
    }

    pub fn record(&self) -> Result<Option<Vec<String>>, String> {
        let mut row = StringRecord::new();
        Ok(self
            .next_record(&mut row)?
            .then(|| row.iter().map(str::to_owned).collect()))
    }

    fn check_width(&self, row: &StringRecord) -> Result<(), String> {
        if row.len() != self.fields.len() {
            let line = row.position().map_or(0, |p| p.line());
            return Err(format!(
                "CSV line {line}: expected {} fields, got {}",
                self.fields.len(),
                row.len()
            ));
        }
        Ok(())
    }

    pub fn named(&self) -> Result<Option<NamedRow>, String> {
        let mut row = StringRecord::new();
        if !self.next_record(&mut row)? {
            return Ok(None);
        }
        self.check_width(&row)?;
        Ok(Some(
            self.fields
                .iter()
                .cloned()
                .zip(row.iter().map(str::to_owned))
                .collect(),
        ))
    }
}

enum Sink {
    Memory(Vec<u8>),
    File(File),
}
impl Write for Sink {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        match self {
            Self::Memory(buf) => buf.write(data),
            Self::File(file) => file.write(data),
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self {
            Self::Memory(buf) => buf.flush(),
            Self::File(file) => file.flush(),
        }
    }
}

#[derive(Clone)]
pub struct Output {
    writer: Arc<Mutex<Writer<Sink>>>,
    fields: Arc<[String]>,
    file: Option<FileId>,
}

impl std::fmt::Debug for Output {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<csv writer>")
    }
}

pub fn output(
    path: &str,
    delimiter: &str,
    quotechar: &str,
    lineterminator: &str,
    named: bool,
    fieldnames: &[String],
) -> Result<Output, String> {
    let (d, q) = dialect(delimiter, quotechar)?;
    let end = match lineterminator {
        "\r\n" => Terminator::CRLF,
        "\n" => Terminator::Any(b'\n'),
        _ => return Err("expected LF or CRLF as the CSV line terminator".into()),
    };
    if named && fieldnames.is_empty() {
        return Err("DictWriter requires at least one field name".into());
    }
    unique(fieldnames)?;
    let (sink, file) = if path.is_empty() {
        (Sink::Memory(Vec::new()), None)
    } else {
        let file = File::create(path).map_err(|e| format!("{path}: {e}"))?;
        let id = file_id(&file)?;
        (Sink::File(file), Some(id))
    };
    let writer = WriterBuilder::new()
        .delimiter(d)
        .quote(q)
        .terminator(end)
        .flexible(true)
        .from_writer(sink);
    Ok(Output {
        writer: Arc::new(Mutex::new(writer)),
        fields: fieldnames.into(),
        file,
    })
}

impl Output {
    fn write(
        &self,
        action: impl FnOnce(&mut Writer<Sink>) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut writer = self.writer.lock().map_err(|_| "CSV writer lock failed")?;
        let result = action(&mut writer);
        writer.flush().map_err(|e| e.to_string())?;
        result
    }

    pub fn text(&self) -> Result<String, String> {
        let writer = self.writer.lock().map_err(|_| "CSV writer lock failed")?;
        match writer.get_ref() {
            Sink::Memory(buf) => String::from_utf8(buf.clone()).map_err(|e| e.to_string()),
            Sink::File(_) => Err("getvalue requires an in-memory CSV writer".into()),
        }
    }

    pub fn record(&self, row: &[String]) -> Result<(), String> {
        self.write(|w| w.write_record(row).map_err(|e| e.to_string()))
    }

    pub fn header(&self) -> Result<(), String> {
        self.record(&self.fields)
    }

    fn order<'a>(
        &self,
        keys: impl Iterator<Item = &'a String>,
    ) -> Result<Vec<Option<usize>>, String> {
        let mut indexes = HashMap::new();
        for (i, key) in keys.enumerate() {
            if indexes.insert(key, i).is_some() {
                return Err(format!("duplicate CSV column {key:?}"));
            }
        }
        let order = self
            .fields
            .iter()
            .map(|name| indexes.remove(name))
            .collect();
        if let Some(extra) = indexes.keys().next() {
            return Err(format!("unknown CSV column {extra:?}"));
        }
        Ok(order)
    }

    pub fn named(&self, row: &[(String, String)]) -> Result<(), String> {
        let order = self.order(row.iter().map(|(key, _)| key))?;
        self.write(|w| {
            w.write_record(
                order
                    .iter()
                    .map(|idx| idx.map_or("", |i| row[i].1.as_str())),
            )
            .map_err(|e| e.to_string())
        })
    }

    pub fn copy_rows(&self, input: &Input) -> Result<(), String> {
        if self.file.is_some() && self.file == input.file {
            return Err("cannot stream CSV rows into the source file".into());
        }
        let order = self.order(input.fields.iter())?;
        let mut row = StringRecord::new();
        self.write(|w| {
            while input.next_record(&mut row)? {
                if self.fields.is_empty() {
                    w.write_record(&row)
                } else {
                    input.check_width(&row)?;
                    w.write_record(order.iter().map(|index| index.map_or("", |i| &row[i])))
                }
                .map_err(|e| e.to_string())?;
            }
            Ok(())
        })
    }
}
