//! Typed arguments from AirR. Keep file access out of query construction.
use crate::{Frame, column_type, frame, message};
use polars::prelude::*;
use polars_io::prelude::{
    CommentPrefix, CsvEncoding, CsvReadOptions, CsvWriter, CsvWriterOptions, NullValues,
    QuoteStyle, SerReader, SerWriter,
};
use std::collections::HashSet;
use std::fs::File;
use std::sync::Arc;

#[derive(Clone)]
enum Value {
    Text(String),
    Flag(bool),
    Number(i64),
    Names(Vec<String>),
    Indices(Vec<i64>),
    Fields(Vec<(String, String)>),
}

#[derive(Clone)]
pub struct Options {
    path: String,
    args: Vec<(String, Value)>,
}

pub fn options(path: String) -> Options {
    Options {
        path,
        args: Vec::new(),
    }
}

pub fn text(opts: &mut Options, key: String, value: String) {
    opts.args.push((key, Value::Text(value)));
}
pub fn flag(opts: &mut Options, key: String, value: bool) {
    opts.args.push((key, Value::Flag(value)));
}
pub fn number(opts: &mut Options, key: String, value: i64) {
    opts.args.push((key, Value::Number(value)));
}
pub fn strings(opts: &mut Options, key: String, value: Vec<String>) {
    opts.args.push((key, Value::Names(value)));
}
pub fn indices(opts: &mut Options, key: String, value: Vec<i64>) {
    opts.args.push((key, Value::Indices(value)));
}
pub fn fields(opts: &mut Options, key: String, names: Vec<String>, values: Vec<String>) {
    opts.args
        .push((key, Value::Fields(names.into_iter().zip(values).collect())));
}

fn byte(name: &str, s: &str) -> Result<u8, String> {
    match s.as_bytes() {
        &[b] if !matches!(b, b'\r' | b'\n' | 0) => Ok(b),
        _ => Err(format!(
            "{name} must be a single byte other than CR, LF or NUL"
        )),
    }
}

fn size(name: &str, n: i64) -> Result<usize, String> {
    IdxSize::try_from(n)
        .map(|n| n as usize)
        .map_err(|_| format!("{name} must be in 0..={}", IdxSize::MAX))
}

fn names(key: &str, values: &[String]) -> Result<Vec<PlSmallStr>, String> {
    let mut used = HashSet::new();
    if values.is_empty() || values.iter().any(|v| v.is_empty() || !used.insert(v)) {
        return Err(format!("{key} requires nonempty, unique column names"));
    }
    Ok(values.iter().map(|s| s.as_str().into()).collect())
}

fn decimal_comma(s: &str) -> Result<bool, String> {
    match s {
        "." => Ok(false),
        "," => Ok(true),
        _ => Err("decimal must be '.' or ','".into()),
    }
}

fn validate(separator: u8, quote: Option<u8>, decimal_comma: bool) -> Result<(), String> {
    if quote == Some(separator) {
        return Err("separator and quote must be different".into());
    }
    if decimal_comma && separator == b',' {
        return Err("decimal comma requires a different separator".into());
    }
    Ok(())
}

#[derive(Default)]
struct Read {
    options: CsvReadOptions,
    rename: Option<Vec<PlSmallStr>>,
    columns: Option<Vec<PlSmallStr>>,
    positions: Option<Vec<usize>>,
    index: Option<String>,
}

impl Options {
    fn local(&self) -> Result<(), String> {
        if self.path.is_empty() || self.path.contains("://") {
            return Err("expected a local CSV file path".into());
        }
        Ok(())
    }

    fn reader(&self) -> Result<Read, String> {
        self.local()?;
        let mut read = Read::default();
        let opts = &mut read.options;
        let parse = Arc::make_mut(&mut opts.parse_options);
        for (key, value) in &self.args {
            use Value::*;
            match (key.as_str(), value) {
                ("header", Flag(b)) => opts.has_header = *b,
                ("separator", Text(s)) => parse.separator = byte(key, s)?,
                ("quote", Text(s)) if s.is_empty() => parse.quote_char = None,
                ("quote", Text(s)) => parse.quote_char = Some(byte(key, s)?),
                ("comment", Text(s)) if !s.is_empty() => {
                    parse.comment_prefix = Some(CommentPrefix::new_from_str(s))
                }
                ("decimal", Text(s)) => parse.decimal_comma = decimal_comma(s)?,
                ("encoding", Text(s)) => {
                    parse.encoding = match s.as_str() {
                        "utf8" => CsvEncoding::Utf8,
                        "utf8-lossy" => CsvEncoding::LossyUtf8,
                        _ => return Err("encoding must be utf8 or utf8-lossy".into()),
                    }
                }
                ("skip_rows", Number(n)) => opts.skip_rows = size(key, *n)?,
                ("skip_lines", Number(n)) => opts.skip_lines = size(key, *n)?,
                ("skip_after_header", Number(n)) => opts.skip_rows_after_header = size(key, *n)?,
                ("n_rows", Number(n)) => opts.n_rows = Some(size(key, *n)?),
                ("infer_rows", Number(-1)) => opts.infer_schema_length = None,
                ("infer_rows", Number(n)) => opts.infer_schema_length = Some(size(key, *n)?),
                ("ignore_errors", Flag(b)) => opts.ignore_errors = *b,
                ("truncate_ragged", Flag(b)) => parse.truncate_ragged_lines = *b,
                ("row_index", Text(s)) if !s.is_empty() => read.index = Some(s.clone()),
                ("names", Names(v)) => read.rename = Some(names(key, v)?),
                ("columns", Names(v)) => read.columns = Some(names(key, v)?),
                ("columns", Indices(v)) if !v.is_empty() => {
                    let mut seen = HashSet::new();
                    if v.iter().any(|i| !seen.insert(i)) {
                        return Err("columns requires distinct positions".into());
                    }
                    read.positions =
                        Some(v.iter().map(|&i| size(key, i)).collect::<Result<_, _>>()?);
                }
                ("types", Names(v)) if !v.is_empty() => {
                    let types = v
                        .iter()
                        .map(|s| column_type(s))
                        .collect::<Result<Vec<_>, _>>()?;
                    opts.dtype_overwrite = Some(Arc::new(types));
                }
                ("types", Fields(v)) if !v.is_empty() => {
                    let schema = v
                        .iter()
                        .map(|(name, ty)| Ok((name.as_str().into(), column_type(ty)?)))
                        .collect::<Result<Schema, String>>()?;
                    opts.schema_overwrite = Some(Arc::new(schema));
                }
                ("na", Text(s)) => {
                    parse.null_values = Some(NullValues::AllColumnsSingle(s.as_str().into()))
                }
                ("na", Names(v)) => {
                    parse.null_values = Some(NullValues::AllColumns(
                        v.iter().map(|s| s.as_str().into()).collect(),
                    ))
                }
                ("na", Fields(v)) if !v.is_empty() => {
                    parse.null_values = Some(NullValues::Named(
                        v.iter()
                            .map(|(k, s)| (k.as_str().into(), s.as_str().into()))
                            .collect(),
                    ))
                }
                _ => {
                    return Err(format!(
                        "unknown CSV read option or invalid value for {key}"
                    ));
                }
            }
        }
        validate(parse.separator, parse.quote_char, parse.decimal_comma)?;
        if opts.skip_lines != 0 && opts.skip_rows != 0 {
            return Err("skip_lines and skip_rows cannot be combined".into());
        }
        Ok(read)
    }

    fn writer(&self) -> Result<CsvWriterOptions, String> {
        self.local()?;
        let mut opts = CsvWriterOptions::default();
        let out = Arc::make_mut(&mut opts.serialize_options);
        for (key, value) in &self.args {
            use Value::*;
            match (key.as_str(), value) {
                ("header", Flag(b)) => opts.include_header = *b,
                ("bom", Flag(b)) => opts.include_bom = *b,
                ("separator", Text(s)) => out.separator = byte(key, s)?,
                ("quote", Text(s)) => out.quote_char = byte(key, s)?,
                ("quote_style", Text(s)) => {
                    out.quote_style = match s.as_str() {
                        "necessary" => QuoteStyle::Necessary,
                        "always" => QuoteStyle::Always,
                        "non_numeric" => QuoteStyle::NonNumeric,
                        "never" => QuoteStyle::Never,
                        _ => return Err(format!("unknown quote_style {s}")),
                    }
                }
                ("na", Text(s)) => out.null = s.as_str().into(),
                ("newline", Text(s)) if matches!(s.as_str(), "\n" | "\r\n") => {
                    out.line_terminator = s.as_str().into()
                }
                ("decimal", Text(s)) => out.decimal_comma = decimal_comma(s)?,
                ("precision", Number(n)) => {
                    // Rust's float formatter represents a dynamic precision as u16.
                    let precision = u16::try_from(*n)
                        .map_err(|_| format!("precision must be in 0..={}", u16::MAX))?;
                    out.float_precision = Some(usize::from(precision));
                }
                ("scientific", Flag(b)) => out.float_scientific = Some(*b),
                _ => {
                    return Err(format!(
                        "unknown CSV write option or invalid value for {key}"
                    ));
                }
            }
        }
        validate(out.separator, Some(out.quote_char), out.decimal_comma)?;
        Ok(opts)
    }
}

// Resolve overrides against the same physical columns for both readers.
// CsvReader 0.55 does not forward column_names_overwrite to its core reader.
impl Read {
    fn resolve(&mut self, file: &mut File) -> Result<(), String> {
        use polars_io::csv::read::read_until_start_and_infer_schema_from_compressed_reader as infer;
        use polars_io::mmap::ReaderBytes;
        use polars_io::utils::{compression::CompressedReader, get_reader_bytes};

        let opts = &mut self.options;
        let named_nulls = matches!(opts.parse_options.null_values, Some(NullValues::Named(_)));
        if self.rename.is_none()
            && self.positions.is_none()
            && self.index.is_none()
            && opts.schema_overwrite.is_none()
            && opts.dtype_overwrite.is_none()
            && !named_nulls
        {
            return Ok(());
        }
        let ReaderBytes::Owned(bytes) = get_reader_bytes(file).map_err(message)? else {
            return Err("cannot map CSV file".into());
        };
        let mut sample = opts.clone();
        let by_name = sample.schema_overwrite.take();
        let by_position = sample.dtype_overwrite.take();
        if let Some(rename) = &self.rename
            && named_nulls
        {
            // Polars uses the original header to infer types from per-column NA markers.
            let mut probe = sample.clone();
            probe.infer_schema_length = Some(0);
            Arc::make_mut(&mut probe.parse_options).null_values = None;
            let mut reader = CompressedReader::try_new(bytes.clone()).map_err(message)?;
            let (raw, _) = infer(&probe, None, None, &mut reader).map_err(message)?;
            if let Some(NullValues::Named(fields)) =
                &mut Arc::make_mut(&mut sample.parse_options).null_values
            {
                for (key, _) in fields {
                    let i = rename
                        .iter()
                        .position(|k| k == key)
                        .ok_or_else(|| format!("unknown CSV column {key} in na"))?;
                    *key = raw.get_at_index(i).ok_or("too many CSV names")?.0.clone();
                }
            }
        }
        let mut reader = CompressedReader::try_new(bytes).map_err(message)?;
        let (raw, _) = infer(&sample, None, None, &mut reader).map_err(message)?;
        let mut schema: Schema = if let Some(rename) = &self.rename {
            if rename.len() != raw.len() {
                return Err(format!(
                    "expected {} CSV names, got {}",
                    raw.len(),
                    rename.len()
                ));
            }
            rename
                .iter()
                .cloned()
                .zip(raw.iter_values().cloned())
                .collect()
        } else {
            raw
        };
        if let Some(types) = by_position {
            if types.len() != schema.len() {
                return Err(format!(
                    "expected {} CSV types, got {}",
                    schema.len(),
                    types.len()
                ));
            }
            for (i, ty) in types.iter().enumerate() {
                schema.set_dtype_at_index(i, ty.clone());
            }
        }
        if let Some(types) = by_name {
            for (key, ty) in types.iter() {
                let i = schema.try_index_of(key).map_err(message)?;
                schema.set_dtype_at_index(i, ty.clone());
            }
        }
        if let Some(NullValues::Named(fields)) = &opts.parse_options.null_values {
            for (key, _) in fields {
                schema.try_index_of(key).map_err(message)?;
            }
        }
        if let Some(name) = &self.index
            && schema.contains(name)
        {
            return Err(format!("duplicate CSV row index column {name}"));
        }
        if let Some(positions) = &self.positions {
            self.columns = Some(
                positions
                    .iter()
                    .map(|&i| {
                        schema
                            .get_at_index(i)
                            .map(|(key, _)| key.clone())
                            .ok_or_else(|| format!("CSV column out of bounds: {i}"))
                    })
                    .collect::<Result<_, _>>()?,
            );
        }
        opts.schema = Some(Arc::new(schema));
        opts.schema_overwrite = None;
        opts.dtype_overwrite = None;
        Ok(())
    }

    fn open(input: &Options) -> Result<(File, Self), String> {
        let mut read = input.reader()?;
        let mut file = File::open(&input.path).map_err(message)?;
        // A compressed stream reaching Polars' schema reader without the decoder
        // can panic. Reject it before both inline inference and lazy planning.
        #[cfg(not(feature = "decompress"))]
        {
            use std::os::unix::fs::FileExt;
            let mut prefix = [0; 4];
            let n = file.read_at(&mut prefix, 0).map_err(message)?;
            if polars_io::utils::compression::SupportedCompression::check(&prefix[..n]).is_some() {
                return Err("compressed CSV requires io-decompress".into());
            }
        }
        read.resolve(&mut file)?;
        Ok((file, read))
    }
}

fn read_file(input: &Options) -> Result<DataFrame, String> {
    let (file, mut read) = Read::open(input)?;
    read.options.columns = read.columns.clone().map(Into::into);
    let mut data = read
        .options
        .into_reader_with_file_handle(file)
        .finish()
        .map_err(message)?;
    // The eager parser sorts its projection by file offset.
    if let Some(columns) = read.columns {
        data = data.select(columns).map_err(message)?;
    }
    if let Some(name) = read.index {
        data = data
            .with_row_index(name.as_str().into(), None)
            .map_err(message)?;
        data.try_apply(&name, |c| c.cast(&DataType::Int64))
            .map_err(message)?;
    }
    Ok(data)
}

pub fn read(input: &Options) -> Result<Frame, String> {
    read_file(input)
        .map(frame)
        .map_err(|e| format!("read_csv {}: {e}", input.path))
}

fn write_file(x: &Frame, output: &Options) -> Result<(), String> {
    let opts = output.writer()?;
    let out = &opts.serialize_options;
    let file = File::create(&output.path).map_err(message)?;
    CsvWriter::new(file)
        .include_header(opts.include_header)
        .include_bom(opts.include_bom)
        .with_separator(out.separator)
        .with_line_terminator(out.line_terminator.clone())
        .with_quote_char(out.quote_char)
        .with_quote_style(out.quote_style)
        .with_null_value(out.null.clone())
        .with_decimal_comma(out.decimal_comma)
        .with_float_precision(out.float_precision)
        .with_float_scientific(out.float_scientific)
        .finish(&mut x.data.clone())
        .map_err(message)
}

pub fn write(x: &Frame, output: &Options) -> Result<(), String> {
    write_file(x, output).map_err(|e| format!("write_csv {}: {e}", output.path))
}

#[cfg(feature = "csv-lazy")]
fn scan_file(input: &Options) -> Result<LazyFrame, String> {
    let (_, read) = Read::open(input)?;
    let opts = read.options;
    let mut query = LazyCsvReader::new(PlRefPath::new(input.path.as_str()))
        .with_glob(false)
        .with_has_header(opts.has_header)
        .with_n_rows(opts.n_rows)
        .with_skip_rows(opts.skip_rows)
        .with_skip_lines(opts.skip_lines)
        .with_skip_rows_after_header(opts.skip_rows_after_header)
        .with_infer_schema_length(opts.infer_schema_length)
        .with_ignore_errors(opts.ignore_errors)
        .with_schema(opts.schema)
        .map_parse_options(|_| (*opts.parse_options).clone())
        .finish()
        .map_err(message)?;
    if let Some(columns) = read.columns {
        query = query.select(columns.into_iter().map(col).collect::<Vec<_>>());
    }
    if let Some(name) = read.index {
        query = query
            .with_row_index(&name, None)
            .with_column(col(name).cast(DataType::Int64));
    }
    Ok(query)
}

#[cfg(feature = "csv-lazy")]
pub(crate) fn scan(input: &Options) -> Result<LazyFrame, String> {
    scan_file(input).map_err(|e| format!("scan_csv {}: {e}", input.path))
}

#[cfg(feature = "csv-lazy")]
fn sink_file(query: LazyFrame, output: &Options) -> Result<(), String> {
    use std::path::Path;
    let opts = output.writer()?;
    // Do not truncate a scan input or replace an existing report on failure.
    let path = Path::new(&output.path);
    let dir = path.parent().ok_or("invalid CSV output path")?;
    let pending = tempfile::Builder::new()
        .prefix(".airr-")
        .suffix(".csv")
        .tempfile_in(dir)
        .map_err(message)?;
    let tmp = pending.path().to_str().ok_or("invalid CSV output path")?;
    let dest = SinkDestination::File {
        target: SinkTarget::Path(PlRefPath::new(tmp)),
    };
    query
        .sink(dest, FileWriteFormat::Csv(opts), UnifiedSinkArgs::default())
        .and_then(|q| q.collect_with_engine(Engine::Streaming))
        .map_err(message)?;
    pending.persist(path).map_err(message)?;
    Ok(())
}

#[cfg(feature = "csv-lazy")]
pub(crate) fn sink(query: LazyFrame, output: &Options) -> Result<(), String> {
    sink_file(query, output).map_err(|e| format!("sink_csv {}: {e}", output.path))
}
