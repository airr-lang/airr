#[cfg(any(
    feature = "ipc",
    feature = "parquet",
    feature = "ipc_streaming",
    feature = "json"
))]
use {
    super::{Frame, frame, message},
    polars_io::prelude::*,
    std::fs::File,
};

#[cfg(feature = "csv")]
pub mod csv;

#[cfg(feature = "ipc")]
pub fn read_ipc(path: String) -> Result<Frame, String> {
    let file = File::open(path).map_err(message)?;
    IpcReader::new(file).finish().map(frame).map_err(message)
}

#[cfg(feature = "ipc")]
pub fn write_ipc(x: &Frame, path: String) -> Result<(), String> {
    let file = File::create(path).map_err(message)?;
    IpcWriter::new(file)
        .finish(&mut x.data.clone())
        .map_err(message)
}

#[cfg(feature = "parquet")]
pub fn read_parquet(path: String) -> Result<Frame, String> {
    let file = File::open(path).map_err(message)?;
    ParquetReader::new(file)
        .finish()
        .map(frame)
        .map_err(message)
}

#[cfg(feature = "parquet")]
pub fn write_parquet(x: &Frame, path: String) -> Result<(), String> {
    let file = File::create(path).map_err(message)?;
    ParquetWriter::new(file)
        .finish(&mut x.data.clone())
        .map(|_| ())
        .map_err(message)
}

#[cfg(feature = "ipc_streaming")]
pub fn read_ipc_stream(path: String) -> Result<Frame, String> {
    let file = File::open(path).map_err(message)?;
    IpcStreamReader::new(file)
        .finish()
        .map(frame)
        .map_err(message)
}

#[cfg(feature = "ipc_streaming")]
pub fn write_ipc_stream(x: &Frame, path: String) -> Result<(), String> {
    let file = File::create(path).map_err(message)?;
    IpcStreamWriter::new(file)
        .finish(&mut x.data.clone())
        .map_err(message)
}

#[cfg(feature = "json")]
fn format(lines: bool) -> JsonFormat {
    if lines {
        JsonFormat::JsonLines
    } else {
        JsonFormat::Json
    }
}

#[cfg(feature = "json")]
pub fn read_json(path: String, lines: bool) -> Result<Frame, String> {
    let file = File::open(path).map_err(message)?;
    JsonReader::new(file)
        .with_json_format(format(lines))
        .finish()
        .map(frame)
        .map_err(message)
}

#[cfg(feature = "json")]
pub fn write_json(x: &Frame, path: String, lines: bool) -> Result<(), String> {
    let file = File::create(path).map_err(message)?;
    JsonWriter::new(file)
        .with_json_format(format(lines))
        .finish(&mut x.data.clone())
        .map_err(message)
}
