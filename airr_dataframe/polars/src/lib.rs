//! Polars adapter for the AirR table package.
use polars::prelude::*;

mod inspect;
#[cfg(any(
    feature = "csv",
    feature = "ipc",
    feature = "parquet",
    feature = "ipc_streaming",
    feature = "json"
))]
pub mod io;
pub mod plan;

#[derive(Clone)]
struct Group {
    keys: Vec<String>,
    sorted: bool,
}

#[derive(Clone)]
pub struct Frame {
    data: DataFrame,
    // An eager group_by must survive the boundary between two AirR calls.
    group: Option<Group>,
}

fn message(e: impl std::fmt::Display) -> String {
    e.to_string()
}

fn frame(data: DataFrame) -> Frame {
    Frame { data, group: None }
}

pub fn empty() -> Frame {
    frame(DataFrame::empty())
}
pub fn snapshot(x: &Frame) -> Frame {
    x.clone()
}
pub fn height(x: &Frame) -> i64 {
    x.data.height() as i64
}
pub fn width(x: &Frame) -> i64 {
    x.data.width() as i64
}
pub fn names(x: &Frame) -> Vec<String> {
    x.data
        .get_column_names()
        .iter()
        .map(ToString::to_string)
        .collect()
}

fn insert(x: &mut Frame, column: Column) -> Result<(), String> {
    let name = column.name();
    if name.is_empty() || x.data.get_column_index(name).is_some() {
        return Err(format!("invalid or duplicate column name: {name}"));
    }
    if x.data.width() == 0 {
        x.data = DataFrame::new(column.len(), vec![column]).map_err(message)?;
    } else {
        if x.data.height() != column.len() {
            return Err(format!(
                "column {name} has {} rows, expected {}",
                column.len(),
                x.data.height()
            ));
        }
        x.data.with_column(column).map_err(message)?;
    }
    Ok(())
}

fn type_name(ty: &DataType) -> Option<&'static str> {
    Some(match ty {
        DataType::Int64 => "i64",
        DataType::Float64 => "f64",
        DataType::Boolean => "bool",
        DataType::String => "String",
        _ => return None,
    })
}

fn column_type(name: &str) -> Result<DataType, String> {
    Ok(match name {
        "i64" => DataType::Int64,
        "f64" => DataType::Float64,
        "String" => DataType::String,
        "bool" => DataType::Boolean,
        _ => return Err(format!("unknown column type {name}")),
    })
}

pub fn kind(x: &Frame, name: String) -> Result<String, String> {
    let ty = x.data.column(&name).map_err(message)?.dtype();
    type_name(ty)
        .map(str::to_owned)
        .ok_or_else(|| format!("unsupported type {ty} for column {name}"))
}

pub fn glimpse(x: &Frame, n: i64, sample: bool) -> Result<String, String> {
    inspect::glimpse(&x.data, n, sample)
}

macro_rules! numbers {
    ($push:ident, $read:ident, $ty:ty, $access:ident) => {
        pub fn $push(x: &mut Frame, name: String, values: Vec<Option<$ty>>) -> Result<(), String> {
            insert(x, Column::new(name.into(), values))
        }
        pub fn $read(x: &Frame, name: String) -> Result<Vec<Option<$ty>>, String> {
            let values = x
                .data
                .column(&name)
                .and_then(|c| c.$access())
                .map_err(message)?;
            Ok(values.iter().collect())
        }
    };
}
numbers!(push_int, integers, i64, i64);
numbers!(push_float, floats, f64, f64);
numbers!(push_bool, booleans, bool, bool);

pub fn push_text(x: &mut Frame, name: String, values: Vec<Option<String>>) -> Result<(), String> {
    insert(x, Column::new(name.into(), values))
}

pub fn strings(x: &Frame, name: String) -> Result<Vec<Option<String>>, String> {
    let values = x
        .data
        .column(&name)
        .and_then(|c| c.str())
        .map_err(message)?;
    Ok(values.iter().map(|s| s.map(str::to_owned)).collect())
}
