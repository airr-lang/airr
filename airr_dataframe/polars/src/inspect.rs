//! Bounded previews and aggregate-only column statistics.
use super::{message, type_name};
use polars::prelude::*;
use std::fmt::Write;

fn label(ty: &DataType) -> String {
    type_name(ty).map_or_else(|| ty.to_string(), str::to_owned)
}

impl super::Frame {
    /// The caller bounds column traversal. A schema request (zero rows)
    /// reads neither values nor null counts and never builds a lazy plan.
    pub fn repl_columns(
        &self,
        rows: usize,
    ) -> (
        usize,
        impl ExactSizeIterator<Item = (&str, String, Vec<Option<String>>)> + DoubleEndedIterator,
    ) {
        let height = self.data.height();
        let columns = self.data.columns().iter().map(move |column| {
            // A single group can store its key in a scalar column and
            // return StringOwned instead of a borrowed string.
            let shown = rows.min(height);
            let values = (0..shown.div_ceil(2))
                .chain(height - shown / 2..height)
                .map(
                    |row| match column.get(row).as_ref().map(AnyValue::as_borrowed) {
                        Ok(AnyValue::Null) => None,
                        Ok(AnyValue::String(s)) => Some(s.chars().take(81).collect()),
                        Ok(v) if v.is_primitive_numeric() || matches!(v, AnyValue::Boolean(_)) => {
                            Some(v.to_string())
                        }
                        _ => Some("…".into()),
                    },
                )
                .collect();
            (column.name().as_str(), label(column.dtype()), values)
        });
        (height, columns)
    }
}

fn value_text(value: AnyValue<'_>) -> String {
    match value.as_borrowed() {
        AnyValue::Null => "NA".into(),
        AnyValue::String(text) => {
            let short: String = text.chars().take(40).collect();
            if text.len() > short.len() {
                format!("{short:?}…")
            } else {
                format!("{short:?}")
            }
        }
        _ => value.to_string(),
    }
}

pub(super) fn glimpse(df: &DataFrame, n: i64, sample: bool) -> Result<String, String> {
    let n = usize::try_from(n).map_err(|_| format!("invalid row count: {n}"))?;
    let shown = n.min(df.height());
    let mut text = if sample {
        format!("? rows x {} columns (sample: {shown})", df.width())
    } else {
        format!(
            "{} rows x {} columns (shown: {shown})",
            df.height(),
            df.width()
        )
    };
    if df.height() > shown || (sample && shown == n) {
        text.push_str(" …");
    }
    for column in df.columns() {
        write!(
            text,
            "\n{} <{}> NA={}",
            column.name(),
            label(column.dtype()),
            column.null_count()
        )
        .unwrap();
        for row in 0..shown {
            text.push_str(if row == 0 { ": " } else { ", " });
            text.push_str(&value_text(column.get(row).map_err(message)?));
        }
    }
    Ok(text)
}

// Build one aggregation for all columns. Only its single result row is
// materialized before transposing to the public one-row-per-column table.
pub(super) fn describe(mut data: LazyFrame) -> PolarsResult<DataFrame> {
    let schema = data.collect_schema()?;
    let mut fields = Vec::new();
    let mut types = Vec::new();
    let mut expressions = vec![len().cast(DataType::Int64).alias("rows")];
    let mut numeric = Vec::new();
    for (i, (name, ty)) in schema.iter().enumerate() {
        fields.push(name.to_string());
        types.push(label(ty));
        let e = col(name.clone());
        expressions.push(
            e.clone()
                .null_count()
                .cast(DataType::Int64)
                .alias(format!("na{i}")),
        );
        if matches!(ty, DataType::Int64 | DataType::Float64) {
            numeric.push(i);
            expressions.extend([
                e.clone().mean().alias(format!("mean{i}")),
                e.clone().std(1).alias(format!("sd{i}")),
                e.clone()
                    .min()
                    .cast(DataType::Float64)
                    .alias(format!("min{i}")),
                e.max().cast(DataType::Float64).alias(format!("max{i}")),
            ]);
        }
    }
    let stats = data.select(expressions).collect()?;
    let count = |key: &str| -> PolarsResult<i64> {
        stats
            .column(key)?
            .i64()?
            .get(0)
            .ok_or_else(|| PolarsError::NoData("missing summary count".into()))
    };
    let rows = count("rows")?;
    let width = fields.len();
    let missing = (0..width)
        .map(|i| count(&format!("na{i}")))
        .collect::<PolarsResult<Vec<_>>>()?;
    let valid: Vec<_> = missing.iter().map(|n| rows - n).collect();
    let mut columns = vec![
        Column::new("column".into(), fields),
        Column::new("dtype".into(), types),
        Column::new("valid".into(), valid),
        Column::new("missing".into(), missing),
    ];
    for stat in ["mean", "sd", "min", "max"] {
        let mut values = vec![None; width];
        for &i in &numeric {
            values[i] = stats.column(&format!("{stat}{i}"))?.f64()?.get(0);
        }
        columns.push(Column::new(stat.into(), values));
    }
    DataFrame::new(width, columns)
}
