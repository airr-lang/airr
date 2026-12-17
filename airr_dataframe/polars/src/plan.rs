//! Translate AirR steps to Polars expressions before choosing how to execute them.
use super::{Frame, Group, message};
use polars::prelude::*;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub mod combine;
pub mod expressions;
pub mod multi;
pub mod numbers;
pub mod records;
pub mod reshape;
pub mod selection;
#[cfg(feature = "streaming")]
pub mod stream;

#[derive(Clone)]
enum Input {
    Memory(Arc<Prepared>),
    #[cfg(feature = "csv-lazy")]
    Csv(Arc<crate::io::csv::Options>),
    #[cfg(feature = "ipc-lazy")]
    Ipc(Arc<str>),
    #[cfg(feature = "parquet")]
    Parquet(Arc<str>),
}

// Extending a query shares its snapshot. A file source keeps its path and options,
// so each collection sees the file as it exists at that time.
pub struct Source(Arc<[Input]>);

pub fn snapshot(frame: &Frame) -> Source {
    // Branches of a query must share the same DataFrameScan for Polars to
    // recognize their common subplan. A new snapshot gets its own scan.
    let input = Prepared {
        data: frame.data.clone().lazy(),
        group: frame.group.clone(),
    };
    Source(Arc::new([Input::Memory(Arc::new(input))]))
}

pub fn share(source: &Source) -> Source {
    Source(source.0.clone())
}

#[cfg(feature = "csv-lazy")]
pub fn csv(options: &crate::io::csv::Options) -> Source {
    Source(Arc::new([Input::Csv(Arc::new(options.clone()))]))
}

#[cfg(feature = "csv-lazy")]
pub fn sink_csv(plan: &Prepared, options: &crate::io::csv::Options) -> Result<(), String> {
    crate::io::csv::sink(plan.data.clone(), options)
}

#[cfg(feature = "ipc-lazy")]
pub fn ipc(path: String) -> Source {
    Source(Arc::new([Input::Ipc(path.into())]))
}

#[cfg(feature = "parquet")]
pub fn parquet(path: String) -> Source {
    Source(Arc::new([Input::Parquet(path.into())]))
}

pub struct Plan {
    data: LazyFrame,
    inputs: Source,
    next_input: usize,
    left: Vec<LazyFrame>,
    group: Option<Group>,
    drop_groups: bool,
    stack: Vec<Expr>,
    sets: Vec<Vec<String>>,
    selection: Vec<(Expr, bool)>,
    outputs: Vec<(String, Expr)>,
}

// Do not retain the builder's stacks and input list in the executable plan.
#[derive(Clone)]
pub struct Prepared {
    data: LazyFrame,
    group: Option<Group>,
}

// polars-stream enables polars-plan/cse transitively. Keep the optimizer's
// cache policy independent of which readers and execution engines are linked.
fn optimizations(mut flags: OptFlags) -> OptFlags {
    flags.set(
        OptFlags::COMM_SUBPLAN_ELIM | OptFlags::COMM_SUBEXPR_ELIM,
        cfg!(feature = "cse"),
    );
    flags
}

pub fn prepare(p: &Plan) -> Prepared {
    let flags = optimizations(p.data.get_current_optimizations());
    Prepared {
        data: p.data.clone().with_optimizations(flags),
        group: p.group.clone(),
    }
}

fn open(input: &Input) -> Result<(LazyFrame, Option<Group>), String> {
    Ok(match input {
        Input::Memory(query) => (query.data.clone(), query.group.clone()),
        #[cfg(feature = "csv-lazy")]
        Input::Csv(options) => (crate::io::csv::scan(options)?, None),
        #[cfg(feature = "ipc-lazy")]
        Input::Ipc(path) => {
            if path.contains("://") {
                return Err("scan_ipc requires a local file".into());
            }
            let args = UnifiedScanArgs {
                glob: false,
                hive_options: polars_io::HiveOptions::new_disabled(),
                ..Default::default()
            };
            (
                LazyFrame::scan_ipc(PlRefPath::new(path.clone()), Default::default(), args)
                    .map_err(message)?,
                None,
            )
        }
        #[cfg(feature = "parquet")]
        Input::Parquet(path) => {
            if path.contains("://") {
                return Err("scan_parquet requires a local file".into());
            }
            let args = ScanArgsParquet {
                glob: false,
                ..Default::default()
            };
            (
                LazyFrame::scan_parquet(PlRefPath::new(path.clone()), args).map_err(message)?,
                None,
            )
        }
    })
}

pub fn begin(source: &Source) -> Result<Plan, String> {
    let first = source.0.first().ok_or("missing dataframe input")?;
    let (data, group) = open(first)?;
    Ok(Plan {
        data,
        inputs: share(source),
        next_input: 1,
        left: Vec::new(),
        group,
        drop_groups: true,
        stack: Vec::new(),
        sets: Vec::new(),
        selection: Vec::new(),
        outputs: Vec::new(),
    })
}

impl Plan {
    fn pop(&mut self) -> Result<Expr, String> {
        self.stack
            .pop()
            .ok_or_else(|| "incomplete dataframe expression".into())
    }
    fn field(&mut self, e: &Expr) -> Result<Field, String> {
        let schema = self.data.collect_schema().map_err(message)?;
        e.to_field(&schema).map_err(message)
    }
    fn require_boolean(&mut self, e: &Expr) -> Result<(), String> {
        if self.field(e)?.dtype() != &DataType::Boolean {
            return Err("expected a boolean expression".into());
        }
        Ok(())
    }

    fn take(&mut self) -> Result<Expr, String> {
        if self.stack.len() != 1 {
            return Err("expected one dataframe expression".into());
        }
        self.pop()
    }

    fn outputs(&mut self) -> Result<Vec<(String, Expr)>, String> {
        if self.outputs.is_empty() {
            return Err("expected at least one output".into());
        }
        let mut names = HashSet::new();
        for (name, _) in &self.outputs {
            if !names.insert(name) {
                return Err(format!("duplicate output {name}"));
            }
        }
        Ok(std::mem::take(&mut self.outputs))
    }

    fn selection(&mut self) -> Result<Vec<(Expr, bool)>, String> {
        if self.selection.is_empty() {
            return Err("empty column selection".into());
        }
        let mut seen = HashSet::new();
        for (expr, _) in &self.selection {
            if let Expr::Column(name) = expr
                && !seen.insert(name)
            {
                return Err(format!("duplicate column {name}"));
            }
        }
        Ok(std::mem::take(&mut self.selection))
    }

    fn keys(&mut self) -> Result<Vec<String>, String> {
        let schema = self.data.collect_schema().map_err(message)?;
        let mut keys = Vec::new();
        for (expr, _) in self.selection()? {
            let Expr::Column(name) = expr else {
                return Err("expected a column name or column selection".into());
            };
            if !schema.contains(name.as_str()) {
                return Err(format!("unknown column {name}"));
            }
            keys.push(name.to_string());
        }
        Ok(keys)
    }

    // Window the expression before naming it so aggregate values are
    // broadcast back to the input rows, including rows with a null key.
    fn assignment(&self, name: String, e: Expr) -> Result<Expr, String> {
        let value = match &self.group {
            // An explicit window already maps its output to the original rows.
            Some(group) if !(&e).into_iter().any(|e| matches!(e, Expr::Over { .. })) => {
                e.over(group.expressions()).map_err(message)?
            }
            _ => e,
        };
        Ok(value.alias(name))
    }
}

impl Group {
    fn expressions(&self) -> Vec<Expr> {
        self.keys.iter().map(|name| col(name.as_str())).collect()
    }
}

fn names(data: &mut LazyFrame) -> Result<Vec<String>, String> {
    Ok(data
        .collect_schema()
        .map_err(message)?
        .iter_names()
        .map(ToString::to_string)
        .collect())
}

pub fn schema_names(p: &mut Prepared) -> Result<Vec<String>, String> {
    names(&mut p.data)
}

pub fn schema_types(p: &mut Prepared) -> Result<Vec<String>, String> {
    p.data
        .collect_schema()
        .map_err(message)?
        .iter()
        .map(|(name, ty)| {
            super::type_name(ty)
                .map(str::to_owned)
                .ok_or_else(|| format!("unsupported type {ty} for column {name}"))
        })
        .collect()
}

pub fn column(p: &mut Plan, name: String) {
    p.stack.push(col(name))
}
pub fn integer(p: &mut Plan, x: i64) {
    p.stack.push(lit(x).cast(DataType::Int64))
}
pub fn float(p: &mut Plan, x: f64) {
    p.stack.push(lit(x))
}
pub fn text(p: &mut Plan, x: String) {
    p.stack.push(lit(x))
}
pub fn boolean(p: &mut Plan, x: bool) {
    p.stack.push(lit(x))
}
pub fn count(p: &mut Plan) {
    p.stack.push(len().cast(DataType::Int64))
}

pub fn as_float(p: &mut Plan) -> Result<(), String> {
    let e = p.pop()?;
    p.stack.push(e.strict_cast(DataType::Float64));
    Ok(())
}

pub fn is_na(p: &mut Plan) -> Result<(), String> {
    let e = p.pop()?;
    p.stack.push(e.is_null());
    Ok(())
}

pub fn valid(p: &mut Plan) -> Result<(), String> {
    let e = p.pop()?;
    p.stack.push(e.count().cast(DataType::Int64));
    Ok(())
}

// AirR integer division truncates toward zero. Evaluate inside the plan so
// a divisor on a filtered-out row cannot raise an error.
fn integer_division(left: Expr, right: Expr, remainder: bool) -> Expr {
    left.map_many(
        move |cols| {
            let a = cols[0].i64()?;
            let b = cols[1].i64()?;
            let len = match (a.len(), b.len()) {
                (1, n) | (n, 1) => n,
                (m, n) if m == n => n,
                _ => {
                    return Err(PolarsError::ShapeMismatch(
                        "incompatible division operands".into(),
                    ));
                }
            };
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                let x = a.get(if a.len() == 1 { 0 } else { i });
                let y = b.get(if b.len() == 1 { 0 } else { i });
                out.push(match (x, y) {
                    (Some(x), Some(y)) => {
                        let value = if remainder {
                            x.checked_rem(y)
                        } else {
                            x.checked_div(y)
                        };
                        Some(value.ok_or_else(|| {
                            let why = if y == 0 {
                                "integer division by zero"
                            } else {
                                "integer division overflow"
                            };
                            PolarsError::ComputeError(why.into())
                        })?)
                    }
                    _ => None,
                });
            }
            Ok(Column::new(cols[0].name().clone(), out))
        },
        &[right],
        |_, fields| Ok(fields[0].clone()),
    )
}

pub fn binary(p: &mut Plan, op: String) -> Result<(), String> {
    let right = p.pop()?;
    let left = p.pop()?;
    let e = match op.as_str() {
        "pow" => {
            numbers::numeric(p, &left, &op)?;
            numbers::numeric(p, &right, &op)?;
            left.cast(DataType::Float64)
                .pow(right.cast(DataType::Float64))
        }
        "coalesce" => left.fill_null(right),
        "and" | "or" => {
            p.require_boolean(&left)?;
            p.require_boolean(&right)?;
            if op == "and" {
                left.and(right)
            } else {
                left.or(right)
            }
        }
        "in" => left.is_in(right.implode(false), false),
        "where" => {
            p.require_boolean(&right)?;
            left.filter(right)
        }
        "ge" => left.gt_eq(right),
        "le" => left.lt_eq(right),
        "gt" => left.gt(right),
        "lt" => left.lt(right),
        "eq" => left.eq(right),
        "ne" => left.neq(right),
        "div" | "rem" => {
            if p.field(&left)?.dtype() == &DataType::Int64
                && p.field(&right)?.dtype() == &DataType::Int64
            {
                integer_division(left, right, op == "rem")
            } else if op == "rem" {
                return Err("remainder requires two integer operands".into());
            } else {
                left / right
            }
        }
        "mul" | "add" | "sub" => {
            let checked = p.field(&left)?.dtype() == &DataType::Int64
                && p.field(&right)?.dtype() == &DataType::Int64;
            let (a, b) = if checked {
                (left.cast(DataType::Int128), right.cast(DataType::Int128))
            } else {
                (left, right)
            };
            let value = match op.as_str() {
                "mul" => a * b,
                "add" => a + b,
                _ => a - b,
            };
            if checked {
                value.strict_cast(DataType::Int64)
            } else {
                value
            }
        }
        _ => return Err(format!("unknown dataframe operator {op}")),
    };
    p.stack.push(e);
    Ok(())
}

pub fn summary(p: &mut Plan, op: String, na_rm: bool) -> Result<(), String> {
    let e = p.pop()?;
    let field = p.field(&e)?;
    let dtype = field.dtype();
    if matches!(op.as_str(), "first" | "last") {
        p.stack.push(match (op.as_str(), na_rm) {
            ("first", true) => e.first_non_null(),
            ("first", false) => e.first(),
            (_, true) => e.last_non_null(),
            (_, false) => e.last(),
        });
        return Ok(());
    }
    if !matches!(op.as_str(), "min" | "max")
        && !matches!(dtype, DataType::Int64 | DataType::Float64)
    {
        return Err(format!("{op} expects a numeric column, received {dtype}"));
    }
    let total = match op.as_str() {
        "sum" if dtype == &DataType::Int64 => e
            .clone()
            .cast(DataType::Int128)
            .sum()
            .strict_cast(DataType::Int64),
        "sum" => e.clone().sum(),
        "min" => e.clone().min(),
        "max" => e.clone().max(),
        "mean" => e.clone().mean(),
        "median" => e.clone().median(),
        "sd" => e.clone().std(1),
        "var" => e.clone().var(1),
        _ => return Err(format!("unknown dataframe summary {op}")),
    };
    p.stack.push(summary_result(e, total, na_rm));
    Ok(())
}

fn summary_result(e: Expr, total: Expr, na_rm: bool) -> Expr {
    if na_rm {
        total
    } else {
        when(e.is_null().any(false))
            .then(lit(NULL))
            .otherwise(total)
    }
}

pub fn filter(p: &mut Plan) -> Result<(), String> {
    // Repeated predicates are valid even when they are plain boolean columns.
    let conditions = std::mem::take(&mut p.selection);
    for (e, _) in &conditions {
        p.require_boolean(e)?;
    }
    let predicate = conditions
        .into_iter()
        .map(|(e, _)| e)
        .reduce(Expr::and)
        .ok_or("expected a filter condition")?;
    p.data = p.data.clone().filter(predicate);
    Ok(())
}

pub fn drop_na(p: &mut Plan, all: bool) -> Result<(), String> {
    let valid: Vec<_> = p
        .selection()?
        .into_iter()
        .map(|(e, _)| e.is_not_null())
        .collect();
    let predicate = if all {
        any_horizontal(valid)
    } else {
        all_horizontal(valid)
    };
    p.data = p.data.clone().filter(predicate.map_err(message)?);
    Ok(())
}

pub fn ungroup(p: &mut Plan) {
    p.group = None;
    p.drop_groups = true;
}

pub fn row(p: &mut Plan, index: i64) -> Result<(), String> {
    if index < 0 {
        return Err(format!("row index out of bounds: {index}"));
    }
    // Keep the check after the slice and before any subsequent filters.
    // In particular, explaining the plan must not collect the source.
    p.data = p.data.clone().slice(index, 1).map(
        move |data| {
            if data.height() == 0 {
                return Err(PolarsError::OutOfBounds(
                    format!("row index out of bounds: {index}").into(),
                ));
            }
            Ok(data)
        },
        AllowedOptimizations::empty(),
        None,
        Some("check row index"),
    );
    Ok(())
}

pub fn rows(p: &mut Plan, n: i64, tail: bool) -> Result<(), String> {
    let n = IdxSize::try_from(n).map_err(|_| format!("invalid row count: {n}"))?;
    let data = p.data.clone();
    p.data = if tail { data.tail(n) } else { data.limit(n) };
    Ok(())
}

// Finish one argument before evaluating the next one. A selector may
// expand to several columns, all with the same ordering direction.
pub fn selected(p: &mut Plan, descending: bool) -> Result<(), String> {
    if p.stack.is_empty() {
        return Err("empty column selection".into());
    }
    p.selection
        .extend(p.stack.drain(..).map(|e| (e, descending)));
    Ok(())
}

pub fn select(p: &mut Plan) -> Result<(), String> {
    let exprs: Vec<_> = p.selection()?.into_iter().map(|(e, _)| e).collect();
    p.data = p.data.clone().select(exprs);
    p.group = None;
    Ok(())
}

pub fn arrange(p: &mut Plan) -> Result<(), String> {
    let (keys, descending): (Vec<_>, Vec<_>) = p.selection()?.into_iter().unzip();
    let options = SortMultipleOptions::default()
        .with_order_descending_multi(descending)
        .with_nulls_last(true)
        .with_maintain_order(true);
    p.data = p.data.clone().sort_by_exprs(keys, options);
    Ok(())
}

pub fn group(p: &mut Plan, sorted: bool) -> Result<(), String> {
    p.group = Some(Group {
        keys: p.keys()?,
        sorted,
    });
    Ok(())
}

pub fn distinct(p: &mut Plan, keep: String) -> Result<(), String> {
    let keys = p.keys()?;
    let subset = keys.into_iter().map(col).collect::<Vec<_>>();
    if keep == "keys" {
        p.data = p
            .data
            .clone()
            .select(subset)
            .unique_stable(None, UniqueKeepStrategy::First);
        p.group = None;
    } else {
        let strategy = match keep.as_str() {
            "first" => UniqueKeepStrategy::First,
            "last" => UniqueKeepStrategy::Last,
            "only" => UniqueKeepStrategy::None,
            _ => return Err(format!("invalid distinct strategy: {keep}")),
        };
        p.data = p.data.clone().unique_stable_generic(Some(subset), strategy);
    }
    Ok(())
}

pub fn rename(p: &mut Plan) -> Result<(), String> {
    let outputs = p.outputs()?;
    let schema = p.data.collect_schema().map_err(message)?;
    let mut changes = HashMap::new();
    for (new, expr) in outputs {
        let Expr::Column(old) = expr else {
            return Err("rename requires a column for each new name".into());
        };
        if !schema.contains(old.as_str()) {
            return Err(format!("unknown column {old}"));
        }
        if changes.insert(old.clone(), new).is_some() {
            return Err(format!("column renamed twice: {old}"));
        }
    }
    // Resolve against the original schema, so swaps are simultaneous and
    // grouping keys continue to refer to the same data after a rename.
    let mut names = HashSet::new();
    let mut projection = Vec::with_capacity(schema.len());
    for old in schema.iter_names() {
        let new = changes.get(old).map_or(old.as_str(), String::as_str);
        if !names.insert(new) {
            return Err(format!("duplicate column {new}"));
        }
        projection.push(col(old.clone()).alias(new));
    }
    if let Some(group) = &mut p.group {
        for key in &mut group.keys {
            if let Some(new) = changes.get(key.as_str()) {
                key.clone_from(new);
            }
        }
    }
    p.data = p.data.clone().select(projection);
    Ok(())
}

pub fn drop_groups(p: &mut Plan, drop: bool) {
    p.drop_groups = drop
}

pub fn output(p: &mut Plan, name: String) -> Result<(), String> {
    let e = p.take()?;
    p.outputs.push((name, e));
    Ok(())
}

pub fn mutate(p: &mut Plan) -> Result<(), String> {
    let outputs = p
        .outputs()?
        .into_iter()
        .map(|(name, e)| p.assignment(name, e))
        .collect::<Result<Vec<_>, _>>()?;
    p.data = p.data.clone().with_columns(outputs);
    Ok(())
}

pub fn summarise(p: &mut Plan) -> Result<(), String> {
    let outputs: Vec<_> = p
        .outputs()?
        .into_iter()
        .map(|(name, e)| e.alias(name))
        .collect();
    let data = p.data.clone();
    p.data = match &p.group {
        Some(group) => {
            let grouped = data.group_by_stable(group.expressions()).agg(outputs);
            if group.sorted {
                grouped.sort(
                    group.keys.clone(),
                    SortMultipleOptions::default().with_nulls_last(true),
                )
            } else {
                grouped
            }
        }
        None => data.select(outputs),
    };
    if p.drop_groups {
        p.group = None;
    }
    Ok(())
}

pub fn write(p: &mut Plan, name: String, add: bool) -> Result<(), String> {
    let e = p.take()?;
    let exists = p.data.collect_schema().map_err(message)?.contains(&name);
    if add && exists {
        return Err(format!("column already exists: {name}"));
    }
    if !add && !exists {
        return Err(format!("unknown column {name}"));
    }
    p.data = p.data.clone().with_column(p.assignment(name, e)?);
    Ok(())
}

pub fn explain(p: &Prepared, optimized: bool) -> Result<String, String> {
    p.data
        .explain(optimized)
        .map(|s| format!("Polars\n{s}"))
        .map_err(message)
}

pub fn describe(p: &Prepared) -> Result<Frame, String> {
    super::inspect::describe(p.data.clone())
        .map(super::frame)
        .map_err(message)
}

pub fn finish(p: &Prepared) -> Result<Frame, String> {
    let data = p.data.clone().collect().map_err(message)?;
    Ok(Frame {
        data,
        group: p.group.clone(),
    })
}

pub struct Profile {
    result: Frame,
    timings: Frame,
}

fn timings(raw: DataFrame) -> PolarsResult<DataFrame> {
    // Polars uses u64 microseconds. Expose the same unit in AirR's integer type.
    let start = raw
        .column("start")?
        .strict_cast(&DataType::Int64)?
        .with_name("start_us".into());
    let end = raw
        .column("end")?
        .strict_cast(&DataType::Int64)?
        .with_name("end_us".into());
    let elapsed = (&end - &start)?.with_name("elapsed_us".into());
    DataFrame::new(
        raw.height(),
        vec![raw.column("node")?.clone(), start, end, elapsed],
    )
}

pub fn profile(p: &Prepared) -> Result<Profile, String> {
    let (data, nodes) = p.data.clone().profile().map_err(message)?;
    Ok(Profile {
        result: Frame {
            data,
            group: p.group.clone(),
        },
        timings: super::frame(timings(nodes).map_err(message)?),
    })
}

pub fn profile_result(p: &Profile) -> Frame {
    p.result.clone()
}

pub fn profile_timings(p: &Profile) -> Frame {
    p.timings.clone()
}
