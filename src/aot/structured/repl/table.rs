//! Adapt the checked airr_dataframe layouts to borrowed column iterators.
//! No backend code is linked into the compiler or the generic REPL worker.
use super::{Item, Preview, Project, Ty};
use crate::aot::host;
use std::fmt::Write;

pub(super) fn preview(project: &Project<'_>, ty: &Ty) -> Option<Preview> {
    if let Some((ok, _)) = project.result_items(ty, super::Position::START) {
        return match frame_preview(project, ok)? {
            Preview::Table(columns) => Some(Preview::TableResult(columns)),
            _ => None,
        };
    }
    frame_preview(project, ty)
}

fn frame_preview(project: &Project<'_>, ty: &Ty) -> Option<Preview> {
    let Item::Struct(owner, index) = project.nominal_item(ty)? else {
        return None;
    };
    let module = &project.modules[owner];
    if module.owned || module.package_name.as_deref() != Some("airr_dataframe") {
        return None;
    }
    match (module.file.structs[index].name, ty.fields()?) {
        ("Query", [_, steps]) if steps.name == "steps" && matches!(steps.ty, Ty::Vector(_)) => {
            Some(Preview::Query)
        }
        ("Table", [data]) if data.name == "data" => {
            let Ty::Struct(frame) = &data.ty else {
                return None;
            };
            if frame.opaque_path().is_some() {
                Some(Preview::Table(
                    "__repl_table.0.get().repl_columns(__repl_rows)".into(),
                ))
            } else {
                local_columns(&data.ty).map(Preview::Table)
            }
        }
        _ => None,
    }
}

// Without a native engine the data is a Named<Column> and a row count.
// Use the same enum paths as the host emitter, including per-session modules.
fn local_columns(frame: &Ty) -> Option<String> {
    let [columns, rows] = frame.fields()? else {
        return None;
    };
    let [items] = columns.ty.fields()? else {
        return None;
    };
    let Ty::Vector(pair) = &items.ty else {
        return None;
    };
    let pair = pair.ty();
    let [name, column] = pair.fields()? else {
        return None;
    };
    let Ty::Enum(layout) = &column.ty else {
        return None;
    };
    if rows.ty != Ty::I64 || name.ty != Ty::String || layout.0.name != "Column" {
        return None;
    }
    let mut arms = String::new();
    for (tag, variant) in layout.0.variants.iter().enumerate() {
        let path = host::enum_variant(&column.ty, tag)?;
        let (dtype, display) = match variant.name.as_str() {
            "Int" => ("i64", "v.to_string()"),
            "Float" => ("f64", "v.to_string()"),
            "Text" => ("String", "v.chars().take(81).collect()"),
            "Bool" => ("bool", "v.to_string()"),
            _ => return None,
        };
        writeln!(arms, r#"{path}(values) => (name.as_str(), "{dtype}".to_owned(),
            airr_host_std::repl::table_rows(values.as_slice(), __repl_rows).map(|x| x.as_ref().map(|v| {display})).collect()),"#).unwrap();
    }
    Some(format!(
        r#"(__repl_table.0.1 as usize, __repl_table.0.0.0.as_slice().iter()
        .map(|(name, column)| match column {{ {arms} }}))"#
    ))
}

pub(super) fn record(
    code: &mut String,
    binding: &str,
    expr: &str,
    columns: &str,
    limits: Option<usize>,
) {
    let limits = match limits {
        Some(i) => format!(
            "(__repl_store.parameters[{i}] as usize, __repl_store.parameters[{}] as usize)",
            i + 1
        ),
        None => "(0usize, 1024usize)".into(),
    };
    writeln!(
        code,
        r#"{{
        let __repl_table = &({expr});
        let (__repl_rows, __repl_cols) = {limits};
        airr_host_std::repl::table(&mut __repl_store.metadata, {binding:?}, __repl_cols, {columns});
    }}"#
    )
    .unwrap();
}
