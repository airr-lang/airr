//! Optional source previews use the same workspace overlay as the Rust preview.
//! Unsupported methods are absent from both initialization and dispatch.
use super::Options;
#[cfg(feature = "ts")]
use super::Project;
use crate::workspace::Inputs;
use serde_json::{Value, json};
use std::path::Path;

pub(crate) enum PreviewRequest {
    Rust(Options),
    #[cfg(feature = "ts")]
    Ts(TsOptions),
    #[cfg(feature = "cpp")]
    Cpp(CppOptions),
}

#[cfg(feature = "ts")]
#[derive(Default, serde::Deserialize)]
#[serde(rename_all = "lowercase")]
enum Runtime {
    #[default]
    Portable,
    Browser,
    Bun,
}

#[cfg(feature = "ts")]
#[derive(Default, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct TsOptions {
    runtime: Runtime,
    // No explicit choice means infer a library for a file with only exports.
    module: Option<bool>,
}

#[cfg(feature = "cpp")]
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct CppOptions {
    entry: Option<String>,
    #[serde(default)]
    layout: crate::aot::cpp::Layout,
}

impl PreviewRequest {
    pub(crate) fn capabilities() -> Value {
        let mut flags = serde_json::Map::new();
        flags.insert("airrPreviewRust".into(), Value::Bool(true));
        #[cfg(feature = "ts")]
        let _ = flags.insert("airrPreviewTs".into(), Value::Bool(true));
        #[cfg(feature = "cpp")]
        let _ = flags.insert("airrPreviewCpp".into(), Value::Bool(true));
        Value::Object(flags)
    }

    pub(crate) fn parse(method: &str, params: &Value) -> serde_json::Result<Option<Self>> {
        let options = || params.get("options").cloned().unwrap_or_else(|| json!({}));
        Ok(Some(match method {
            "airr/previewRust" => Self::Rust(serde_json::from_value(options())?),
            #[cfg(feature = "ts")]
            "airr/previewTs" => Self::Ts(serde_json::from_value(options())?),
            #[cfg(feature = "cpp")]
            "airr/previewCpp" => Self::Cpp(serde_json::from_value(options())?),
            _ => return Ok(None),
        }))
    }

    pub(crate) fn render(
        self,
        path: &Path,
        text: &str,
        workspace: &Inputs<'_>,
    ) -> Result<Value, String> {
        match self {
            Self::Rust(options) => super::render(path, text, options, workspace).map(|p| json!(p)),
            #[cfg(feature = "ts")]
            Self::Ts(options) => {
                let mut cfg = super::Cfg::editor().for_build(false);
                cfg.runtime = match options.runtime {
                    Runtime::Portable => crate::cfg::Runtime::Portable,
                    Runtime::Browser => crate::cfg::Runtime::Browser,
                    Runtime::Bun => crate::cfg::Runtime::Bun,
                };
                let arena = typed_arena::Arena::new();
                let project = super::open(path, text, &arena, &cfg, workspace, false)?;
                let root = &project.modules[0];
                let checked =
                    crate::check::check_file(&project, 0, None).map_err(|e| e.at(&root.source))?;
                let module = options.module.unwrap_or_else(|| {
                    checked.is_none() && root.file.functions.iter().any(|f| f.is_module_export())
                });
                let mut product =
                    crate::ts::cli::generate(&project, checked.as_ref(), module, false)?;
                product.link(path.parent().ok_or("expected an AirR file")?)?;
                let mappings = product.locations.preview_lines(&root.artifact_source);
                let mut files = json!({"ts":{"source":product.source,"mappings":mappings}});
                if module {
                    files["d.ts"] = declaration_file(&project, &product.declarations);
                }
                Ok(json!({"files":files,"actual": if module {"module"} else {"script"}}))
            }
            #[cfg(feature = "cpp")]
            Self::Cpp(options) => {
                let mut cfg = super::Cfg::editor().for_build(false);
                cfg.cpp = true;
                let arena = typed_arena::Arena::new();
                let project = super::open(path, text, &arena, &cfg, workspace, false)?;
                let mut output = path.with_extension("cpp");
                // Even a virtual include must have a valid quoted C++ name.
                if options.layout != crate::aot::cpp::Layout::Single
                    && !crate::aot::cpp::header_name_ok(&output)
                {
                    output.set_file_name("generated.cpp");
                }
                let generated = crate::aot::cpp::generate(
                    &project,
                    options.entry.as_deref(),
                    &output,
                    options.layout,
                )?;
                generated.preview(&project, &output)
            }
        }
    }
}

// Declaration files contain no checked IR. Only navigate to functions or
// re-exports declared in this buffer, never to an unrelated module's line.
#[cfg(feature = "ts")]
fn declarations(project: &Project<'_>, source: &str) -> Vec<(usize, usize, usize)> {
    let file = &project.modules[0].file;
    let names = file
        .functions
        .iter()
        .filter(|f| f.is_module_export())
        .map(|f| (f.name, f.pos))
        .chain(
            file.imports
                .iter()
                .filter(|i| i.public)
                .map(|i| (i.alias, i.pos)),
        )
        .collect::<std::collections::HashMap<_, _>>();
    source
        .lines()
        .enumerate()
        .filter_map(|(i, line)| {
            if line.starts_with(char::is_whitespace) {
                return None;
            }
            let name = line.split_once('(')?.0.split_whitespace().last()?;
            let pos = names.get(name)?;
            Some((i + 1, pos.line, pos.column))
        })
        .collect()
}

#[cfg(feature = "ts")]
fn declaration_file(project: &Project<'_>, source: &str) -> Value {
    json!({"source":source,"mappings":declarations(project, source)})
}
