//! Generate from the open buffer, without creating an output directory or a Cargo project.
use super::{Cfg, Kind, Lowering, Project, check, directory, generate, source_map};
use crate::{cfg::RewriteMode, modules::RustInputs};
use std::path::Path;

#[derive(Default, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub(crate) struct Options {
    lowering: Lowering,
    module: bool,
    release: bool,
    rewrite: Option<String>,
    compact: Option<bool>,
}

#[derive(serde::Serialize)]
pub(crate) struct Preview {
    rust: String,
    actual: &'static str,
    // Source and generated lines are one-based, like CLI location comments.
    mappings: Vec<(usize, usize, usize)>,
}

pub(crate) fn render(
    path: &Path,
    text: &str,
    options: Options,
    workspace: &crate::workspace::Inputs<'_>,
) -> Result<Preview, String> {
    let mut cfg = Cfg::editor().for_build(options.release);
    cfg.compact = options.compact;
    cfg.prefix_rewrites = options.module && options.release;
    if options.module && options.lowering != Lowering::Auto {
        return Err("A Rust module selects lowering per export".into());
    }
    if options.rewrite.is_some() && (!options.release || options.lowering == Lowering::Checked) {
        return Err("Integer rewrites require a release build with structured lowering".into());
    }
    cfg.rewrite_mode = match options.rewrite.as_deref() {
        Some("direct") => RewriteMode::Direct,
        Some("search") => RewriteMode::Search,
        Some("known") | None => RewriteMode::Known,
        _ => return Err("Expected direct, known or search".into()),
    };
    let arena = typed_arena::Arena::new();
    let name = path.to_string_lossy();
    let inputs = RustInputs::Workspace {
        inputs: workspace,
        module: options.module,
    };
    let mut project = Project::open_with_cargo(
        path,
        Some(text.into()),
        name.to_string(),
        &arena,
        false,
        &cfg,
        inputs,
    )
    .map_err(|e| e.at(&name))?;
    let (rust, actual) = if options.module {
        (directory::standalone(&project, &name)?, "module")
    } else {
        project.record_native_calls = true;
        let checked = check::check_file(&project, 0, None).map_err(|e| e.at(&name))?;
        let host = generate(
            &project,
            checked.as_ref(),
            "airr_run",
            &[],
            None,
            Kind::Exe,
            options.lowering,
            false,
        )
        .map_err(|e| e.at(&name))?;
        let actual = if checked.is_none() {
            "empty"
        } else if host.lowering == Lowering::Structured {
            "structured"
        } else {
            "checked"
        };
        (host.rust, actual)
    };
    let mut mappings = Vec::new();
    let rendered = source_map::render(&project, &rust, |generated, file, line, column| {
        if file == project.modules[0].source.as_ref() {
            mappings.push((generated, line, column));
        }
    });
    Ok(Preview {
        rust: rendered.into_owned(),
        actual,
        mappings,
    })
}
