//! Generate from the open buffer, without creating an output directory or a Cargo project.
#[cfg(feature = "lsp")]
pub(crate) mod request;

use super::{Emission, Kind, Lowering, Project, Purpose, check, generate, source_map};
#[cfg(feature = "lsp")]
use {
    super::{Cfg, directory},
    crate::{cfg::RewriteMode, modules::RustInputs},
    std::path::Path,
};

#[cfg(feature = "lsp")]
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
pub struct Preview {
    pub rust: String,
    pub actual: &'static str,
    // Source and generated lines are one-based, like CLI location comments.
    pub mappings: Vec<(usize, usize, usize)>,
}

#[cfg(feature = "lsp")]
fn open<'a>(
    path: &Path,
    text: &str,
    arena: &'a typed_arena::Arena<String>,
    cfg: &'a Cfg,
    workspace: &'a crate::workspace::Inputs<'a>,
    module: bool,
) -> Result<Project<'a>, String> {
    let name = path.to_string_lossy();
    Project::open_with_cargo(
        path,
        Some(text.into()),
        name.to_string(),
        arena,
        false,
        cfg,
        RustInputs::Workspace {
            inputs: workspace,
            module,
        },
    )
    .map_err(|e| e.at(&name))
}

#[cfg(feature = "lsp")]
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
    let mut project = open(path, text, &arena, &cfg, workspace, options.module)?;
    if options.module {
        return Ok(mapped(
            &project,
            directory::standalone(&project, &name)?,
            "module",
        ));
    }
    project.record_native_calls = true;
    let checked = check::check_file(&project, 0, None).map_err(|e| e.at(&name))?;
    program(&project, checked.as_ref(), options.lowering).map_err(|e| e.at(&name))
}

pub(crate) fn program(
    project: &Project<'_>,
    program: Option<&check::Checked>,
    lowering: Lowering,
) -> Result<Preview, crate::diagnostic::Diagnostic> {
    let source = generate(
        project,
        program,
        "airr_run",
        &[],
        None,
        Kind::Exe,
        lowering,
        Purpose::Source,
    )?;
    let actual = match (program, source.lowering) {
        (None, Emission::Checked) => "empty",
        (_, Emission::Structured) => "structured",
        (_, Emission::Mixed) => "mixed",
        (_, Emission::Checked) => "checked",
    };
    Ok(mapped(project, source.rust, actual))
}

fn mapped(project: &Project<'_>, rust: String, actual: &'static str) -> Preview {
    let mut mappings = Vec::new();
    let rendered = source_map::render(project, &rust, |generated, file, line, column| {
        if file == project.modules[0].artifact_source.as_ref() {
            mappings.push((generated, line, column));
        }
    });
    Preview {
        rust: rendered.into_owned(),
        actual,
        mappings,
    }
}
