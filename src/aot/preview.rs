//! Generate from the open buffer, without creating an output directory or a Cargo project.
use super::{Kind, Lowering, Project, check, generate, source_map};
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
        false,
    )?;
    let actual = match (program, source.lowering) {
        (None, _) => "empty",
        (_, Lowering::Structured) => "structured",
        _ => "checked",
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
