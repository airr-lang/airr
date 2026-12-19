//! MLIR debug metadata for a Rust host build. Indices in each frame's
//! locations array are the original checked value IDs, including elided values.
use crate::modules::Project;
#[cfg(feature = "compiler")]
use crate::{check::Checked, diagnostic::Diagnostic};
#[cfg(feature = "mlir")]
use crate::check::{InlineSite, Step};
#[cfg(feature = "mlir")]
use melior::{
    Context,
    ir::{
        Attribute, Identifier, Location, Module,
        attribute::{ArrayAttribute, DictionaryAttribute, IntegerAttribute, StringAttribute},
        operation::{OperationLike, OperationMutLike, OperationPrintingFlags},
        r#type::IntegerType,
    },
};
use rustc_lexer::TokenKind;
use std::borrow::Cow;
#[cfg(feature = "mlir")]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(feature = "mlir")]
fn location<'c>(ctx: &'c Context, step: &Step) -> Location<'c> {
    fn parent<'c>(ctx: &'c Context, site: &InlineSite) -> Location<'c> {
        let loc = Location::new(ctx, &site.file, site.pos.line, site.pos.column);
        match &site.parent {
            Some(outer) => Location::call_site(loc, parent(ctx, outer)),
            None => loc,
        }
    }
    let loc = Location::new(ctx, &step.source, step.pos.line, step.pos.column);
    match &step.caller {
        Some(site) => Location::call_site(loc, parent(ctx, site)),
        None => loc,
    }
}

#[cfg(feature = "mlir")]
fn array<'c>(ctx: &'c Context, items: &[Attribute<'c>]) -> Attribute<'c> {
    ArrayAttribute::new(ctx, items).into()
}

fn marker<'a>(comment: &str, project: &'a Project<'_>) -> Option<(Cow<'a, str>, usize, usize)> {
    let (site, column) = comment
        .strip_prefix(project.marker_prefix())?
        .trim_end()
        .rsplit_once(':')?;
    let (file, line) = match site.rsplit_once(':') {
        Some((path, line)) => (Cow::Owned(serde_json::from_str::<String>(path).ok()?), line),
        None => (Cow::Borrowed(project.modules[0].artifact_source.as_ref()), site),
    };
    Some((file, line.parse().ok()?, column.parse().ok()?))
}

// Map each marker to the next Rust token. Only standalone marker comments can
// disappear. Rust strings, nested comments and the generated file header survive.
pub(super) fn render<'s>(
    project: &Project<'_>,
    rust: &'s str,
    mut record: impl FnMut(usize, &str, usize, usize),
) -> Cow<'s, str> {
    let mut output = String::new();
    let mut copied = 0;
    let mut pending = Vec::new();
    let mut offset = 0;
    let mut line_start = 0;
    let mut rust_line = 1;
    for token in rustc_lexer::tokenize(rust, rustc_lexer::FrontmatterAllowed::No) {
        let end = offset + token.len as usize;
        let spelling = &rust[offset..end];
        match token.kind {
            TokenKind::LineComment { .. } => {
                if let Some(origin) = marker(spelling, project)
                    && rust[line_start..offset].trim().is_empty()
                {
                    pending.push(origin);
                    if project.compact {
                        output.push_str(&rust[copied..line_start]);
                        copied = end + usize::from(rust[end..].starts_with('\n'));
                    }
                }
            }
            TokenKind::Whitespace | TokenKind::BlockComment { .. } => {}
            _ => {
                for (file, row, col) in pending.drain(..) {
                    record(rust_line, &file, row, col);
                }
            }
        }
        for (index, _) in spelling.match_indices('\n') {
            line_start = offset + index + 1;
            if line_start > copied {
                rust_line += 1;
            }
        }
        offset = end;
    }
    if copied == 0 {
        return Cow::Borrowed(rust);
    }
    output.push_str(&rust[copied..]);
    Cow::Owned(output)
}

#[cfg(feature = "compiler")]
pub(super) fn finish(project: &Project<'_>, rust: &mut String) {
    if project.compact && let Cow::Owned(output) = render(project, rust, |_, _, _, _| {}) {
        *rust = output;
    }
}

#[cfg(feature = "mlir")]
pub(super) fn emit(
    project: &Project<'_>,
    program: Option<&Checked>,
    rust: &str,
) -> Result<String, Diagnostic> {
    let ctx = Context::new();
    let mut module = Module::new(Location::unknown(&ctx));

    let text = |s: &str| StringAttribute::new(&ctx, s).into();
    let integer =
        |n: usize| IntegerAttribute::new(IntegerType::new(&ctx, 64).into(), n as i64).into();
    let field = |key| Identifier::new(&ctx, key);
    let mut files = BTreeSet::from([project.modules[0].source.as_ref()]);
    let mut frames = Vec::new();
    if let Some(program) = program {
        // Keep parentage and the worker/function indices used by checked calls.
        let mut pending = vec![("entry".to_string(), program)];
        while let Some((name, frame)) = pending.pop() {
            let origins = frame
                .steps
                .iter()
                .map(|s| {
                    files.insert(&s.source);
                    let mut next = s.caller.as_deref();
                    while let Some(c) = next {
                        files.insert(&c.file);
                        next = c.parent.as_deref();
                    }
                    location(&ctx, s).to_attribute()
                })
                .collect::<Vec<_>>();
            frames.push(
                DictionaryAttribute::new(
                    &ctx,
                    &[
                        (field("name"), text(&name)),
                        (field("locations"), array(&ctx, &origins)),
                    ],
                )
                .into(),
            );
            for (children, kind) in [(&frame.workers, "worker"), (&frame.functions, "fn")] {
                for (i, child) in children.iter().enumerate().rev() {
                    pending.push((format!("{name}.{kind}{i}"), child));
                }
            }
        }
    }
    let sources: BTreeMap<_, _> = project
        .modules
        .iter()
        .filter(|m| m.owned || files.contains(m.source.as_ref()))
        .map(|m| (m.source.as_ref(), m.source_text))
        .collect();
    // Only the explicit debug map joins portable markers back to local paths.
    let originals: BTreeMap<_, _> = project
        .modules
        .iter()
        .filter(|m| sources.contains_key(m.source.as_ref()))
        .map(|m| (m.artifact_source.as_ref(), m.source.as_ref()))
        .collect();
    let mut markers = Vec::new();
    let rust = render(project, rust, |rust_line, label, row, col| {
        if let Some(&file) = originals.get(label) {
            let origin = Location::new(&ctx, file, row, col).to_attribute();
            markers.push(
                DictionaryAttribute::new(
                    &ctx,
                    &[
                        (field("rust_line"), integer(rust_line)),
                        (field("source"), origin),
                    ],
                )
                .into(),
            );
        }
    });
    let sources = sources
        .into_iter()
        .map(|(path, contents)| {
            DictionaryAttribute::new(
                &ctx,
                &[(field("file"), text(path)), (field("text"), text(contents))],
            )
            .into()
        })
        .collect::<Vec<_>>();
    let mut op = module.as_operation_mut();
    op.set_attribute("airr.sources", array(&ctx, &sources));
    op.set_attribute("airr.frames", array(&ctx, &frames));
    op.set_attribute("airr.rust_lines", array(&ctx, &markers));
    // Keep line numbers tied to the exact generated revision, including when
    // a developer subsequently edits the Rust file while debugging.
    op.set_attribute("airr.rust_source", text(&rust));
    module
        .as_operation()
        .to_string_with_flags(OperationPrintingFlags::new().enable_debug_info(true, false))
        .map_err(Diagnostic::compiler)
}

#[cfg(all(feature = "compiler", not(feature = "mlir")))]
pub(super) fn emit(
    _: &Project<'_>,
    _: Option<&Checked>,
    _: &str,
) -> Result<String, Diagnostic> {
    Err(Diagnostic::compiler("MLIR debug maps require --features mlir"))
}
