use super::module_error;
use crate::{
    diagnostic::{Diagnostic, Position},
    parser::{self, SourceFile, TestCase},
};
use typed_arena::Arena;

pub(super) fn attach_doc<'a>(
    file: &mut SourceFile<'a>,
    case: TestCase<'a>,
) -> Result<(), Diagnostic> {
    for declaration in &mut file.modules {
        if (declaration.pos.line..=declaration.end_line).contains(&case.pos.line)
            && let Some(inner) = &mut declaration.inline
        {
            return attach_doc(inner, case);
        }
    }
    if file.tests.iter().any(|existing| existing.name == case.name) {
        return Err(module_error(
            case.pos,
            format!("duplicate test {}", case.name),
        ));
    }
    file.tests.push(case);
    Ok(())
}

pub(super) fn doc_tests<'a>(
    input: &str,
    arena: &'a Arena<String>,
    cfg: &crate::cfg::Cfg,
    excluded: &[std::ops::RangeInclusive<usize>],
) -> Result<Vec<TestCase<'a>>, Diagnostic> {
    let mut cases = vec![];
    let mut fence = None;
    for (index, line) in input.lines().enumerate() {
        if excluded.iter().any(|span| span.contains(&(index + 1))) {
            continue;
        }
        let comment = line.trim_start().strip_prefix("///");
        if let Some((start, active, body)) = &mut fence {
            let text = comment.ok_or_else(|| {
                module_error(
                    Position {
                        line: *start,
                        column: 1,
                    },
                    "unterminated documentation code block",
                )
            })?;
            if text.trim() == "```" {
                if *active {
                    let mut imports = vec![];
                    let body = parser::parse_from_line(
                        arena.alloc(std::mem::take(body)),
                        *start + 1,
                        cfg,
                        true,
                    )
                    .map_err(|e| e.diagnostic)
                    .and_then(|file| {
                        if file.declarations.len() != file.imports.len()
                            || file.imports.iter().any(|i| i.public || i.module_only)
                        {
                            return Err(module_error(
                                Position {
                                    line: *start,
                                    column: 1,
                                },
                                "documentation examples accept statements and use imports",
                            ));
                        }
                        imports = file.imports;
                        Ok(file.script.statements)
                    });
                    cases.push(TestCase {
                        is_async: false,
                        returns: None,
                        name: arena.alloc(format!("doc_line_{start}")),
                        pos: Position {
                            line: *start,
                            column: 1,
                        },
                        doc: true,
                        ignored: false,
                        expected_error: None,
                        imports,
                        body,
                    });
                }
                fence = None;
            } else if *active {
                body.extend(std::iter::repeat_n(
                    ' ',
                    line[..line.len() - text.len()].chars().count(),
                ));
                body.push_str(text);
                body.push('\n');
            }
        } else if let Some(lang) = comment.and_then(|s| s.trim().strip_prefix("```")) {
            let active = lang.trim() == "airr";
            fence = Some((index + 1, active, String::new()));
        }
    }
    if let Some((start, _, _)) = fence {
        return Err(module_error(
            Position {
                line: start,
                column: 1,
            },
            "unterminated documentation code block",
        ));
    }
    Ok(cases)
}
