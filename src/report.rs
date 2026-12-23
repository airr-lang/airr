//! Shared diagnostic records. Only suggest an edit if the
//! original token in the checked snapshot matches the checker's spelling.
use crate::{diagnostic::Diagnostic, parser};
use serde_json::json;

#[cfg(feature = "compiler")]
pub(crate) fn emit(error: &Diagnostic, entry: &str, text: Option<&str>) -> std::process::ExitCode {
    println!("{}", record(error, entry, text));
    std::process::ExitCode::FAILURE
}

pub(crate) fn record(error: &Diagnostic, entry: &str, text: Option<&str>) -> serde_json::Value {
    let details = error.details.as_deref();
    let spelling = details.and_then(|d| d.spelling.as_ref());
    let mismatch = details.and_then(|d| d.mismatch.as_ref());
    let code = match error.kind.as_str() {
        "NameError" if spelling.is_some() => "name.undeclared",
        "TypeError" if mismatch.is_some() => "type.mismatch",
        "NameError" => "name.invalid",
        "TypeError" => "type.invalid",
        "ShapeError" => "shape.invalid",
        "BorrowError" => "borrow.invalid",
        "ParseError" | "SyntaxError" => "syntax.invalid",
        "VerificationError" => "verification.failed",
        "IoError" => "io.failed",
        "PackageError" => "package.invalid",
        "PluginError" => "plugin.failed",
        _ => "check.failed",
    };
    let file = error.file.as_deref().unwrap_or(entry);
    let mut record = json!({
        "version":1,"code":code,"kind":error.kind,"severity":"error","file":file,
        "message":error.message,"related":details.map_or(&[][..],|d| d.related.as_slice()),
        "suggestions":[],
    });
    let insertion = details.is_some_and(|d| d.insertion);
    if let Some(hint) = details.and_then(|d| d.proof_worker.as_ref()) {
        record["proof_worker"] = json!(hint);
        record["proof_worker"]["option"] = json!(hint.option());
    }
    if let Some(search) = details.and_then(|d| d.proof_search.as_ref()) {
        record["proof_search"] = json!(search);
    }
    if let Some(state) = details.and_then(|d| d.proof_state.as_ref()) {
        record["proof_state"] = json!(state);
        if insertion {
            record["insertion"] = json!(true);
        }
    }
    if !matches!(
        error.kind.as_str(),
        "IoError" | "PluginError" | "CompilerError"
    ) {
        record["line"] = json!(error.pos.line);
        record["column"] = json!(error.pos.column);
        if file == entry
            && let Some(source) = text
            && let Some(token) = parser::spans(source, 1).find(|t| t.pos == error.pos)
        {
            record["byte_start"] = json!(token.range.start);
            record["byte_end"] = if insertion {
                json!(token.range.start)
            } else {
                json!(token.range.end)
            };
            if let Some((old, replacements)) = spelling
                && source[token.range.clone()] == *old
            {
                record["message"] = json!(format!("{old} is not declared"));
                record["suggestions"] = json!(
                    replacements
                        .iter()
                        .map(|replacement| json!({
                            "old":old,"replacement":replacement,"applicability":"review",
                            "byte_start":token.range.start,"byte_end":token.range.end
                        }))
                        .collect::<Vec<_>>()
                );
            }
        }
    }
    if let Some((constraint, expected, actual)) = mismatch {
        record["constraint"] = json!(constraint);
        record["expected"] = json!(expected);
        record["actual"] = json!(actual);
    }
    record
}
