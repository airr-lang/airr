//! Check, run, test or translate AirR source with the embedded libraries.
//! The caller owns the source and receives diagnostics without any terminal I/O.
use crate::{
    cfg::Cfg,
    check::{self, Checked},
    diagnostic::{Diagnostic, Position},
    modules::Project,
    report,
};

pub(crate) const ENTRY: &str = "main.airr";
#[cfg(feature = "compiler")]
pub use crate::aot::export_strict_proofs;
const MAX_SOURCE_BYTES: usize = 256 * 1024;

#[derive(Debug, serde::Serialize)]
pub struct Report {
    pub stdout: String,
    /// Same diagnostic record as `airr check --diagnostics=jsonl`.
    pub diagnostic: Option<serde_json::Value>,
}

fn project<T>(
    source: &str,
    testing: bool,
    action: impl FnOnce(&mut Project<'_>) -> Result<T, Diagnostic>,
) -> Result<T, Diagnostic> {
    configured_project(source, testing, Cfg::single_file(), action)
}

pub(crate) fn configured_project<T>(
    source: &str,
    testing: bool,
    cfg: Cfg,
    action: impl FnOnce(&mut Project<'_>) -> Result<T, Diagnostic>,
) -> Result<T, Diagnostic> {
    if source.len() > MAX_SOURCE_BYTES {
        return Err(Diagnostic::new(
            "LimitError",
            Position::START,
            "single-file source exceeds 256 KiB",
        ));
    }
    let arena = typed_arena::Arena::new();
    let mut project = Project::single_file(source, &arena, &cfg, testing)?;
    let value = action(&mut project)?;
    project
        .contracts
        .borrow()
        .finish(&project)
        .map_err(|why| Diagnostic::new("VerificationError", Position::START, why))?;
    Ok(value)
}

fn checked(source: &str) -> Result<Option<Checked>, Diagnostic> {
    project(source, false, |p| check::check_file(p, 0, None))
}

fn result(source: &str, stdout: String, error: Option<Diagnostic>) -> Report {
    let text = (source.len() <= MAX_SOURCE_BYTES).then_some(source);
    Report {
        stdout,
        diagnostic: error.map(|e| report::record(&e, ENTRY, text)),
    }
}

/// Validate all declarations, proofs and script statements, without execution.
pub fn check(source: &str) -> Report {
    result(source, String::new(), checked(source).err())
}

/// Check the complete source, then execute the supported instructions.
/// Keep lines already printed if a later instruction fails.
pub fn run(source: &str) -> Report {
    let mut stdout = String::new();
    let outcome = checked(source).and_then(|program| match program {
        Some(program) => check::interpret(&program, &mut stdout),
        None => Ok(()),
    });
    result(source, stdout, outcome.err())
}

#[derive(serde::Serialize)]
pub struct RustReport {
    #[serde(flatten)]
    pub preview: Option<crate::aot::Preview>,
    pub diagnostic: Option<serde_json::Value>,
}

/// Generate Rust for the same in-memory source and target used by check and run.
pub fn preview(source: &str) -> RustReport {
    let outcome = project(source, false, |p| {
        p.record_native_calls = true;
        let program = check::check_file(p, 0, None)?;
        crate::aot::preview::program(p, program.as_ref(), crate::aot::Lowering::Auto)
    });
    match outcome {
        Ok(preview) => RustReport {
            preview: Some(preview),
            diagnostic: None,
        },
        Err(error) => RustReport {
            preview: None,
            diagnostic: result(source, String::new(), Some(error)).diagnostic,
        },
    }
}

#[derive(Debug, PartialEq, Eq, serde::Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TestStatus {
    Passed,
    Failed,
    Ignored,
    Unsupported,
    NotRun,
}

#[derive(Debug, serde::Serialize)]
pub struct TestResult {
    pub name: String,
    pub line: usize,
    pub expected_error: Option<String>,
    pub status: TestStatus,
    #[serde(flatten)]
    pub report: Report,
}

#[derive(Debug, serde::Serialize)]
pub struct TestReport {
    pub tests: Vec<TestResult>,
    pub diagnostic: Option<serde_json::Value>,
}

/// Each test gets its own script bindings, interpreter, output and step budget.
/// A failure during setup cannot satisfy an expected error from the test body.
pub fn test(source: &str) -> TestReport {
    let outcome = project(source, true, |p| {
        let mut tests = Vec::new();
        // Bound output across the whole request, including repeated setup.
        let mut stdout = String::new();
        for (index, module) in p.modules.iter().enumerate().filter(|(_, m)| m.owned) {
            for case in &module.file.tests {
                let name = match module
                    .name
                    .strip_prefix(ENTRY)
                    .unwrap_or(&module.name)
                    .trim_start_matches('.')
                {
                    "" => case.name.to_owned(),
                    prefix => format!("{prefix}::{}", case.name),
                };
                let start = stdout.len();
                let (status, error) = if case.ignored {
                    (TestStatus::Ignored, None)
                } else {
                    let mut ran = false;
                    let result = check::check_file(p, index, Some(case)).and_then(|program| {
                        if let Some(program) = program {
                            ran = true;
                            check::interpret(&program, &mut stdout)?;
                        }
                        Ok(())
                    });
                    match (result, case.expected_error) {
                        (Err(e), _) if e.kind == "BackendError" => {
                            (TestStatus::Unsupported, Some(e))
                        }
                        (Err(e), _) if !ran => (TestStatus::NotRun, Some(e)),
                        (Err(e), Some(kind)) if e.test_body_error && e.kind == kind => {
                            (TestStatus::Passed, None)
                        }
                        (Err(e), _) => (TestStatus::Failed, Some(e)),
                        (Ok(()), Some(kind)) => (
                            TestStatus::Failed,
                            Some(
                                Diagnostic::new(
                                    "AssertionError",
                                    case.pos,
                                    format!("expected {kind}, test completed successfully"),
                                )
                                .in_file(&module.source),
                            ),
                        ),
                        (Ok(()), None) => (TestStatus::Passed, None),
                    }
                };
                tests.push(TestResult {
                    name,
                    line: case.pos.line,
                    expected_error: case.expected_error.map(str::to_owned),
                    status,
                    report: result(source, stdout[start..].to_owned(), error),
                });
            }
        }
        Ok(tests)
    });
    match outcome {
        Ok(tests) => TestReport {
            tests,
            diagnostic: None,
        },
        Err(error) => TestReport {
            tests: vec![],
            diagnostic: result(source, String::new(), Some(error)).diagnostic,
        },
    }
}
