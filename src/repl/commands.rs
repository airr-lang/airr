use super::completion::Completions;
use anyhow::{Context, Result, bail, ensure};
use rust_repl::PreparedCell;
use std::borrow::Cow;

pub(super) const HELP: &str = "
  :dir [NAME]    List names or public members
  :help NAME     Show an AirR signature, e.g. :help json.dumps
  :type NAME     Show the static type of a live binding
  :vars          List bindings and types
  :display       Show table limits or set rows N, cols N, width N, or reset
  :drop NAME     Release a Table or Query binding
  :clear         Clear the screen, keeping bindings
  :load FILE     Run top-level statements once in this session
  :time EXPR     Evaluate once, printing the result and execution time
  :timeit EXPR   Evaluate 10 times, repeating effects, and report min/mean

Use library(std::python::prelude::*) to import common Python-style tools.";

fn split(source: &str) -> (&str, &str) {
    source
        .split_once(char::is_whitespace)
        .map_or((source, ""), |(cmd, arg)| (cmd, arg.trim()))
}

pub(super) fn query(index: Option<&Completions>, source: &str) -> Result<Option<String>> {
    if !source.starts_with(':') || source.starts_with("::") {
        return Ok(None);
    }
    let (cmd, arg) = split(source);
    let empty = Completions::default();
    let index = index.unwrap_or(&empty);
    let text = match cmd {
        ":load" | ":time" | ":timeit" | ":drop" | ":display" => return Ok(None),
        ":clear" | ":vars" => {
            ensure!(arg.is_empty(), "{cmd} takes no arguments");
            if cmd == ":clear" {
                "\x1b[2J\x1b[H".into()
            } else {
                index.variables()
            }
        }
        ":dir" => index.directory(arg)?,
        ":type" => format!("{}\n", index.binding_type(arg)?),
        ":help" => index.help(arg)?,
        _ => bail!("unknown REPL command {cmd}, use :help"),
    };
    Ok(Some(text))
}

#[derive(Clone, Copy)]
pub(crate) enum Mode {
    Eval,
    Load,
    Time,
    TimeIt,
    Drop,
    Display,
}

pub(super) fn input(source: &str) -> Result<(Mode, Cow<'_, str>)> {
    let (cmd, arg) = split(source.trim());
    match cmd {
        ":display" => Ok((Mode::Display, Cow::Borrowed(arg))),
        ":drop" => {
            ensure!(
                !arg.is_empty() && !arg.contains(char::is_whitespace),
                "usage: :drop NAME"
            );
            Ok((Mode::Drop, Cow::Borrowed(arg)))
        }
        ":load" => {
            ensure!(!arg.is_empty(), "usage: :load FILE");
            let path: Cow<'_, str> = if arg.starts_with('"') {
                serde_json::from_str(arg).context("invalid quoted filename")?
            } else {
                Cow::Borrowed(arg)
            };
            let code =
                std::fs::read_to_string(path.as_ref()).with_context(|| format!("reading {arg}"))?;
            Ok((Mode::Load, Cow::Owned(code)))
        }
        ":time" | ":timeit" => {
            ensure!(!arg.is_empty(), "usage: {cmd} EXPR");
            Ok((
                if cmd == ":time" {
                    Mode::Time
                } else {
                    Mode::TimeIt
                },
                Cow::Borrowed(arg),
            ))
        }
        _ => Ok((Mode::Eval, Cow::Borrowed(source))),
    }
}

impl Mode {
    pub(crate) const REPEATS: u32 = 10;

    pub(crate) fn timed(self) -> bool {
        matches!(self, Self::Time | Self::TimeIt)
    }

    /// The generated code runs inside the existing cell, after compilation and
    /// binding restoration. Borrow results so timing a variable cannot move it.
    pub(super) fn prepare(self, cell: &mut PreparedCell) -> Result<()> {
        match self {
            Self::Drop | Self::Display => unreachable!("command handled before compiling source"),
            Self::Eval => (),
            Self::Load => {
                if let Some(expr) = cell.expression.take() {
                    cell.statements.push_str(&format!("\nlet _ = &({expr});\n"));
                }
            }
            Self::Time | Self::TimeIt => {
                let expr = cell
                    .expression
                    .take()
                    .context("timing requires one expression")?;
                if matches!(self, Self::Time) {
                    cell.statements.push_str(&format!(
                        r#"
let __repl_start = ::std::time::Instant::now();
let __repl_value = &({expr});
::std::hint::black_box(__repl_value);
let __repl_elapsed = __repl_start.elapsed();
::std::eprintln!("elapsed: {{:?}}", __repl_elapsed);
"#
                    ));
                    cell.expression = Some("*__repl_value".into());
                } else {
                    let runs = Self::REPEATS;
                    cell.statements.push_str(&format!(
                        r#"
let mut __repl_total = ::std::time::Duration::ZERO;
let mut __repl_min = ::std::time::Duration::MAX;
for _ in 0..{runs} {{
    let __repl_start = ::std::time::Instant::now();
    ::std::hint::black_box(&({expr}));
    let __repl_elapsed = __repl_start.elapsed();
    __repl_total += __repl_elapsed;
    __repl_min = __repl_min.min(__repl_elapsed);
}}
::std::eprintln!("{runs} runs, min: {{:?}}, mean: {{:?}}", __repl_min, __repl_total / {runs});
"#
                    ));
                }
            }
        }
        Ok(())
    }
}
