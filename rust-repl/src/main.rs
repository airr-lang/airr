use rust_repl::{RustRepl, console};
use std::process::ExitCode;

fn main() -> ExitCode {
    match console::run(
        "rust-repl",
        ".rustrc",
        std::env::args().skip(1),
        RustRepl::with_startup,
    ) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e:#}");
            ExitCode::FAILURE
        }
    }
}
