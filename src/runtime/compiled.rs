//! Rust entry points used by generated host crates.
use super::{Data, Frame, Host, Process, tolerance, workers};
use crate::diagnostic::{Diagnostic, Position};

#[derive(Clone, Copy)]
pub struct Source(pub &'static str, pub usize, pub usize);

impl Source {
    pub fn error(self, kind: &'static str, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new(
            kind,
            Position {
                line: self.1,
                column: self.2,
            },
            message,
        )
        .in_file(self.0)
    }
}

pub fn data(metadata: &str) -> Data {
    serde_json::from_str(metadata).expect("compiler-generated host constants")
}

pub fn run(
    data: Data,
    workers: &'static [workers::RustWorker],
    entry: workers::RustEntry,
    args: &[u64],
    exit_code: &mut u8,
) -> Result<u64, String> {
    let mut process = Process::default();
    let (mut output, mut error) = (std::io::stdout(), std::io::stderr());
    let mut frame = Frame::new(
        data,
        Host {
            process: &mut process,
            input: None,
            output: &mut output,
            error: &mut error,
        },
    );
    frame.code.rust = workers;
    let value = entry(&mut frame, args).map_err(|error| error.at("<host>"))?;
    *exit_code = frame.host.process.exit_code;
    Ok(value)
}

impl Frame<'_> {
    pub fn call(&mut self, site: usize, args: &[u64], source: Source) -> Result<u64, Diagnostic> {
        self.apply(site, args).map_err(|message| {
            self.propagated.take().unwrap_or_else(|| {
                let kind = self.data.sites[site]
                    .kernel
                    .error_kind(args.len())
                    .unwrap_or("RuntimeError");
                source.error(kind, message)
            })
        })
    }

    pub fn print(&mut self, tag: u64, bits: u64, source: Source) -> Result<u64, Diagnostic> {
        self.data
            .heap
            .write_value(self.host.output, tag, bits)
            .map_err(|e| source.error("IoError", e.to_string()))?;
        Ok(bits)
    }

    pub fn comparison_error(
        &self,
        a: (u64, u64),
        b: (u64, u64),
        different: bool,
        source: Source,
    ) -> Diagnostic {
        let actual = self.data.heap.read(a.0, a.1).expect("checked operand");
        let expected = self.data.heap.read(b.0, b.1).expect("checked operand");
        let prefix = if different {
            "expected a value different from"
        } else {
            "expected"
        };
        source.error(
            "AssertionError",
            format!("{prefix} {expected}, actual {actual}"),
        )
    }

    pub fn check_close(
        &mut self,
        a: f64,
        b: f64,
        epsilon: f64,
        relative: f64,
        source: Source,
    ) -> Result<u64, Diagnostic> {
        if tolerance::check_close(self, a, b, epsilon, relative) != 0 {
            return Ok(0);
        }
        Err(source.error(
            "AssertionError",
            self.detail.take().expect("tolerance error"),
        ))
    }

    pub fn check_ulps(
        &mut self,
        a: f64,
        b: f64,
        ulps: i64,
        source: Source,
    ) -> Result<u64, Diagnostic> {
        if tolerance::check_ulps(self, a, b, ulps) != 0 {
            return Ok(0);
        }
        Err(source.error(
            "AssertionError",
            self.detail.take().expect("tolerance error"),
        ))
    }
}

pub fn promote(value: i64, source: Source) -> Result<f64, Diagnostic> {
    crate::host_std::exact_f64(value).ok_or_else(|| {
        source.error(
            "PrecisionLossError",
            "i64 cannot be represented exactly as f64",
        )
    })
}
