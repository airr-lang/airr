mod backends;
mod correlation;
mod coupled;
mod disk;
mod invariant;
mod lp;
mod matrix;
mod optimal;
mod program;
mod spectral;
mod squares;

use backends::{BACKENDS, Backend};
use lp::Problem;
use std::{
    env,
    io::{self, Write},
    path::Path,
    process::{Command, Output, Stdio},
};

fn checked<'a>(output: &Output, goals: impl IntoIterator<Item = &'a str>) -> io::Result<()> {
    let report = String::from_utf8_lossy(&output.stderr);
    if output.status.success()
        && goals.into_iter().all(|name| {
            report.lines().any(|line| {
                line.starts_with("axioms ")
                    && line.contains(&format!(r#""root":"{name}""#))
                    && line.contains(r#""status":"checked""#)
                    && line.contains(r#""policy":"airr-strict""#)
                    && line.contains(r#""used":[]"#)
            })
        })
    {
        return Ok(());
    }
    let errors: Vec<_> = report
        .lines()
        .filter(|line| !line.starts_with("axioms "))
        .collect();
    Err(io::Error::other(format!(
        "strict proof check failed\n{}",
        errors.join("\n")
    )))
}

// The standalone commands check the actual numerals they report, in the
// same strict project as the examples and without a search worker.
fn check_source(airr: &Path, name: &str, source: String) -> io::Result<()> {
    check_goals(airr, &[name], &source)
}

fn check_goals(airr: &Path, names: &[&str], source: &str) -> io::Result<()> {
    let mut child = Command::new(airr.canonicalize()?)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("examples"))
        .args(["--server=off", "check", "--offline", "--proof-report", "-"])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let sent = child.stdin.take().unwrap().write_all(source.as_bytes());
    let output = child.wait_with_output()?;
    sent?;
    checked(&output, names.iter().copied())
}

fn backend() -> io::Result<&'static Backend> {
    let choice = match env::var("AIRR_PROOF_SOLVER") {
        Err(env::VarError::NotPresent) => env::var("AIRR_LP_SOLVER"),
        value => value,
    };
    match choice {
        Ok(name) => BACKENDS.iter().find(|b| name == b.name).ok_or_else(|| {
            io::Error::other(format!(
                "proof backend {name} is unavailable, built with {:?}",
                BACKENDS.iter().map(|b| b.name).collect::<Vec<_>>()
            ))
        }),
        Err(env::VarError::NotPresent) => Ok(&BACKENDS[0]),
        Err(error) => Err(io::Error::other(error)),
    }
}

fn coefficient(arg: &std::ffi::OsStr) -> io::Result<i64> {
    arg.to_str()
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| io::Error::other("expected an integer coefficient"))
}

fn main() -> io::Result<()> {
    if BACKENDS.is_empty() {
        return Err(io::Error::other(
            "enable a solver feature: clarabel, feasible, mosek or symplex",
        ));
    }
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let Some((flag, rest)) = args.split_first() {
        let usage = || {
            io::Error::other(
                "usage: proof-optimization [--program|--emit-program KIND SHAPE C [eq|le|ge B A]... AIRR | --disk A B AIRR | --socp A B AIRR | --invariant A B C E D AIRR | --optimal A B S C D T U V AIRR | --sdp-optimal U V A B C AIRR | --sdp3|--emit-sdp3 D1 D2 D3 C12 C13 C23 AIRR | --sdp4|--emit-sdp4 C (B A)x4 AIRR | --sdp4-mixed|--emit-sdp4-mixed C [eq|le|ge B A]... AIRR]",
            )
        };
        let flag = flag.to_str().ok_or_else(usage)?;
        if matches!(flag, "--program" | "--emit-program") {
            let [kind, shape, data @ .., airr] = rest else {
                return Err(io::Error::other(
                    "expected (lp rri... | soc dimension | psd order) cost rows AIRR",
                ));
            };
            let values = data
                .iter()
                .map(|s| s.to_str().ok_or_else(usage))
                .collect::<io::Result<Vec<_>>>()?;
            return program::Model::parse(
                kind.to_str().ok_or_else(usage)?,
                shape.to_str().ok_or_else(usage)?,
                &values,
            )?
            .prove(backend()?, Path::new(airr), flag == "--emit-program");
        }
        if matches!(flag, "--sdp4-mixed" | "--emit-sdp4-mixed") {
            let (path, data) = rest.split_last().ok_or_else(usage)?;
            let data = data
                .iter()
                .enumerate()
                .map(|(i, arg)| {
                    if i < 10 || !(i - 10).is_multiple_of(12) {
                        return coefficient(arg);
                    }
                    match arg.to_str() {
                        Some("eq") => Ok(0),
                        Some("le") => Ok(1),
                        Some("ge") => Ok(-1),
                        _ => Err(io::Error::other(
                            "expected eq, le or ge before each trace row",
                        )),
                    }
                })
                .collect::<io::Result<Vec<_>>>()?;
            return coupled::Coupled::parse_mixed(&data)?.prove(
                backend()?,
                Path::new(path),
                flag == "--emit-sdp4-mixed",
            );
        }
        if matches!(
            flag,
            "--disk"
                | "--socp"
                | "--invariant"
                | "--optimal"
                | "--sdp-optimal"
                | "--sdp3"
                | "--emit-sdp3"
                | "--sdp4"
                | "--emit-sdp4"
        ) {
            let (path, data) = rest.split_last().ok_or_else(usage)?;
            let data = data
                .iter()
                .map(|arg| coefficient(arg))
                .collect::<io::Result<Vec<_>>>()?;
            let airr = Path::new(path);
            return match flag {
                "--disk" => disk::Disk::parse(&data)?.prove(backend()?, airr),
                "--socp" => disk::Disk::parse(&data)?.prove_cone(backend()?, airr),
                "--sdp-optimal" => spectral::Spectral::parse(&data)?.prove(backend()?, airr),
                "--sdp3" | "--emit-sdp3" => correlation::Correlation::parse(&data)?.prove(
                    backend()?,
                    airr,
                    flag == "--emit-sdp3",
                ),
                "--sdp4" | "--emit-sdp4" => {
                    coupled::Coupled::parse(&data)?.prove(backend()?, airr, flag == "--emit-sdp4")
                }
                "--invariant" => invariant::Invariant::parse(&data)?.prove(backend()?, airr),
                _ => optimal::LinearProgram::parse(&data)?.prove(backend()?, airr),
            };
        }
        return Err(usage());
    }
    let backend = backend()?;
    airr_host_std::proof_search::serve_vectors_and_bytes(
        |input| match input {
            [-10, width @ 1..=254, data @ ..] => lp::farkas(backend, *width as usize, data),
            [-9, data @ ..] => spectral::Spectral::parse(data)?.search(backend),
            [-8, data @ ..] => disk::Disk::parse(data)?.search_cone(backend),
            [-7, data @ ..] => optimal::LinearProgram::parse(data)?.search(backend),
            [-6, data @ ..] => invariant::Invariant::parse(data)?.search(backend),
            [-5, data @ ..] => disk::Disk::parse(data)?.search(backend),
            [-4, data @ ..] => {
                squares::Quadratic::constrained(data)?.search(backend, squares::Mode::configured()?)
            }
            [-3, data @ ..] => {
                squares::Quadratic::quartic(data)?.search(backend, squares::Mode::configured()?)
            }
            [-1, data @ ..] => {
                squares::Quadratic::parse(data)?.search(backend, squares::Mode::configured()?)
            }
            _ => Problem::parse(input)?.search(backend),
        },
        |format, data| lp::search_matrix(backend, format, data),
    )
}
