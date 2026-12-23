//! Project drafts and single-publisher contract teams share a run archive.
mod archive;
mod client;
mod feedback;
mod harness;
mod locate;
mod model;
mod reuse;
mod server;
mod view;
mod wire;

use anyhow::{Context, Result, bail, ensure};
use model::{State, Task};
use rusqlite::{Connection, OptionalExtension, params};
use serde::{Deserialize, Serialize};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    io::{Read, Write},
    os::unix::{
        fs::{PermissionsExt, symlink},
        net::{UnixListener, UnixStream},
    },
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};
use wire::{Request, Target};

const HELP: &str = "Usage: airr galactic COMMAND
  run GOAL [--project DIR] [--file FILE] [--run-dir RUN] [--driver opencode]
      [--mode solo|native|galactic] [--workers N] [--fork] [--model PROVIDER/MODEL]
      [--target NAME]
      [--config FILE] [--spec FILE] [--prompts DIR] [--preview | --prepare]
      [--run-seconds N] [--turn-seconds N] [--run-tokens N] [--run-usd USD]
  resume RUN [--driver opencode] [--preview]
  view RUN --json | diff --run-dir RUN | apply RUN [--file FILE]...
  report RUN                  Export numeric usage, Worker intervals and check events
  query --run-dir RUN ACTION TARGET [ARGS...]
  check|test --run-dir RUN [FILE] [--target NAME] [--language airr|rust]
  check --run-dir RUN [FILE] --all-targets
  plan|preflight --run-dir RUN [FILE]
  submit --run-dir RUN [--language airr|rust]
  history --run-dir RUN | restore --run-dir RUN SNAPSHOT
  driver [opencode]
  Default is solo. --workers selects Galactic unless --mode is explicit.
  Native workers are scheduled by the CLI. Their limit is advisory.
  Token and price limits stop on observed usage. Run only trusted projects.
  serve --run-dir RUN [--spec FILE] [--config FILE] [--reuse ARCHIVE]
  events RUN [--agent ID] [--after SEQ] [--follow]
  view RUN [--no-open]
  backup RUN DEST
  reopen RUN
  finalize RUN RESULT.json
From agents/{architect,reviewer,worker-001,...}/1/
  status [--request ID] [--name NAME] | graph [ID] | history [ID]
  work [plan.json] (current assignments or the architect's draft estimates)
  read [ID] [--revision N] | checkout [--revision N] | pull
  locate FILE[:LINE:COLUMN] [--annotate] [--revision N] | confirm-use CANDIDATE...
  query goal|lemma|suggest drafts/TASK.airr:LINE:COLUMN
  query try drafts/TASK.airr:LINE:COLUMN 'STEP' ...
  scratch FILE (offline native preview of all local declarations and referenced math proofs)
  proof TASK PRIVATE_PROOF_NAME (check a private proof and its dependencies)
  helper TASK PRIVATE_FUNCTION_NAME (check a private fn and its dependencies)
  repair TASK (Architect recovery driver only, validate and publish one pending draft)
  finish '{ BODY }' (Architect only, solve the frozen entry without dispatch)
  propose PLAN.json | review FEEDBACK.md | dispatch REASON | stop REASON
  diff|check|test|submit TASK... | progress TASK working|blocked MESSAGE [--tag TAG] [--refs TAG,TAG]
  Workers may append private proof fn declarations and, on fn tasks, verified
  private fn helpers with ensures (w001_ for worker-001). Keep the assigned head.
  check skips code generation and checks referenced math proofs on demand.
  Set budget.reviews to 0 for explicit Architect dispatch after a successful composition smoke.
  request [JSON] (pass one array of strings, or omit it to read request.json)
  Example: airr galactic request '[\"check\",\"t-001\"]'
  Retry a request with --retry ID. Override the generated ID with --request-id ID.";

fn hash(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn now() -> String {
    chrono::Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Millis, true)
}
fn nonce<const N: usize>() -> Result<String> {
    let mut b = [0u8; N];
    fs::File::open("/dev/urandom")?.read_exact(&mut b)?;
    Ok(b.iter().map(|byte| format!("{byte:02x}")).collect())
}

fn read<T: serde::de::DeserializeOwned>(path: impl AsRef<Path>) -> Result<T> {
    let file = path.as_ref();
    Ok(serde_json::from_slice(
        &fs::read(file).with_context(|| file.display().to_string())?,
    )?)
}

fn write(path: impl AsRef<Path>, bytes: impl AsRef<[u8]>) -> Result<()> {
    let path = path.as_ref();
    let mut file = tempfile::NamedTempFile::new_in(path.parent().context("missing parent")?)?;
    file.write_all(bytes.as_ref())?;
    file.as_file().sync_all()?;
    file.persist(path)?;
    Ok(())
}

fn link(path: &Path, to: &Path) -> Result<()> {
    let tmp = tempfile::tempdir_in(path.parent().context("missing parent")?)?;
    let staging = tmp.path().join("link");
    symlink(to, &staging)?;
    fs::rename(staging, path)?;
    Ok(())
}

fn flag(args: &mut Vec<String>, name: &str) -> bool {
    if let Some(i) = args.iter().position(|a| a == name) {
        args.remove(i);
        true
    } else {
        false
    }
}
fn option(args: &mut Vec<String>, name: &str) -> Result<Option<String>> {
    if let Some(i) = args.iter().position(|a| a == name) {
        ensure!(i + 1 < args.len(), "missing value for {name}");
        args.remove(i);
        Ok(Some(args.remove(i)))
    } else {
        Ok(None)
    }
}

pub(crate) fn command(args: &[OsString]) -> Result<ExitCode, crate::CommandError> {
    if let [cmd, rest @ ..] = args
        && cmd == "scratch"
    {
        let [file] = rest else {
            return Err(crate::CommandError::Usage(
                "usage: airr galactic scratch FILE".into(),
            ));
        };
        // A fresh preview has no pending tasks. Check every local declaration
        // together, without a resident cache, execution or certificate output.
        let mut cfg = crate::cfg::Cfg::default();
        cfg.offline = true;
        cfg.vc = crate::cfg::VcMode::Native;
        cfg.preview.conditional = true;
        cfg.preview.used_proofs = true;
        crate::plugins::prepare(Path::new(file), &mut cfg, &Default::default())
            .map_err(|why| format!("PluginError  {why:#}"))?;
        let status = crate::script(file, None, &cfg).map_err(|why| {
            match crate::plan::brief::arithmetic_advice(why.lines().next().unwrap_or_default()) {
                Some((_, hint)) => format!("{why}\nhelp: {hint}"),
                None => why,
            }
        })?;
        if status == ExitCode::SUCCESS
            && let Ok(source) = fs::read_to_string(file)
            && let Some(name) = feedback::power_signature(&source)
        {
            eprintln!("Note for {name}. {}", crate::plan::brief::POWER_CALL);
        }
        return Ok(status);
    }
    let args = args
        .iter()
        .map(|s| {
            s.to_str()
                .map(String::from)
                .ok_or("expected UTF-8 arguments".to_string())
        })
        .collect::<Result<Vec<_>, _>>()?;
    run(args).map_err(|why| crate::CommandError::Failure(format!("Galactic: {why:#}")))
}

fn run(mut args: Vec<String>) -> Result<ExitCode> {
    if args.is_empty() || matches!(args[0].as_str(), "--help" | "-h") {
        println!("{HELP}");
        return Ok(ExitCode::SUCCESS);
    }
    let cmd = args.remove(0);
    match cmd.as_str() {
        "run" | "resume" | "apply" | "driver" | "tool" | "report" => {
            return harness::command(&cmd, args);
        }
        "diff" | "query" | "check" | "test" | "submit" | "history" | "restore" | "plan"
        | "preflight"
            if args.iter().any(|a| a == "--run-dir") =>
        {
            return harness::command(&cmd, args);
        }
        "view" if flag(&mut args, "--json") => return harness::command(&cmd, args),
        "finalize" | "reopen" if args.first().is_some_and(|p| harness::exists(Path::new(p))) => {
            return harness::command(&cmd, args);
        }
        "serve" => server::serve(args)?,
        "events" => view::events(args)?,
        "index-drafts" if args.is_empty() => model::index_drafts()?,
        "verify-proposal" if args.is_empty() => model::verify()?,
        "view" => view::serve(args)?,
        "backup" if args.len() == 2 => archive::backup(Path::new(&args[0]), Path::new(&args[1]))?,
        "reopen" | "finalize" => server::operator(&cmd, args)?,
        _ => return client::run(cmd, args),
    }
    Ok(ExitCode::SUCCESS)
}
