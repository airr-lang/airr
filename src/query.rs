//! Read-only CLI queries. The local and resident paths run the same request,
//! with disk inputs only. Formatting and exit status belong to the client.
mod execute;
mod goal;
mod search;
mod steps;
use crate::{CommandError, server, workspace::Cache};
pub(crate) use goal::GoalQuery;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{ffi::OsString, path::PathBuf, process::ExitCode, rc::Rc};

const HELP: &str = "Usage: airr query COMMAND TARGET [--root DIR] [--limit N] [--json|--jsonl]
  outline FILE              List declarations and signatures
  search NAME               Find workspace symbols, best matches first
  inspect LOCATION|NAME     Show types, bounds, definition and implementations
  type LOCATION|NAME        Show inferred types and signatures
  goal LOCATION             Show proof goals before a step or at a contract check
  goal FILE --target NAME   Find the first failing goal or plan() in a single body
  try LOCATION 'STEP' ...   Try each step independently at the same saved position
  trace LOCATION|FILE       Trace proof steps, failed alternatives and rollbacks
  lemma LOCATION            Find theorems matching the current proof goal
  suggest LOCATION          Replay candidate steps and list their remaining goals
  def LOCATION|NAME         Find the declaration
  refs LOCATION|NAME        Find references, excluding the declaration
  impl LOCATION|NAME        Find trait implementations and possible dispatch targets

LOCATION is FILE:LINE:COLUMN, counting Unicode characters from 1.
goal, try, lemma and suggest select the preceding step on that line, or the first if before all steps.
At the closing } of an unfinished proof or branch, they use the goal after its last step.
Use --plan on these four queries for conditional feedback with unfinished plan() peers.
Use --target NAME to inspect a single body assuming the other functions' contracts.
For goal, --brief prints compact JSON with source and selected facts. Omit it for full output.
No failing goal means not_found. A conditional query never certifies the file.
try preserves argument order. Check each outcome and after.goals before editing.
trace follows the enclosing proof or all proofs in the supplied file.
Names match declarations exactly except in search. Ambiguity returns candidates.
The workspace defaults to the current directory. Files are relative to the caller.
Reads saved source only. --limit defaults to 50. Use --server=off to bypass the service.
Exit 0 for a result (including no matches), 1 for a read failure, 2 for invalid usage.";

#[derive(Clone, Copy, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Action {
    Outline,
    Search,
    Inspect,
    Type,
    Goal,
    Try,
    Trace,
    Lemma,
    Suggest,
    Def,
    Refs,
    Impl,
}

impl Action {
    fn proof_search(self) -> bool {
        matches!(self, Self::Lemma | Self::Suggest)
    }
}

#[derive(Clone, Serialize, Deserialize)]
enum Target {
    File(PathBuf),
    Position(PathBuf, usize, usize),
    Name(String),
}

#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct Request {
    action: Action,
    target: Target,
    root: PathBuf,
    cwd: PathBuf,
    limit: usize,
    #[serde(default)]
    plan: bool,
    #[serde(default)]
    plan_target: Option<String>,
    #[serde(default)]
    brief: bool,
    #[serde(default)]
    steps: Vec<String>,
}

#[derive(PartialEq)]
enum Format {
    Text,
    Brief,
    Json,
    Lines,
}

fn parse(args: &[OsString]) -> Result<(Request, Format), CommandError> {
    use CommandError::Usage;
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let mut args = args.iter().map(|arg| {
        arg.to_str()
            .ok_or_else(|| Usage("query expects UTF-8".into()))
    });
    let action = match args.next().transpose()? {
        Some("outline") => Action::Outline,
        Some("search") => Action::Search,
        Some("inspect") => Action::Inspect,
        Some("type") => Action::Type,
        Some("goal") => Action::Goal,
        Some("try") => Action::Try,
        Some("trace") => Action::Trace,
        Some("lemma") => Action::Lemma,
        Some("suggest") => Action::Suggest,
        Some("def") => Action::Def,
        Some("refs") => Action::Refs,
        Some("impl") => Action::Impl,
        _ => return Err(Usage(HELP.into())),
    };
    let mut format = Format::Text;
    let mut limit = 50;
    let mut root = None;
    let mut operand = None;
    let mut steps = Vec::new();
    let mut plan = false;
    let mut plan_target = None;
    while let Some(arg) = args.next().transpose()? {
        let mut next = || {
            args.next()
                .transpose()?
                .ok_or_else(|| Usage(format!("{arg} needs a value")))
        };
        match arg {
            "--target"
                if plan_target.is_none()
                    && (matches!(action, Action::Goal | Action::Try) || action.proof_search()) =>
            {
                let name = next()?;
                if name.starts_with('-') || name.is_empty() {
                    return Err(Usage("expected a target name".into()));
                }
                plan = true;
                plan_target = Some(name.to_owned());
            }
            "--plan" if matches!(action, Action::Goal | Action::Try) || action.proof_search() => {
                plan = true;
            }
            "--json" if format == Format::Text => format = Format::Json,
            "--brief" if action == Action::Goal && format == Format::Text => format = Format::Brief,
            "--jsonl" if format == Format::Text => format = Format::Lines,
            "--root" => root = Some(cwd.join(next()?)),
            "--limit" => {
                limit = next()?
                    .parse()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or_else(|| Usage("expected a positive --limit".into()))?
            }
            "--symbol"
                if operand.is_none()
                    && !matches!(
                        action,
                        Action::Outline
                            | Action::Goal
                            | Action::Try
                            | Action::Trace
                            | Action::Lemma
                            | Action::Suggest
                    ) =>
            {
                operand = Some(next()?)
            }
            value if !value.starts_with('-') && operand.is_none() => operand = Some(value),
            value if action == Action::Try && !value.starts_with('-') => {
                steps.push(value.to_owned())
            }
            _ => return Err(Usage(format!("Unexpected query argument {arg}\n{HELP}"))),
        }
    }
    let arg = operand
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| Usage(HELP.into()))?;
    if action == Action::Try && (steps.is_empty() || steps.iter().any(|s| s.trim().is_empty())) {
        return Err(Usage(
            "try expects FILE:LINE:COLUMN and one or more quoted proof steps".into(),
        ));
    }
    let auto_goal = action == Action::Goal && plan_target.is_some() && !arg.contains(':');
    let target = if action == Action::Outline
        || (action == Action::Trace && !arg.contains(':'))
        || auto_goal
    {
        let file = cwd.join(arg);
        if auto_goal && root.is_none() && !file.starts_with(&cwd) {
            root = file.parent().map(PathBuf::from);
        }
        Target::File(file)
    } else if action != Action::Search && arg.contains(':') {
        let invalid = || Usage("expected FILE:LINE:COLUMN with positive line and column".into());
        let mut parts = arg.rsplitn(3, ':');
        let mut number = || {
            parts
                .next()
                .and_then(|s| s.parse::<usize>().ok())
                .filter(|&n| n > 0)
                .ok_or_else(invalid)
        };
        let column = number()?;
        let line = number()?;
        let file = cwd.join(parts.next().filter(|s| !s.is_empty()).ok_or_else(invalid)?);
        if root.is_none() && !file.starts_with(&cwd) {
            root = file.parent().map(PathBuf::from);
        }
        Target::Position(file, line, column)
    } else if matches!(action, Action::Goal | Action::Try) || action.proof_search() {
        return Err(Usage("expected FILE:LINE:COLUMN".into()));
    } else {
        Target::Name(arg.into())
    };
    let root = root.unwrap_or_else(|| cwd.clone());
    if !root.is_dir() {
        return Err(format!("Workspace not found: {}", root.display()).into());
    }
    Ok((
        Request {
            action,
            target,
            root,
            cwd,
            limit,
            plan,
            plan_target,
            brief: format == Format::Brief,
            steps,
        },
        format,
    ))
}

pub(crate) fn command(args: &[OsString], mode: server::Mode) -> Result<ExitCode, CommandError> {
    if matches!(args, [a] if a=="--help" || a=="-h") {
        println!("{HELP}");
        return Ok(ExitCode::SUCCESS);
    }
    let (request, format) = parse(args)?;
    let mut output = server::query(mode, &request).unwrap_or_else(|| {
        let cache = Rc::new(Cache::default());
        cache.configure(None);
        request.execute(cache)
    })?;
    if request.plan {
        output["conditional"] = serde_json::json!(true);
        if let Some(name) = &request.plan_target {
            output["target"] = serde_json::json!(name);
        }
        if format == Format::Text {
            println!("Conditional plan preview");
        }
    }
    if matches!(format, Format::Json | Format::Brief) {
        println!("{output}");
    } else {
        let results = output.as_object_mut().unwrap().remove("results").unwrap();
        let rows = results.as_array().unwrap();
        if format == Format::Lines {
            if rows.is_empty() {
                output["result"] = Value::Null;
                println!("{output}");
            }
            for row in rows {
                output["result"] = row.clone();
                println!("{output}");
            }
        } else if matches!(
            request.action,
            Action::Try | Action::Trace | Action::Suggest
        ) {
            for row in rows {
                print_step(row, request.action == Action::Trace);
            }
            if let Some(message) = output["diagnostic"]["message"].as_str()
                && !rows
                    .iter()
                    .any(|r| r["error"].as_str().is_some_and(|s| message.ends_with(s)))
            {
                println!("  {message}");
            }
            if output["incomplete"] == true {
                println!("incomplete");
            } else if rows.is_empty() {
                println!("not_found");
            }
            if output["truncated"] == true {
                println!("truncated");
            }
        } else {
            for row in rows {
                print_row(row, "");
            }
            if let Some(message) = output["diagnostic"]["message"].as_str() {
                println!("  {message}");
            }
            if rows.is_empty()
                || output["status"] != "ok"
                || output["incomplete"] == true
                || output["truncated"] == true
            {
                println!(
                    "{}{}{}",
                    output["status"].as_str().unwrap(),
                    if output["incomplete"] == true {
                        " (incomplete)"
                    } else {
                        ""
                    },
                    if output["truncated"] == true {
                        " (truncated)"
                    } else {
                        ""
                    }
                );
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn print_step(row: &Value, trace: bool) {
    let get = |key: &str| row[key].as_str().unwrap_or_default();
    let step = row["step"].as_str().unwrap_or_else(|| get("kind"));
    print!(
        "{}:{}:{}  {}  #{}  alternative {}  {step}  [{}]",
        get("file"),
        row["line"],
        row["column"],
        get("name"),
        row["index"],
        row["alternative"],
        get("outcome")
    );
    for key in ["before", "after"] {
        if let Some(value) = row.get(key)
            && let Ok(mut state) =
                serde_json::from_value::<airr_proof_ir::ProofState>(value.clone())
        {
            if trace {
                state.locals.clear();
                state.suggestions.clear();
            }
            if state.goals.is_empty() && !state.truncated {
                print!("\n  {key}  no goals");
            } else {
                print!("\n  {key}{state}");
            }
        }
    }
    print_search(row);
    // A traced search already prints the failure and its remaining goals.
    let search = &row["proof_search"];
    if let Some(message) = row["error"].as_str()
        && !(search["trace"].is_string() && search["reason"].is_string())
    {
        print!("\n  {message}");
    }
    println!();
}

fn print_search(row: &Value) {
    let Some(search) = row.get("proof_search") else {
        return;
    };
    if let Some(log) = search["trace"].as_str() {
        print!("\n{}", log.trim_end());
    } else {
        print!(
            "\n  search  nodes={} attempts={} cache_hits={}",
            search["nodes"], search["attempts"], search["cache_hits"]
        );
        if let (Some(tree), Some(total)) =
            (search["search_ns"].as_u64(), search["tactic_ns"].as_u64())
        {
            print!(
                " peak_bytes={} search_ns={tree} tactic_ns={total}",
                search["peak_bytes"]
            );
        }
    }
    if let Some(script) = search["suggestion"].as_str() {
        print!("\n  try {script}");
    }
}

fn print_row(row: &Value, prefix: &str) {
    let get = |key: &str| row[key].as_str().unwrap_or_default();
    if get("kind") == "theorem" && row["premises"].is_array() {
        println!("{}  {}  [{}]", get("name"), get("type"), get("source"));
        for premise in row["premises"].as_array().unwrap() {
            println!("  ⊢ {}", premise.as_str().unwrap_or_default());
        }
        return;
    }
    print!(
        "{prefix}{}:{}:{}  {} {}",
        get("file"),
        row["line"],
        row["column"],
        get("kind"),
        get("name")
    );
    if let Some(types) = row["types"].as_array().filter(|ts| !ts.is_empty()) {
        print!(
            "  {}",
            types
                .iter()
                .filter_map(Value::as_str)
                .collect::<Vec<_>>()
                .join(" | ")
        );
    }
    if let Some(s) = row["signature"].as_str() {
        print!("  {s}");
    }
    if let Some(s) = row["implementation"].as_str() {
        print!("  [{s}]");
    }
    if let Some(value) = row.get("proof_state")
        && let Ok(state) = serde_json::from_value::<airr_proof_ir::ProofState>(value.clone())
    {
        print!("{state}");
    }

    print_search(row);
    println!();
    if let Some(bounds) = row["bounds"].as_array() {
        println!(
            "  bounds  {}",
            bounds
                .iter()
                .filter_map(Value::as_str)
                .collect::<Vec<_>>()
                .join(" + ")
        );
    }
    if row["definition"].is_object() {
        print_row(&row["definition"], "  def  ");
    }
    if let Some(sites) = row["implementations"].as_array() {
        for site in sites {
            print_row(site, "  impl  ");
        }
    }
}
