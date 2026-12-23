//! Read-only library lookups and isolated AirR probes in a Worker seat.
//! None of these declarations enter the frozen source or the proof ledger.
use super::*;

pub fn scratch_path(name: &str) -> Result<PathBuf> {
    let stem = name.strip_suffix(".airr").context("expected NAME.airr")?;
    ensure!(
        !stem.is_empty()
            && stem.len() <= 128
            && stem
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-')),
        "invalid probe name"
    );
    tree::path(&std::env::current_dir()?, &format!("scratch/{name}"))
}

fn scratch(args: &[String], query: bool) -> Result<Json> {
    let (op, file, location) = match (query, args) {
        (false, [name]) => ("check", name.as_str(), None),
        (true, [op, at]) if matches!(op.as_str(), "goal" | "lemma") => {
            let mut parts = at.split(':');
            let name = parts
                .next()
                .and_then(|n| n.strip_prefix("scratch/"))
                .context("expected scratch/NAME.airr")?;
            for _ in 0..2 {
                ensure!(
                    parts.next().context("missing position")?.parse::<usize>()? > 0,
                    "invalid position"
                );
            }
            ensure!(parts.next().is_none(), "unexpected location");
            (op.as_str(), name, Some(at))
        }
        _ => bail!("expected scratch NAME.airr or query goal|lemma scratch/NAME.airr:LINE:COLUMN"),
    };
    ensure!(scratch_path(file)?.is_file(), "missing scratch file");
    let path = format!("scratch/{file}");
    let start = Instant::now();
    let mut cmd = model::compiler(Path::new("."));
    if let Some(at) = location {
        cmd.args(["query", op, at, "--root", "scratch", "--json"]);
    } else {
        cmd.args(["galactic", "scratch", &path]);
    }
    let result = cmd.output()?;
    let mut report = if query && result.status.success() {
        serde_json::from_slice(&result.stdout)?
    } else {
        let text = format!(
            "{}\n{}",
            String::from_utf8_lossy(&result.stderr),
            String::from_utf8_lossy(&result.stdout)
        );
        json!({"status":if result.status.success(){"passed"}else{"failed"},"diagnostic":text.trim().chars().take(4096).collect::<String>(),"truncated":text.len()>4096})
    };
    report["scratch"] =
        json!({"file":path,"operation":op,"elapsed_ms":start.elapsed().as_millis() as u64});
    Ok(report)
}

fn exports(root: &Path) -> Result<BTreeMap<(String, String), String>> {
    let library = fs::read_to_string(root.join("lib.airr"))?;
    let exports = regex::Regex::new(r"(?ms)^pub mod (Nat|Int) \{(.*?)^\}")?;
    let use_line = regex::Regex::new(r"(?m)^    pub use crate::([\w:]+)::(\{[^}]*\}|\w+)$")?;
    let mut names = BTreeMap::new();
    for module in exports.captures_iter(&library) {
        for entry in use_line.captures_iter(&module[2]) {
            let path = format!("{}.airr", entry[1].replace("::", "/"));
            for name in entry[2].trim_matches(['{', '}']).split(',').map(str::trim) {
                names.insert(
                    (path.clone(), name.to_owned()),
                    format!("airr_math::{}::{name}", &module[1]),
                );
            }
        }
    }
    Ok(names)
}

// Suggest only actual public re-exports. Never guess an import from the
// spelling of an internal declaration.
pub fn suggestions(dir: &Path, error: &str) -> Vec<Json> {
    static UNKNOWN: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| {
        regex::Regex::new(r"unknown (?:variant|item) (\w{1,128}) in (?:airr_math[.:]+)?(Nat|Int)\b")
            .unwrap()
    });
    let Some(parts) = UNKNOWN.captures(error) else {
        return vec![];
    };
    let Some(root) = [
        "materials/shared/airr-public/airr_math/src",
        "airr_math/src",
    ]
    .iter()
    .filter_map(|p| tree::path(dir, p).ok())
    .find(|p| p.join("lib.airr").is_file()) else {
        return vec![];
    };
    let Ok(names) = exports(&root) else {
        return vec![];
    };
    let word = &parts[1];
    let prefix = format!("airr_math::{}::", &parts[2]);
    let mut candidates = Vec::new();
    for ((path, name), qualified) in names {
        if !qualified.starts_with(&prefix) || name.len().abs_diff(word.len()) > 3 {
            continue;
        }
        let mut costs: Vec<usize> = (0..=word.len()).collect();
        for (i, x) in name.bytes().enumerate() {
            let mut diagonal = std::mem::replace(&mut costs[0], i + 1);
            for (j, y) in word.bytes().enumerate() {
                let cost = (diagonal + usize::from(x != y)).min(1 + costs[j].min(costs[j + 1]));
                diagonal = std::mem::replace(&mut costs[j + 1], cost);
            }
        }
        let distance = costs[word.len()];
        if distance <= word.len().div_ceil(3).min(3) {
            candidates.push((distance, qualified, path, name));
        }
    }
    candidates.sort();
    candidates
        .into_iter()
        .filter_map(|(_, qualified, path, name)| {
            let text = fs::read_to_string(tree::path(&root, &path).ok()?).ok()?;
            let declaration = format!("pub proof fn {name}(");
            let signature = text.lines().find(|line| line.starts_with(&declaration))?;
            Some(json!({"path":qualified, "signature":signature.chars().take(180).collect::<String>()}))
        })
        .take(3)
        .collect()
}

pub(super) fn signatures(h: &Harness, args: &[String]) -> Result<Json> {
    ensure!(
        (1..=8).contains(&args.len()),
        "expected 1 to 8 signature names"
    );
    let folder = h
        .run
        .baseline
        .keys()
        .find_map(|k| k.strip_suffix("airr_math/src/lib.airr"))
        .context("missing airr_math library")?;
    let root = tree::path(&h.draft("architect"), &format!("{folder}airr_math/src"))?;
    let names = exports(&root)?;
    let key_pattern =
        regex::Regex::new(r"^(?:(?:airr_math::)?(Nat|Int)(?:::|\.))?([A-Za-z_]\w{0,127})$")?;
    let mut cache = BTreeMap::<String, Json>::new();
    let mut found = json!({});
    for key in args {
        let Some(parts) = key_pattern.captures(key) else {
            found[key] = json!({"status":"rejected","error":"expected an unqualified name or Nat:: or Int:: export"});
            continue;
        };
        let name = &parts[2];
        if !cache.contains_key(name) {
            let out = model::compiler(&root)
                .args([
                    "query", "search", name, "--root", ".", "--limit", "32", "--json",
                ])
                .output()?;
            ensure!(out.status.success(), "library search failed");
            cache.insert(name.into(), serde_json::from_slice(&out.stdout)?);
        }
        let result = &cache[name];
        let mut rows = vec![];
        for r in result["results"]
            .as_array()
            .context("invalid search result")?
        {
            if r["name"] != name || r["kind"] != "function" || !r["signature"].is_string() {
                continue;
            }
            let qualified = names.get(&(model::field(r, "file")?.into(), name.into()));
            if let Some(ns) = parts.get(1)
                && qualified != Some(&format!("airr_math::{}::{name}", ns.as_str()))
            {
                continue;
            }
            rows.push(json!({"file":r["file"],"line":r["line"],"signature":model::field(r,"signature")?.trim_end_matches("\nby"),"qualified":qualified}));
        }
        found[key] = json!({"status":if rows.is_empty(){"not_found"}else{"ok"},"results":rows,"incomplete":result["incomplete"]});
    }
    Ok(if args.len() == 1 {
        found[&args[0]].take()
    } else {
        json!({"status":"ok","by_name":found})
    })
}

pub fn run(cmd: &str, args: &[String], edits: Option<usize>) -> Result<ExitCode> {
    let h = Harness::open(PathBuf::from(std::env::var("AIRR_GALACTIC_RUN")?))?;
    let id = std::env::var("AIRR_GALACTIC_ATTEMPT")?;
    let agent: String = h.db.query_row(
        "SELECT role FROM attempts WHERE id=? AND status='running'",
        [&id],
        |r| r.get(0),
    )?;
    ensure!(
        h.run.config.frozen()
            && agent.starts_with("worker-")
            && std::env::current_dir()? == h.draft(&agent),
        "expected an active Worker"
    );
    let mut out = if cmd == "signature" {
        signatures(&h, args)?
    } else {
        scratch(args, cmd == "query")?
    };
    if let Some(count) = edits {
        out["edits_applied"] = json!(count);
    }
    if out["scratch"].is_object() {
        h.event(
            &agent,
            "scratch",
            model::field(&out, "status")?,
            &json!({"attempt":id,"scratch":out["scratch"]}),
        )?;
    }
    out["method"] = json!(cmd);
    println!("{out}");
    Ok(
        if matches!(out["status"].as_str(), Some("failed" | "rejected")) {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        },
    )
}
