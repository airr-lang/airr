//! A bounded projection of OpenCode events for the run owner's transcript.
//! Never serialize a whole tool state, provider response or environment.
use super::*;
use regex::Regex;
use std::sync::LazyLock;

static SENSITIVE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(concat!(
        r#"(?i)-----BEGIN .*PRIVATE KEY|(?:wk-|ws-|sk-|ghp_|AKIA)[\w-]{10,}|bearer\s+\S+|"#,
        r#"(?i)(?:password|authorization|token|api[_-]?key|credential|secret|env(?:ironment)?|reasoning(?:_content)?)["']?\s*[:=]|"#,
        r#"(?i)(?:^|[\s'"/\\])(?:\.env\b|\.galactic\.json|\.ssh\b|\.aws\b|opencode\.db|credentials\b)|"#,
        r#"(?i)--(?:password|token|api[-_]?key|secret|credential|authorization)\s+\S+|"#,
        r#"(?i)<(?:think|reasoning)>|\$\{?\w+|(?-i:\b[A-Z_][A-Z_0-9]+=[^=])"#
    )).unwrap()
});

// Some tools can echo a credential without its key or the usual prefix.
static SECRETS: LazyLock<Vec<String>> = LazyLock::new(|| {
    std::env::vars_os()
        .filter_map(|(name, value)| {
            let name = name.to_str()?.to_ascii_uppercase();
            let value = value.into_string().ok()?;
            (value.len() >= 6
                && ["TOKEN", "PASSWORD", "SECRET", "KEY", "CREDENTIAL"]
                    .iter()
                    .any(|s| name.contains(s)))
            .then_some(value)
        })
        .collect()
});

pub fn text(value: &Json) -> Json {
    let Some(s) = value.as_str() else {
        return Json::Null;
    };
    // Rust appends this literal to panic diagnostics. Its example assignment
    // is not an environment dump. Still scan every other part of the text.
    const BACKTRACE_NOTE: &str =
        "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace";
    if s.len() > 256_000
        || (SENSITIVE.is_match(s)
            && (!s.contains(BACKTRACE_NOTE) || SENSITIVE.is_match(&s.replace(BACKTRACE_NOTE, ""))))
        || SECRETS.iter().any(|key| s.contains(key))
    {
        return json!("[redacted]");
    }
    value.clone()
}

pub fn tool(part: &Json, cwd: &Path) -> Json {
    let state = &part["state"];
    let args = &state["input"];
    let mut input = json!({});
    let mut show_output = true;
    match part["tool"].as_str() {
        Some("airr") => {
            if let Some(values) = args["args"].as_array() {
                input["args"] = json!(values.iter().map(text).collect::<Vec<_>>());
            }
        }
        Some("shell") => {
            // A denied command still has a useful input and diagnostic. Keep
            // credentials out of both the command and any echoed result.
            input["command"] = text(&args["command"]);
            show_output = input["command"] != "[redacted]";
        }
        Some("read" | "edit" | "write" | "grep" | "glob") => {
            if let Some(path) = args["path"].as_str() {
                let path = Path::new(path);
                let relative = path.strip_prefix(cwd).unwrap_or(path);
                input["path"] = text(&json!(relative));
                show_output = input["path"] != "[redacted]"
                    && !relative.is_absolute()
                    && !relative
                        .components()
                        .any(|c| c == std::path::Component::ParentDir);
            }
            for key in ["offset", "limit"] {
                if let Some(n) = args[key].as_u64() {
                    input[key] = json!(n);
                }
            }
            if show_output {
                for key in ["pattern", "include", "content", "oldString", "newString"] {
                    if args[key].is_string() {
                        input[key] = text(&args[key]);
                    }
                }
            }
        }
        _ => return Json::Null,
    }
    let mut out = json!({"input":input, "status":state["status"].as_str()});
    let meta = state["metadata"]
        .get("metadata")
        .unwrap_or(&state["metadata"]);
    if let Some(code) = meta["exit"].as_i64() {
        out["metadata"]["metadata"]["exit"] = json!(code);
    }
    if meta["truncated"] == true {
        out["metadata"]["metadata"]["truncated"] = json!(true);
    }
    for key in ["output", "error"] {
        if state[key].is_string() {
            out[key] = if show_output
                || state[key].as_str().is_some_and(|s| {
                    matches!(
                        s,
                        "Permission denied: shell"
                            | "Permission denied: read"
                            | "Permission denied: edit"
                    )
                }) {
                text(&state[key])
            } else {
                json!("[redacted]")
            };
        }
    }
    out
}
