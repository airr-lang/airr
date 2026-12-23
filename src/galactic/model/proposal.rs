//! Run all checks for one proposal in an isolated compiler process. Translate
//! diagnostics to the strings the Architect can edit.
use super::*;
use std::fmt::Write;

#[derive(Serialize, Deserialize)]
pub(super) struct CheckedTask {
    pub name: String,
    pub work: Option<u32>,
    pub samples: usize,
    pub report: Option<Json>,
}

pub(super) fn compile(state: &State, entry: usize) -> Result<Vec<CheckedTask>> {
    use std::io::Seek;
    let dir = state.preview_dir()?;
    let mut input = tempfile::tempfile_in(dir.path())?;
    serde_json::to_writer(&mut input, &(&state.plan, &state.tasks, entry))?;
    input.rewind()?;
    let out = compiler(dir.path())
        .env("TMPDIR", dir.path())
        .args(["galactic", "verify-proposal"])
        .stdin(input)
        .output()?;
    if !out.status.success() {
        let error = String::from_utf8_lossy(&out.stderr);
        ensure!(
            !error.trim().is_empty(),
            "proposal compiler exited with {}",
            out.status
        );
        bail!("{}", error.trim().trim_start_matches("Galactic: "));
    }
    // The smoke program can write to stdout. Only the compiler's final line
    // after a successful exit carries results.
    let line = out
        .stdout
        .strip_suffix(b"\n")
        .context("missing proposal report")?
        .rsplit(|b| *b == b'\n')
        .next()
        .context("missing proposal report")?;
    Ok(serde_json::from_slice(line)?)
}

pub(in crate::galactic) fn verify() -> Result<()> {
    let (plan, tasks, entry) = serde_json::from_reader(std::io::stdin().lock())?;
    let mut state = State {
        plan,
        tasks,
        ..Default::default()
    };
    state.verify_proposal(entry)?;
    let rows = state
        .tasks
        .into_iter()
        .map(|t| CheckedTask {
            name: t.name,
            work: t.work,
            samples: t.samples,
            report: t.report,
        })
        .collect::<Vec<_>>();
    println!("\n{}", serde_json::to_string(&rows)?);
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) enum Layout<'a> {
    Assembled,
    Declarations,
    Preview(&'a str),
}

struct Location<'a> {
    field: String,
    source: &'a str,
    line: usize,
    column: usize,
}

impl<'a> Location<'a> {
    // The compiler trims the field and puts the body on its own line.
    // Reinsert the skipped prefix, including the opening brace for a body.
    fn new(field: String, raw: &'a str, text: &str, line: usize, column: usize) -> Option<Self> {
        let prefix = raw.get(..raw.find(text)?)?;
        let column = if line == 1 {
            column.checked_add(prefix.rsplit('\n').next()?.chars().count())?
        } else {
            column
        };
        let line = line.checked_add(prefix.matches('\n').count())?;
        let source = raw.lines().nth(line.checked_sub(1)?)?;
        Some(Self {
            field,
            source,
            line,
            column,
        })
    }
}

impl State {
    fn proposal_location(
        &self,
        layout: Layout<'_>,
        mut line: usize,
        col: usize,
    ) -> Option<Location<'_>> {
        if line == 0 || col == 0 {
            return None;
        }
        let raw = self.plan["shared"].as_str()?;
        let shared = if matches!(layout, Layout::Declarations) {
            raw
        } else {
            raw.trim()
        };
        let lines = |s: &str| s.matches('\n').count() + 1;
        if line <= lines(shared) {
            return Location::new("shared".into(), raw, shared, line, col);
        }
        line -= lines(shared);
        for (i, task) in self.tasks.iter().enumerate() {
            let row = &self.plan["tasks"][i];
            let field = |key| format!("tasks[{i}].{key} ({})", task.name);
            let head = row["head"].as_str()?;
            if line <= lines(&task.head) {
                return Location::new(field("head"), head, &task.head, line, col);
            }
            line -= lines(&task.head);
            // Each declaration has a separate opening and closing line.
            // Isolated previews replace every peer body with plan().
            let real = match layout {
                Layout::Assembled => true,
                Layout::Declarations => false,
                Layout::Preview(name) => task.name == name,
            };
            let body = if real { task.body.as_str() } else { "plan()" };
            let n = lines(body);
            if line <= n + 2 {
                if real && let Some(raw) = row["architect_body"].as_str() {
                    let key = field("architect_body");
                    if line == 1 || line == n + 2 || body.is_empty() {
                        let s = raw.trim();
                        let (l, c) = if line == 1 {
                            (1, 1)
                        } else {
                            (lines(s), s.lines().last()?.chars().count())
                        };
                        return Location::new(key, raw, s, l, c);
                    }
                    return Location::new(key, raw, body, line - 1, col);
                }
                return Location::new(field("head"), head, &task.head, lines(&task.head), 1);
            }
            line -= n + 2;
            if !matches!(layout, Layout::Declarations) {
                if line == 1 {
                    return None;
                }
                line -= 1;
            }
        }
        None
    }

    pub(super) fn proposal_error(&self, layout: Layout<'_>, error: &str) -> String {
        let file = if matches!(layout, Layout::Preview(_)) {
            "preview.airr:"
        } else {
            "app.airr:"
        };
        let mut out = String::new();
        let mut snippet = None;
        let mut rest = error;
        // The compiler can also include secondary locations for predicates.
        while let Some((before, after)) = rest.split_once(file) {
            rest = after;
            let position = after
                .split(|c: char| !c.is_ascii_digit() && c != ':')
                .next()
                .unwrap_or("")
                .trim_end_matches(':');
            let Some(loc) = position.split_once(':').and_then(|(l, c)| {
                self.proposal_location(layout, l.parse().ok()?, c.parse().ok()?)
            }) else {
                out.push_str(before);
                out.push_str(file);
                continue;
            };
            // Predicate notes use an absolute path in the temporary directory.
            let prefix = before
                .rsplit_once(char::is_whitespace)
                .map_or(before, |(_, s)| s);
            out.push_str(if prefix.starts_with('/') && prefix.ends_with('/') {
                &before[..before.len() - prefix.len()]
            } else {
                before
            });
            let _ = write!(out, "plan.json {}:{}:{}", loc.field, loc.line, loc.column);
            snippet.get_or_insert(loc.source);
            rest = &after[position.len()..];
        }
        out.push_str(rest);
        if out.contains(" sample ") {
            let mut rows = vec![];
            for line in out.lines() {
                if let Some((before, after)) = line.split_once(" on line ")
                    && before.contains(" sample ")
                    && let Some((n, why)) = after.split_once(": ")
                    && let Ok(n) = n.parse()
                    && let Some(loc) = self.proposal_location(layout, n, 1)
                {
                    let reason = why.split(". --vc=z3").next().unwrap_or(why);
                    rows.push(format!(
                        "{before} at {} line {}: {reason}\n  | {}",
                        loc.field,
                        loc.line,
                        loc.source.trim().chars().take(240).collect::<String>()
                    ));
                    snippet = None;
                } else {
                    rows.push(line.to_owned());
                }
            }
            out = rows.join("\n");
        }
        if let Some(line) = snippet {
            let _ = write!(
                out,
                "\n  | {}",
                line.trim().chars().take(240).collect::<String>()
            );
        }
        out
    }
}
