//! Draft lookup bodies exist only in the in-memory input to this command.
//! The normal compiler retains sample metadata for tests, never as evidence.
pub(crate) mod brief;
pub(crate) mod costs;
mod graph;
#[cfg(feature = "galactic")]
pub(crate) use graph::check_draft;
mod target;
pub(crate) mod work;
use crate::{
    CommandError, cfg,
    diagnostic::{Diagnostic, Position},
    parser::{
        self, DirectCall, Function,
        samples::{self, Row},
    },
};
use std::sync::{Arc, Mutex};
use std::{
    ffi::OsString,
    io::{self, Read},
    path::Path,
    process::ExitCode,
};

/// The primary entry is composed by the Architect. Other public functions
/// can be assigned to Workers, but have the same immutable contract boundary.
pub(crate) fn frozen_entries(
    spec: &serde_json::Value,
) -> Result<std::collections::BTreeMap<&str, &str>, String> {
    let text = |value: &serde_json::Value| value.as_str().is_some_and(|s| !s.trim().is_empty());
    if !text(&spec["entry"]) || !text(&spec["head"]) {
        return Err("missing frozen entry or head".into());
    }
    let mut heads = std::collections::BTreeMap::from([(
        spec["entry"].as_str().unwrap(),
        spec["head"].as_str().unwrap(),
    )]);
    if let Some(extra) = spec.get("additional_entries") {
        for (name, head) in extra.as_object().ok_or("expected additional_entries object")? {
            if name.trim().is_empty() || !text(head) || heads.contains_key(name.as_str()) {
                return Err(format!("invalid additional frozen entry: {name}"));
            }
            heads.insert(name.as_str(), head.as_str().unwrap());
        }
    }
    Ok(heads)
}

const USAGE: &str = "Usage: airr plan [--offline] [--vc=native] [--json|--mermaid|--smoke] [--tasks plan.json [--frozen [--conditional]]] [--state FILE] FILE|-
       airr plan --mermaid plan.json
       airr plan --work [--tasks plan.json] FILE
       airr plan --work --spec spec.json FILE
       airr plan --target NAME [--smoke] [--json|--brief] FILE|-
       airr plan --all-targets [--json|--brief] FILE|-
       airr plan --tasks plan.json --target NAME [--smoke] [--json|--brief] FILE|-
--target checks one body against its peers' contracts. With --tasks the
declarations are frozen. --all-targets checks each body independently.
Both print conditional JSON. Always check the full file before accepting it.
--brief prints compact JSON with open targets, failure sites and selected proof facts.
--timings adds phase timings and per-goal VC costs. --brief keeps the hottest goals.
--used-proofs checks imported airr_math proofs on demand in conditional target
checks only. Not valid with --smoke or whole-file verification.
Preview unfinished { plan() } and by { plan() } bodies without certifying them.
--vc=native shows unresolved native goals without falling back to Z3.
Attach #[plan(2 => 3, 4 => 5)] or #[plan((2, 3) => 5)] to a function.
Use f32 or f64 literals, e.g. #[plan(1.25 => 2.5, -0.0 => -0.0, NaN => NaN)].
Float matching is exact at the declared precision. Signed zeros are distinct.
Inputs and results can also be NULL, strings, tuples, arrays, vectors, Option or Result,
e.g. #[plan(c(2, 3) => (2, true))] or #[plan(None => 0, Some(1) => 1)].
Use local records and enum variants, e.g. #[plan(Order { qty: 2 } => Side::Buy)].
Generic samples specify every type and const argument, e.g. #[plan(::<u64>(2) => 2)].
For mut arguments list final values in order, e.g. #[plan((2, 3) => (5, r = 0))].
Use progress!(\"blocked\", \"waiting\", author = \"worker-2\", at = \"2026-12-21T12:30:00Z\",
    tag = \"step-bound\", refs = [\"lemma-bound\"]) in the function body.
--smoke runs sample calls and script statements. airr test reuses the rows.
--json reports progress and dependencies. --mermaid writes a flowchart.
--work reads #[work(3)] estimates from a draft or plan.json without verification.
--work --spec checks a single author's frozen definitions, entry and samples without running code.
--tasks overlays the architect's declared dependencies on source calls.
--frozen requires full task heads and checks shared source, heads and dependencies.
--conditional lets a frozen preview use pending theorem statements with checked premises.
--state FILE tracks elapsed time since each progress! status was first observed.";

#[derive(Clone, PartialEq, Eq, serde::Serialize)]
struct Task {
    kind: &'static str,
    name: String,
    #[serde(skip)]
    pos: Position,
    line: usize,
    samples: usize,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Preview {
    pub(crate) active: bool,
    pending: Vec<Task>,
    pub(crate) conditional: bool,
    timings: bool,
    pub(crate) costs: Option<costs::Log>,
    pub(crate) used_proofs: bool,
    trace: Option<Trace>,
    pub(crate) lookup_sites: std::collections::BTreeMap<(usize, usize), String>,
    pub(crate) columns: Columns,
}

// A stub keeps the line count, but may move a declaration after `};` on
// the same line. Record the two columns at each affected closing brace.
#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Columns {
    edits: Vec<(Position, usize)>,
    // Each assertion appended by the target driver belongs to one #[plan] row.
    sample_lines: std::collections::BTreeMap<usize, Position>,
}

impl Columns {
    fn for_edits(source: &str, edits: &[(std::ops::Range<usize>, String)]) -> Self {
        let mut columns = Self::default();
        let mut tokens = parser::spans(source, 1);
        for (span, replacement) in edits {
            let tail = source[span.end..].split(['\n', '\r']).next().unwrap();
            if !tail.contains(';') {
                continue;
            }
            let Some(end) = tokens.find(|t| t.range.start == span.end) else {
                break;
            };
            let width = |s: &str| s.rsplit(['\n', '\r']).next().unwrap().chars().count();
            let mut generated = columns.generated(end.pos);
            generated.column = generated.column - width(&source[span.clone()]) + width(replacement);
            columns.edits.push((generated, end.pos.column));
        }
        columns
    }

    pub(crate) fn generated(&self, mut pos: Position) -> Position {
        if let Some((at, column)) = self
            .edits
            .iter()
            .rev()
            .find(|(at, col)| at.line == pos.line && *col <= pos.column)
        {
            pos.column = at.column + (pos.column - column);
        }
        pos
    }

    pub(crate) fn original(&self, mut pos: Position) -> Position {
        if let Some(&row) = self.sample_lines.get(&pos.line) {
            return row;
        }
        if let Some((at, column)) = self
            .edits
            .iter()
            .rev()
            .find(|(at, _)| at.line == pos.line && at.column <= pos.column)
        {
            pos.column = column + (pos.column - at.column);
        }
        pos
    }
}

#[derive(Clone, Default)]
struct Trace(Arc<Mutex<Vec<(Position, String)>>>);

impl PartialEq for Trace {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Trace {}

impl Preview {
    pub(crate) fn sample_call(&self, pos: Position) -> bool {
        self.columns.sample_lines.contains_key(&pos.line)
    }

    pub(crate) fn record(&self, at: Position, name: &str) {
        if let Some(trace) = &self.trace {
            trace.0.lock().unwrap().push((at, name.into()));
        }
    }

    pub(crate) fn planned(&self, owner: usize, f: &Function<'_>) -> bool {
        owner == 0
            && self.pending.iter().any(|t| {
                t.kind == "fn" && self.columns.generated(t.pos) == f.pos && t.name == f.name
            })
    }

    pub(crate) fn proof(&self, owner: usize, decl: &parser::ProofDecl<'_>) -> bool {
        owner == 0
            && self.pending.iter().any(|t| {
                t.kind == "proof fn"
                    && self.columns.generated(t.pos) == decl.pos
                    && t.name == decl.proof.name()
            })
    }
}

fn error(at: Position, why: impl Into<String>) -> Diagnostic {
    Diagnostic::new("PlanError", at, why)
}

fn lookup_body(f: &Function<'_>, rows: &[Row]) -> String {
    let mut body = String::new();
    for row in rows {
        let test = row.condition(f);
        body.push_str(&format!("if {test} {{ "));
        for (name, value) in &row.updates {
            body.push_str(&format!("{name} = {}; ", value.code()));
        }
        body.push_str(&format!("return {} }}; ", row.output.code()));
    }
    if f.parameters.is_empty() {
        body.push_str(&format!("panic!(\"missing plan sample for {}()\")", f.name));
    } else {
        let args = f.parameters.iter().map(|p| p.name).collect::<Vec<_>>();
        let fields = f
            .parameters
            .iter()
            .map(|p| match &p.ty {
                Some(parser::TypeName::Named(n)) if n == "String" || n == "Null" => "{:?}",
                _ => "{}",
            })
            .collect::<Vec<_>>()
            .join(", ");
        body.push_str(&format!(
            "panic!(\"missing plan sample for {}({fields})\", {})",
            f.name,
            args.join(", ")
        ));
    }
    body
}

// lookup_body emits a single guarded return per row followed by one panic.
// Only type-check the rows for the current monomorphization. In particular
// an empty Vec or None can be a key in several unrelated instantiations.
pub(crate) fn specialize<'f, 'a>(
    project: &crate::modules::Project<'a>,
    owner: usize,
    f: &'f Function<'a>,
    types: &std::collections::HashMap<String, crate::value::Ty>,
    constants: &indexmap::IndexMap<String, crate::value::Value>,
) -> Result<(Vec<&'f parser::Statement<'a>>, parser::Statement<'a>), Diagnostic> {
    use crate::{
        parser::ConstLiteral,
        value::{FormatPiece, Ty, Value},
    };
    let names = samples::types::parameters(f);
    let Some((miss, tests)) = f.body.split_last() else {
        return Err(error(f.pos, "missing plan lookup"));
    };
    if tests.len() != f.contract.samples.len() {
        return Err(error(f.pos, "invalid generic plan lookup"));
    }
    let mut body = Vec::new();
    'rows: for (row, test) in f.contract.samples.iter().zip(tests) {
        for (&name, arg) in names.iter().zip(&row.types) {
            let same = if let parser::TypeName::Const(c) = arg {
                match (constants.get(name), c) {
                    (Some(Value::Usize(n)), ConstLiteral::Integer(i)) => *n as i128 == *i,
                    (Some(Value::I64(n)), ConstLiteral::Integer(i)) => i128::from(*n) == *i,
                    (Some(Value::Bool(b)), ConstLiteral::Bool(v)) => b == v,
                    _ => false,
                }
            } else {
                let expected = project.resolve_type(owner, arg, row.pos, None)?;
                types.get(name) == Some(&expected)
            };
            if !same {
                continue 'rows;
            }
        }
        body.push(test);
    }
    let args = names
        .iter()
        .map(|&name| {
            if let Some(ty) = types.get(name) {
                Ok(format!("{ty:?}"))
            } else {
                constants
                    .get(name)
                    .map(ToString::to_string)
                    .ok_or_else(|| error(f.pos, format!("missing plan type argument {name}")))
            }
        })
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    let mut miss = miss.clone();
    for (node, _) in &mut miss.expression {
        if let parser::Expr::Format { plan, .. } = node {
            if let Some(FormatPiece::Text(prefix)) = plan.0.first_mut() {
                *prefix = prefix.replacen(
                    &format!("{}(", f.name),
                    &format!("{}::<{args}>(", f.name),
                    1,
                );
            }
            let mut params = f.parameters.iter();
            for piece in &mut plan.0 {
                if let FormatPiece::Hole(spec) = piece
                    && let Some(parser::TypeName::Named(n)) =
                        params.next().and_then(|p| p.ty.as_ref())
                    && matches!(types.get(n), Some(Ty::String | Ty::Null))
                {
                    spec.kind = "?".into();
                }
            }
        }
    }
    Ok((body, miss))
}

pub(crate) fn placeholder(f: &Function<'_>) -> bool {
    let [stmt] = f.body.as_slice() else {
        return false;
    };
    stmt.binding.is_none()
        && stmt.pattern.is_none()
        && stmt.destination.is_empty()
        && DirectCall::exact(&stmt.expression)
            .is_some_and(|c| c.name == "plan" && c.args.is_empty())
}

#[cfg(feature = "query")]
pub(crate) struct QueryTarget {
    pub range: std::ops::RangeInclusive<usize>,
    pub marker: Option<Position>,
    pub function: bool,
}

/// Read-only proof queries may inspect the selected hole, but must never
/// close it by assuming its own statement. Peers use the usual plan preview.
#[cfg(feature = "query")]
pub(crate) fn query_input(
    source: &str,
    cursor: Option<usize>,
    target: Option<&str>,
    cfg: &mut cfg::Cfg,
) -> Result<(String, Option<QueryTarget>), Diagnostic> {
    let file = parser::parse_from_line(source, 1, cfg, false).map_err(|e| e.diagnostic)?;
    let site = if let Some(name) = target {
        let mut matches = file
            .functions
            .iter()
            .filter(|f| f.name == name)
            .map(|f| (f.pos, &f.contract.body_span, placeholder(f), true))
            .chain(
                file.proofs
                    .iter()
                    .filter(|p| p.proof.name() == name)
                    .map(|p| (p.pos, &p.body_span, p.planned, false)),
            );
        let (pos, body, planned, function) = matches
            .next()
            .ok_or_else(|| error(Position::START, format!("unknown target {name}")))?;
        if matches.next().is_some() {
            return Err(error(pos, format!("ambiguous target {name}")));
        }
        let body = body
            .as_ref()
            .ok_or_else(|| error(pos, format!("missing body of {name}")))?;
        let mut tokens = parser::spans(source, 1);
        let start = tokens
            .find(|t| t.pos == pos)
            .ok_or_else(|| error(pos, format!("missing declaration of {name}")))?;
        let range = start.range.start..=body.end;
        if cursor.is_some_and(|at| !range.contains(&at)) {
            return Err(error(pos, format!("cursor is outside target {name}")));
        }
        let marker = if planned && cursor.is_none() {
            tokens
                .find(|t| body.contains(&t.range.start) && &source[t.range.clone()] == "plan")
                .map(|t| t.pos)
        } else {
            None
        };
        Some(QueryTarget {
            range,
            marker,
            function,
        })
    } else {
        None
    };
    let (input, mut preview) = prepare_selected(source, &file, SampleCalls::None, target)?;
    if let Some(name) = target {
        // A selected theorem is the open goal even when the cursor is on
        // its statement. Never install it as a hypothetical dependency.
        preview.pending.retain(|t| t.name != name);
    }
    if let Some(cursor) = cursor
        && let Some(selected) = file.proofs.iter().find(|p| {
            p.body_span
                .as_ref()
                .is_some_and(|s| s.start <= cursor && cursor <= s.end)
        })
    {
        preview.pending.retain(|t| t.pos != selected.pos);
    }
    preview.conditional = true;
    cfg.preview = preview;
    Ok((input, site))
}

enum SampleCalls {
    None,
    Generics,
    All,
}

fn prepare_selected(
    source: &str,
    file: &parser::SourceFile<'_>,
    calls: SampleCalls,
    target: Option<&str>,
) -> Result<(String, Preview), Diagnostic> {
    let mut preview = Preview {
        active: true,
        ..Default::default()
    };
    let mut edits = Vec::new();
    for f in &file.functions {
        if !placeholder(f) && target.is_none_or(|name| f.name == name) {
            continue;
        }
        let body = f
            .contract
            .body_span
            .clone()
            .ok_or_else(|| error(f.pos, "missing function body"))?;
        if f.is_generic()
            && (f.is_indexed() || f.generics.is_empty() && f.const_parameters.is_empty())
            || f.tile
            || f.const_only
            || f.is_async
            || f.raises.is_some()
            || f.infer_raises
            || f.contract.decreases.is_some()
            || f.contract.resources.is_some()
            || f.return_origins.is_reference()
        {
            return Err(error(
                f.pos,
                "plan requires a plain synchronous function with an owned result",
            ));
        }
        // Sampled functions were checked when their rows were parsed. Keep
        // plain holes without a table usable for other printable types.
        if !f.is_generic()
            && f.contract.samples.is_empty()
            && (f.contract.active() || f.parameters.iter().any(|p| p.mutable))
        {
            samples::check_inputs(f, file)?;
        }
        let mut replacement = lookup_body(f, &f.contract.samples);
        replacement.extend(
            source[body.clone()]
                .chars()
                .filter(|ch| matches!(ch, '\n' | '\r')),
        );
        edits.push((body, replacement));
        preview.pending.push(Task {
            kind: "fn",
            name: f.name.into(),
            pos: f.pos,
            line: f.pos.line,
            samples: f.contract.samples.len(),
        });
    }
    // A standalone plan() tactic is a goal to open, never a proof term.
    for decl in &file.proofs {
        let peer = target.is_some_and(|name| decl.proof.name() != name);
        if peer && !decl.planned {
            let body = decl
                .body_span
                .clone()
                .ok_or_else(|| error(decl.pos, "missing proof body"))?;
            let mut replacement = String::from(" plan() ");
            replacement.extend(
                source[body.clone()]
                    .chars()
                    .filter(|ch| matches!(ch, '\n' | '\r')),
            );
            edits.push((body, replacement));
        }
        if decl.planned || peer {
            preview.pending.push(Task {
                kind: "proof fn",
                name: decl.proof.name().into(),
                pos: decl.pos,
                line: decl.pos.line,
                samples: 0,
            });
        }
    }
    preview.pending.sort_by_key(|t| (t.pos.line, t.pos.column));
    if !matches!(calls, SampleCalls::None) {
        let smoke = matches!(calls, SampleCalls::All);
        // Even a check-only preview needs a call to type-check each
        // specialization. These assertions never enter ordinary run/build.
        let mut calls = String::new();
        for f in file.functions.iter().filter(|f| smoke || f.is_generic()) {
            for sample in &f.contract.samples {
                calls.push_str(&sample.assertion(f));
                calls.push('\n');
            }
        }
        if !calls.is_empty() {
            if let Some(main) = file.functions.iter().find(|f| f.name == "main") {
                if smoke && placeholder(main) {
                    return Err(error(
                        main.pos,
                        "implement main before running a smoke script",
                    ));
                }
                let body = main
                    .contract
                    .body_span
                    .as_ref()
                    .ok_or_else(|| error(main.pos, "missing main body"))?;
                // Keep all following declarations at their original positions.
                let calls = calls.replace('\n', "; ");
                if let Some((_, replacement)) = edits.iter_mut().find(|(span, _)| span == body) {
                    replacement.insert_str(0, &calls);
                } else {
                    edits.push((body.start..body.start, calls));
                }
            } else {
                edits.push((source.len()..source.len(), format!("\n{calls}")));
            }
        }
    }
    let mut code = source.to_owned();
    edits.sort_by_key(|(span, _)| span.start);
    if target.is_some() {
        preview.columns = Columns::for_edits(source, &edits);
    }
    for (span, replacement) in edits.into_iter().rev() {
        code.replace_range(span, &replacement);
    }
    Ok((code, preview))
}

struct FilePlan<'a> {
    path: &'a Path,
    source: &'a str,
    smoke: bool,
    frozen: bool,
    conditional: bool,
    spec: Option<&'a Path>,
}

impl FilePlan<'_> {
    fn prepare(
        self,
        plan: Option<&str>,
        cfg: &cfg::Cfg,
    ) -> Result<(String, Preview, graph::Graph, usize), String> {
        let Self {
            path,
            source,
            smoke,
            frozen,
            conditional,
            spec,
        } = self;
        let fail = |e: Diagnostic| e.at(&path.to_string_lossy());
        let parsed =
            parser::parse_from_line(source, 1, cfg, false).map_err(|e| fail(e.diagnostic))?;
        let calls = if smoke {
            SampleCalls::All
        } else {
            SampleCalls::Generics
        };
        let (input, mut preview) = prepare_selected(source, &parsed, calls, None).map_err(fail)?;
        let mut graph = plan
            .map(graph::Graph::declared)
            .transpose()?
            .unwrap_or_default();
        if frozen || graph.has_heads() {
            graph.validate(cfg)?;
            preview.trace = Some(Trace::default());
        }
        preview.conditional = conditional && preview.pending.iter().any(|t| t.kind == "proof fn");
        graph.overlay(&parsed, &preview, source, frozen)?;
        if let Some(path) = spec {
            let authority =
                std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
            graph.check_spec(&parsed, source, &authority, cfg)?;
        }
        let count = parsed
            .functions
            .iter()
            .map(|f| f.contract.samples.len())
            .sum::<usize>();
        Ok((input, preview, graph, count))
    }
}

pub(super) struct FrozenCheck<'a> {
    graph: &'a mut graph::Graph,
    pub(super) batch: Option<&'a crate::modules::PreviewProofs>,
}

impl FrozenCheck<'_> {
    pub(super) fn resolve(self, project: &crate::modules::Project<'_>) -> Result<(), String> {
        self.graph
            .resolve(project.modules[0].source_text, &project.cfg, true)
    }
}

pub(crate) fn command(args: &[OsString], mut cfg: cfg::Cfg) -> Result<ExitCode, CommandError> {
    let usage = || CommandError::Usage(USAGE.into());
    let (mut json, mut smoke, mut mermaid, mut file, mut tasks) = (false, false, false, None, None);
    let mut iter = args.iter();
    let mut state = None;
    let mut frozen = false;
    let mut conditional = false;
    let mut work = false;
    let mut spec = None;
    let mut target = None;
    let mut all = false;
    let mut brief = false;
    while let Some(arg) = iter.next() {
        match arg.to_str() {
            Some("-h" | "--help") => {
                println!("{USAGE}");
                return Ok(ExitCode::SUCCESS);
            }
            Some("--target") if target.is_none() => {
                target = Some(iter.next().and_then(|v| v.to_str()).ok_or_else(usage)?);
            }
            Some("--all-targets") if !all => all = true,
            Some("--timings") if !cfg.preview.timings => cfg.preview.timings = true,
            Some("--used-proofs") if !cfg.preview.used_proofs => cfg.preview.used_proofs = true,
            Some("--brief") if !brief => brief = true,
            Some("--json") if !mermaid => json = true,
            Some("--smoke") if !mermaid => smoke = true,
            Some("--mermaid") if !json && !smoke => mermaid = true,
            Some("--tasks") if tasks.is_none() => {
                tasks = Some(Path::new(iter.next().ok_or_else(usage)?))
            }
            Some("--state") if state.is_none() => {
                state = Some(Path::new(iter.next().ok_or_else(usage)?))
            }
            Some("--offline") => cfg.offline = true,
            Some("--vc=native") => cfg.vc = cfg::VcMode::Native,
            Some("--work") => work = true,
            Some("--spec") if spec.is_none() => {
                spec = Some(Path::new(iter.next().ok_or_else(usage)?))
            }
            Some("--frozen") => frozen = true,
            Some("--conditional") => conditional = true,
            Some(s) if s != "-" && s.starts_with('-') => return Err(usage()),
            _ if file.is_none() => file = Some(arg),
            _ => return Err(usage()),
        }
    }
    let file = file.ok_or_else(usage)?;
    if (frozen && tasks.is_none())
        || (spec.is_some()
            && (!work
                || tasks.is_some()
                || Path::new(file).extension().is_some_and(|ext| ext == "json")))
        || (cfg.preview.timings && target.is_none() && !all)
        || (cfg.preview.used_proofs && (smoke || (target.is_none() && !all)))
        || (brief && (json || (target.is_none() && !all)))
        || (all
            && (target.is_some() || work || mermaid || smoke || state.is_some() || tasks.is_some()))
        || (conditional && (!frozen || target.is_some() || work))
        || (work && (smoke || mermaid || state.is_some() || target.is_some()))
        || (target.is_none() && json && smoke)
        || (target.is_some() && (mermaid || state.is_some()))
    {
        return Err(usage());
    }
    let (path, source) = if file == "-" {
        let mut input = String::new();
        io::stdin()
            .read_to_string(&mut input)
            .map_err(|e| e.to_string())?;
        (Path::new("<stdin>"), input)
    } else {
        let path = Path::new(file);
        (
            path,
            std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?,
        )
    };

    if tasks.is_none() && (target.is_some() || all) {
        let report = target::local(path, &source, target, smoke, cfg, brief);
        println!("{report}");
        return Ok(if report["status"] == "locally_checked" {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        });
    }
    if work && tasks.is_none() && path.extension().is_some_and(|ext| ext == "json") {
        println!("{}", plan_work(&source)?);
        return Ok(ExitCode::SUCCESS);
    }
    if path.extension().is_some_and(|ext| ext == "json") && (mermaid || json) && tasks.is_none() {
        if state.is_some() {
            return Err(usage());
        }
        let graph = graph::Graph::declared(&source)?;
        graph.report(mermaid, &[], "planned", None);
        return Ok(ExitCode::SUCCESS);
    }
    if let Some(name) = target {
        let plan = std::fs::read_to_string(tasks.unwrap()).map_err(|e| e.to_string())?;
        let report = target::inspect(&plan, name, &source, smoke, cfg, brief, None);
        println!("{report}");
        return Ok(if report["status"] == "locally_checked" {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        });
    }
    if conditional {
        cfg.vc = cfg::VcMode::Native;
        cfg.proof_policy = Some(airr_proof_ir::AxiomPolicy::AirrStrict);
        cfg.skip_panic_check = false;
    }
    let setup = || {
        let plan = tasks
            .map(|path| {
                std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
            })
            .transpose()?;
        FilePlan {
            path,
            source: &source,
            smoke,
            frozen,
            conditional,
            spec,
        }
        .prepare(plan.as_deref(), &cfg)
    };
    let (input, preview, mut graph, count) = setup().inspect_err(|error| {
        if json {
            graph::Graph::default().report(false, &[], "failed", Some(error));
        }
    })?;
    if work {
        println!("{}", graph.work());
        return Ok(ExitCode::SUCCESS);
    }
    if let Some(state) = state {
        graph.observe(state)?;
    }
    cfg.preview = preview;
    let pending = &cfg.preview.pending;
    let check = cfg.preview.trace.as_ref().map(|_| FrozenCheck {
        graph: &mut graph,
        batch: None,
    });
    let result = crate::script_input(
        file,
        path,
        Some(input),
        smoke.then_some(&[][..]),
        &cfg,
        check,
    );
    let status = if !matches!(result, Ok(ExitCode::SUCCESS)) {
        "failed"
    } else if pending.is_empty() {
        "checked"
    } else {
        "preview"
    };
    graph.set_status(status);
    if !json && !mermaid {
        eprintln!("Plan preview only. {} pending task(s).", pending.len());
        graph.summary();
    }
    if smoke && matches!(result, Ok(ExitCode::SUCCESS)) {
        eprintln!("{count} sample calls passed in preview");
        if pending.iter().any(|t| t.samples > 0) {
            eprintln!("Placeholder outputs come from the sample table. Verify them independently.");
        }
    }
    if json || mermaid {
        graph.report(mermaid, pending, status, result.as_ref().err());
    }
    Ok(result?)
}

pub(crate) fn plan_work(plan: &str) -> Result<serde_json::Value, String> {
    let mut graph = graph::Graph::declared(plan)?;
    graph.validate(&cfg::Cfg::default())?;
    Ok(graph.work())
}

#[cfg(feature = "galactic")]
impl crate::modules::PreviewProofs {
    pub(crate) fn target(
        &self,
        plan: &str,
        name: &str,
        source: &str,
        smoke: bool,
    ) -> serde_json::Value {
        let mut cfg = cfg::Cfg::default();
        cfg.preview.timings = true;
        cfg.preview.used_proofs = !smoke;
        target::inspect(plan, name, source, smoke, cfg, false, Some(self))
    }

    pub(crate) fn frozen(
        &self,
        plan: &str,
        source: &str,
        composed: bool,
        smoke: bool,
    ) -> Result<Vec<(String, Option<u32>, usize)>, String> {
        let mut cfg = cfg::Cfg::default();
        cfg.offline = true;
        if composed {
            cfg.vc = cfg::VcMode::Native;
            cfg.proof_policy = Some(airr_proof_ir::AxiomPolicy::AirrStrict);
        }
        let path = Path::new("app.airr");
        let (input, preview, mut graph, _) = FilePlan {
            path,
            source,
            smoke,
            frozen: true,
            conditional: smoke,
            spec: None,
        }
        .prepare(Some(plan), &cfg)?;
        cfg.preview = preview;
        let check = FrozenCheck {
            graph: &mut graph,
            batch: Some(self),
        };
        let code = crate::script_input(
            path.as_os_str(),
            path,
            Some(input),
            smoke.then_some(&[][..]),
            &cfg,
            Some(check),
        )?;
        if code != ExitCode::SUCCESS {
            return Err(format!("preview exited with {code:?}"));
        }
        Ok(graph.into_tasks())
    }
}

#[cfg(feature = "galactic")]
pub(crate) fn validate_layout(plan: &str, source: &str) -> Result<(), String> {
    let cfg = cfg::Cfg::default();
    let mut graph = graph::Graph::declared(plan)?;
    graph.validate(&cfg)?;
    let parsed =
        parser::parse_from_line(source, 1, &cfg, false).map_err(|e| e.diagnostic.at("app.airr"))?;
    graph.overlay(&parsed, &Preview::default(), source, true)
}
