//! One real body, frozen peers and no export path. Each smoke case runs
//! in a fresh process, so a failed assertion cannot hide subsequent misses.
use super::*;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::time::Instant;

pub(super) fn inspect(
    plan: &str,
    name: &str,
    draft: &str,
    smoke: bool,
    cfg: cfg::Cfg,
    brief: bool,
    batch: Option<&crate::modules::PreviewProofs>,
) -> Value {
    let mut report = inspect_body(Inputs::Frozen(plan, batch), name, draft, smoke, cfg, brief);
    if brief {
        report["conditional"] = json!(true);
        brief::compact(&mut report);
    }
    report
}

#[derive(Clone, Copy)]
enum Inputs<'a> {
    Frozen(&'a str, Option<&'a crate::modules::PreviewProofs>),
    Local(&'a Path),
}

pub(super) fn local(
    path: &Path,
    draft: &str,
    selected: Option<&str>,
    smoke: bool,
    cfg: cfg::Cfg,
    brief: bool,
) -> Value {
    let fail = |why: String| json!({"status":"failed","conditional":true,"error":why,"nodes":[]});
    let file = match parser::parse_from_line(draft, 1, &cfg, false) {
        Ok(file) => file,
        Err(e) if brief => {
            let mut report = fail(String::new());
            report["error"] = json!(brief::failure(
                &mut report,
                e.diagnostic,
                &path.to_string_lossy(),
                draft
            ));
            return report;
        }
        Err(e) => return fail(e.diagnostic.at(&path.to_string_lossy())),
    };
    if !file.lemmas.is_empty() || !file.script.statements.is_empty() {
        return fail(
            "expected a file of function and proof declarations without script statements".into(),
        );
    }
    let mut graph = graph::Graph::default();
    if let Err(why) = graph.overlay(&file, &Preview::default(), draft, false) {
        return fail(why);
    }
    let mut nodes = vec![];
    for (name, kind, line, callers) in graph.local_targets() {
        if selected.is_some_and(|s| name != s) {
            continue;
        }
        let mut node = inspect_body(Inputs::Local(path), name, draft, smoke, cfg.clone(), brief);
        node["kind"] = json!(kind);
        if node.get("line").is_none() {
            node["line"] = json!(line);
        }
        node["direct_callers"] = json!(callers);
        if selected.is_some() {
            if brief {
                brief::compact(&mut node);
            }
            return node;
        }
        nodes.push(node);
    }
    if nodes.is_empty() {
        return fail(
            selected.map_or_else(|| "no targets".into(), |s| format!("unknown target {s}")),
        );
    }
    let status = if nodes.iter().any(|n| n["status"] == "failed") {
        "failed"
    } else if nodes.iter().any(|n| n["status"] == "pending") {
        "preview"
    } else {
        "locally_checked"
    };
    // A group of otherwise successful local checks can still be circular.
    // Use resolved assumptions, not the syntactic direct-caller hints.
    let mut report = json!({"status":status,"conditional":true});
    if cfg.preview.used_proofs {
        report["airr_math_proofs"] = json!("referenced");
    }
    if cfg.preview.timings {
        if brief {
            report["vc_profile"] = nodes
                .iter()
                .filter_map(|n| {
                    Some((n["name"].as_str()?.to_owned(), n.get("vc_profile")?.clone()))
                })
                .collect::<serde_json::Map<_, _>>()
                .into();
        }
        report["timings_ms"] = nodes
            .iter()
            .filter_map(|n| Some((n["name"].as_str()?.to_owned(), n["timings_ms"].clone())))
            .collect::<serde_json::Map<_, _>>()
            .into();
    }
    if status == "locally_checked" {
        let edges = nodes
            .iter()
            .map(|n| {
                let deps = n["assumptions"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|dep| dep["name"].as_str().unwrap())
                    .collect();
                (n["name"].as_str().unwrap(), deps)
            })
            .collect();
        if let Err(why) = graph::Graph::check_cycles(edges) {
            report["status"] = json!("failed");
            report["error"] = json!(why);
        }
    }
    report["nodes"] = Value::Array(nodes);
    if brief {
        brief::compact(&mut report);
    }
    report
}

fn inspect_body(
    inputs: Inputs<'_>,
    name: &str,
    draft: &str,
    smoke: bool,
    mut cfg: cfg::Cfg,
    brief: bool,
) -> Value {
    let mut report = json!({"name":name,"type_check":"not_run","verification":"not_run",
        "preview_compile":"not_run","smoke":{"status":"not_run"},"assumptions":[]});
    if matches!(inputs, Inputs::Local(_)) {
        report["conditional"] = json!(true);
    }
    if cfg.preview.used_proofs {
        report["conditional"] = json!(true);
        report["airr_math_proofs"] = json!("referenced");
    }
    let timings = cfg.preview.timings;
    let costs = timings.then(costs::Log::default);
    cfg.preview.costs = costs.clone();
    let start = Instant::now();
    let mut last = start;
    let mut times = serde_json::Map::new();
    let mut mark = |phase: &str| {
        if timings {
            let now = Instant::now();
            times.insert(phase.into(), json!((now - last).as_micros() as f64 / 1000.));
            last = now;
        }
    };
    if let Err(why) = check(
        inputs,
        name,
        draft,
        smoke,
        cfg,
        &mut report,
        brief,
        &mut mark,
    ) {
        report["error"] = json!(why);
        report["status"] = json!("failed");
    } else if report["status"] != "pending" {
        report["status"] = json!("locally_checked");
    }
    if timings {
        if let Some(log) = costs {
            report["vc_profile"] = log.report(brief);
        }
        times.insert(
            "total".into(),
            json!(start.elapsed().as_micros() as f64 / 1000.),
        );
        report["timings_ms"] = times.into();
    }
    report
}

fn check(
    inputs: Inputs<'_>,
    name: &str,
    draft: &str,
    smoke: bool,
    mut cfg: cfg::Cfg,
    report: &mut Value,
    brief: bool,
    mark: &mut dyn FnMut(&str),
) -> Result<(), String> {
    cfg.offline = true;
    cfg.vc = cfg::VcMode::Native;
    cfg.proof_policy = Some(airr_proof_ir::AxiomPolicy::AirrStrict);
    cfg.skip_panic_check = false;
    let (mut graph, source, owned, selected, label) = match inputs {
        Inputs::Frozen(plan, _) => {
            let mut graph = graph::Graph::declared(plan)?;
            graph.validate(&cfg)?;
            let (source, owned) = graph.isolate(name, draft, &cfg)?;
            (graph, source, owned, None, "preview.airr".to_owned())
        }
        Inputs::Local(path) => (
            graph::Graph::default(),
            draft.to_owned(),
            vec![],
            Some(name),
            path.display().to_string(),
        ),
    };
    let fail = |e: Diagnostic, report: &mut Value| {
        if !brief && selected.is_some() {
            return e.at(&label);
        }
        // Frozen previews add peers, move private helpers and normalize
        // whitespace. Only tokens in the target and its own helpers have a
        // counterpart in a Worker's draft.
        if !owned.is_empty() && e.file.as_deref().is_none_or(|f| f == label) {
            for (index, (pos, text)) in brief::tokens(&source, &owned, true).enumerate() {
                if pos.line > e.pos.line {
                    break;
                }
                if pos.line == e.pos.line
                    && let Some(delta) = e.pos.column.checked_sub(pos.column)
                    && delta < text.chars().count()
                {
                    report["target_token"] = json!({"index":index,"text":text,"delta":delta});
                    break;
                }
            }
        }
        let full = (!brief).then(|| e.at(&label));
        let short = brief::failure(report, e, &label, &source);
        full.unwrap_or(short)
    };
    let file =
        parser::parse_from_line(&source, 1, &cfg, false).map_err(|e| fail(e.diagnostic, report))?;
    let (mut input, mut preview) = prepare_selected(&source, &file, SampleCalls::None, selected)
        .map_err(|e| fail(e, report))?;
    graph.overlay(&file, &preview, &source, selected.is_none())?;
    let mut helper_functions = BTreeSet::new();
    for helper in graph.private_names() {
        if preview.pending.iter().any(|t| t.name == helper) {
            return Err(format!("private declaration {helper} must be complete"));
        }
        if let Some(f) = file.functions.iter().find(|f| f.name == helper) {
            if f.public
                || f.is_generic()
                || f.is_async
                || f.tile
                || f.const_only
                || f.raises.is_some()
                || f.infer_raises
                || f.allow_panic
                || f.contract.ensures.is_empty()
            {
                return Err(format!(
                    "expected a private synchronous verified fn with ensures: {helper}"
                ));
            }
            samples::check_inputs(f, &file).map_err(|e| fail(e, report))?;
            helper_functions.insert(f.name);
        }
    }
    if preview.pending.iter().any(|t| t.name == name) {
        if selected.is_some() {
            report["status"] = json!("pending");
            return Ok(());
        }
        return Err("target is still a placeholder".into());
    }
    let target = file.functions.iter().find(|f| f.name == name);
    let mut sample_cases = Vec::new();
    if let Some(f) = target {
        if f.is_generic() && f.contract.samples.is_empty() {
            return Err("a generic target needs concrete #[plan] samples".into());
        }
        if f.is_async
            || f.tile
            || f.const_only
            || f.raises.is_some()
            || f.infer_raises
            || f.allow_panic
        {
            return Err("expected a synchronous no_panic target".into());
        }
        // The draft checker validates private bodies with symbolic inputs.
        // A fabricated call with zeros or empty vectors could violate requires.
        samples::check_inputs(f, &file).map_err(|e| fail(e, report))?;
        let mut next_line = None;
        for owner in std::iter::once(f).chain(
            file.functions
                .iter()
                .filter(|h| helper_functions.contains(h.name)),
        ) {
            if selected.is_none() || smoke || owner.is_generic() {
                for row in &owner.contract.samples {
                    // The lexer counts CR, LF and CRLF just as it does in the draft.
                    let line = next_line.get_or_insert_with(|| {
                        parser::spans(&input, 1).last().unwrap().pos.line + 1
                    });
                    preview.columns.sample_lines.insert(*line, row.pos);
                    *line += 1;
                    let i = sample_cases.len();
                    sample_cases.push((owner.name, row));
                    input.push_str(&format!(
                        "\nif process_args()[1] == \"{i}\" {{ {} }}",
                        row.assertion(owner)
                    ));
                }
            }
        }
    } else {
        report["preview_compile"] = json!("not_applicable");
        report["smoke"] = json!({"status":"not_applicable"});
    }
    if smoke {
        let expanded = parser::parse_from_line(&input, 1, &cfg, false)
            .map_err(|e| fail(e.diagnostic, report))?;
        for f in &expanded.functions {
            if f.name != name
                && !helper_functions.contains(f.name)
                && let Some(span) = &f.contract.body_span
            {
                for t in parser::spans(&input, 1).filter(|t| span.contains(&t.range.start)) {
                    preview
                        .lookup_sites
                        .insert((t.pos.line, t.pos.column), f.name.into());
                }
            }
        }
    }
    preview.conditional = true;
    preview.used_proofs = cfg.preview.used_proofs && !smoke;
    preview.trace = Some(Trace::default());
    preview.costs = cfg.preview.costs.clone();
    if let Some(log) = &preview.costs {
        log.source(&label, &source, &owned);
    }
    cfg.preview = preview;
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let preview_path = dir.path().join("preview.airr");
    let (path, batch) = match inputs {
        Inputs::Local(path) => (path, None),
        Inputs::Frozen(_, batch) => (preview_path.as_path(), batch),
    };
    let arena = typed_arena::Arena::new();
    let mut classify = |mut e: Diagnostic| {
        if selected.is_none()
            && e.file
                .as_deref()
                .is_some_and(|f| Path::new(f) == preview_path)
        {
            e.file = Some(label.clone());
        }
        if e.file.as_ref().is_none_or(|file| file == &label) {
            e.pos = cfg.preview.columns.original(e.pos);
        }
        if matches!(
            e.kind.as_str(),
            "ProofError" | "VerificationError" | "ResourceError"
        ) {
            report["verification"] = json!("failed");
        } else {
            report["type_check"] = json!("failed");
        }
        fail(e, report)
    };
    mark("prepare");
    let project = crate::modules::Project::prepare_sources(
        path,
        Some(input.clone()),
        label.clone(),
        &arena,
        false,
        &cfg,
        crate::modules::RustInputs::Manifest,
        false,
    );
    mark("declarations");
    let project = project.map_err(&mut classify)?.validate_preview(batch);
    mark("proofs");
    let project = project.map_err(&mut classify)?;
    let program = crate::check::check_file(&project, 0, None);
    mark("script");
    let program = program.map_err(classify)?;
    report["type_check"] = json!("passed");
    report["verification"] = json!("failed");
    project.contracts.borrow().finish(&project)?;
    graph.resolve(&input, &cfg, false)?;
    mark("dependencies");
    let assumptions = if selected.is_some() {
        graph.local_assumptions(name)
    } else {
        graph.assumptions(name)
    };
    if assumptions.iter().any(|a| a["name"] == name) {
        return Err("cannot assume the target".into());
    }
    if graph.private_names().next().is_some() {
        graph.check_private_cycles(name)?;
    }
    report["assumptions"] = json!(assumptions);
    for n in graph.private_names() {
        let key = if helper_functions.contains(n) {
            "private_functions"
        } else {
            "private_proofs"
        };
        report
            .as_object_mut()
            .unwrap()
            .entry(key)
            .or_insert_with(|| json!([]))
            .as_array_mut()
            .unwrap()
            .push(json!({"name":n, "assumptions":graph.assumptions(n)}));
    }
    report["verification"] = json!("locally_checked");
    if !smoke && (selected.is_some() || cfg.preview.used_proofs) {
        return Ok(());
    }
    let Some(f) = target else { return Ok(()) };
    if selected.is_some() && f.contract.samples.is_empty() {
        report["smoke"] = json!({"status":"no_samples","total":0});
        return Ok(());
    }
    report["preview_compile"] = json!("failed");
    let cargo = crate::rust_crates::CargoProject::new(dir.path(), true)?;
    let exe = crate::aot::preview_executable(&project, &cargo, program.as_ref())?;
    mark("compile");
    report["preview_compile"] = json!("passed");
    if smoke {
        report["smoke"] = run_samples(&exe, name, &sample_cases, dir.path(), &file, &cfg)?;
        mark("samples");
    }
    Ok(())
}

fn run_samples(
    exe: &Path,
    target: &str,
    rows: &[(&str, &Row)],
    dir: &Path,
    file: &parser::SourceFile<'_>,
    cfg: &cfg::Cfg,
) -> Result<Value, String> {
    let mut cases = vec![];
    let mut missing = 0;
    let mut failed = 0;
    let mut deps = BTreeSet::new();
    for (i, &(owner, row)) in rows.iter().enumerate() {
        let out = std::process::Command::new(exe)
            .arg(i.to_string())
            .current_dir(dir)
            .env_clear()
            .output()
            .map_err(|e| e.to_string())?;
        let mut case = row.json();
        if owner != target {
            case["owner"] = json!(owner);
        }
        case["status"] = json!("passed");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for line in stderr.lines() {
            if let Some(name) = line.strip_prefix("airr-plan-lookup ") {
                deps.insert(name.to_owned());
            }
        }
        if !out.status.success() {
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stderr),
                String::from_utf8_lossy(&out.stdout)
            );
            if let Some((_, tail)) = text.split_once("missing plan sample for ")
                && let Some(call) = tail.lines().next()
                && let Some((name, _)) = call.split_once(['(', ':'])
                && let Some(peer) = file.functions.iter().find(|f| f.name == name)
                && let Some((types, args)) =
                    samples::diagnostic_inputs(peer, &call[name.len()..], file, cfg)
            {
                missing += 1;
                deps.insert(name.to_owned());
                case["status"] = json!("missing_sample");
                case["call"] = json!(call);
                case["function"] = json!(name);
                case["arguments"] = args;
                if !types.is_empty() {
                    case["call_type_arguments"] = json!(types);
                }
            } else {
                failed += 1;
                case["status"] = json!("failed");
                case["error"] = json!(text);
            }
        }
        cases.push(case);
    }
    let status = if rows.is_empty() {
        "no_samples"
    } else if failed > 0 {
        "failed"
    } else if missing > 0 {
        "missing_sample"
    } else {
        "passed"
    };
    Ok(
        json!({"status":status,"total":rows.len(),"passed":rows.len()-failed-missing,
        "failed":failed,"missing_sample":missing,"sample_dependencies":deps,"cases":cases}),
    )
}
