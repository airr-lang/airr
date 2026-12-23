mod batches;
mod parallel;
mod resident;
mod selection;
mod survey;
use airr_proof_ir::{
    Authority, AxiomPolicy, AxiomReport, Bundle, BundleInput, Kind, LibraryBudget, LibraryUsage,
    Limit, LoadLimits, Module, Pending, ProofConfig, RootManifest, bundle_with_origins, emit_proof,
    pack,
};
use anyhow::{Context, Result, bail};
use std::{
    env,
    io::{self, Write},
    time::Instant,
};

fn read(path: &str, name: &str) -> Result<Pending> {
    Pending::open_roots(path, &[name.into()])
        .with_context(|| format!("{path}, requested declaration {name}"))
}

#[derive(Default, Clone)]
struct Formal {
    policy: Authority,
    report: bool,
    budget: Option<LibraryBudget>,
    totals: selection::Totals,
    helpers: Vec<(String, String)>,
}

impl Formal {
    fn parse(args: &mut Vec<String>) -> Result<Self> {
        let mut options = Self::default();
        let Some(command) = args.first().cloned() else {
            return Ok(options);
        };
        if !matches!(
            command.as_str(),
            "--check" | "--verify" | "--reference" | "--library-reference"
        ) {
            return Ok(options);
        }
        let mut policy = None;
        let mut shared = false;
        let mut limits = vec![];
        let mut rest = Vec::new();
        let mut root = None;
        let mut args_iter = args.drain(..);
        while let Some(arg) = args_iter.next() {
            if arg == "--proof-root" {
                anyhow::ensure!(root.is_none(), "duplicate --proof-root");
                root = Some(args_iter.next().context("missing proof root directory")?);
                options.report = true;
            } else if let Some(value) = arg.strip_prefix("--proof-axioms=") {
                anyhow::ensure!(policy.is_none(), "duplicate --proof-axioms");
                policy = Some(value.parse::<AxiomPolicy>().map_err(anyhow::Error::msg)?);
                options.report = true;
            } else if arg == "--proof-report" {
                options.report = true;
            } else if arg == "--proof-helper" && command == "--verify" {
                let mut operand = || args_iter.next().filter(|s| !s.starts_with("--"));
                let goal = operand().context("missing helper target")?;
                let proof = operand().context("missing helper proof")?;
                options.helpers.push((goal, proof));
            } else if arg == "--proof-library" && matches!(command.as_str(), "--check" | "--verify")
            {
                shared = true;
            } else if matches!(command.as_str(), "--check" | "--verify")
                && matches!(
                    arg.as_str(),
                    "--depth" | "--local-frames" | "--local-terms" | "--expansion"
                )
            {
                let value = args_iter
                    .next()
                    .with_context(|| format!("missing {arg} value"))?;
                limits.push((arg, value));
            } else if arg.starts_with("--proof-") || arg.starts_with("--allow-axiom") {
                bail!("unsupported formal proof option {arg}");
            } else {
                rest.push(arg);
            }
        }
        drop(args_iter);
        options.budget = LibraryBudget::for_shared_options(
            shared,
            limits
                .iter()
                .map(|(flag, value)| (flag.as_str(), value.as_str())),
        )?;
        options.policy = match root {
            Some(dir) => ProofConfig::read(std::path::Path::new(&dir), policy)?.authority()?,
            None => policy.unwrap_or_default().into(),
        };
        *args = rest;
        Ok(options)
    }

    fn emit(&self, report: &AxiomReport) {
        if self.report {
            eprintln!(
                "axioms {}",
                serde_json::to_string(report).expect("serializable report")
            );
        }
    }

    fn rejected(&self, name: &str, error: &anyhow::Error) {
        self.emit(&AxiomReport::rejected(self.policy.clone(), name, error));
    }
}

fn assumptions(report: &AxiomReport) -> String {
    match report.used.as_deref() {
        Some([]) => "no axioms".into(),
        Some(names) => format!("axioms {names:?}"),
        None => "rejected".into(),
    }
}

fn main() -> Result<()> {
    let mut args: Vec<_> = env::args().skip(1).collect();
    let mut formal = Formal::parse(&mut args)?;
    if formal.report
        && let Some(budget) = formal.budget
    {
        eprintln!("proof-budget {}", serde_json::to_string(&budget)?);
    }
    let (path, name) = match args.as_slice() {
        [flag, input, rest @ ..] if flag == "--check-nvfp4" => {
            use airr_proof_ir::vc::gpu::nvfp4::{Certificate, Dot};
            let dot: Dot = serde_json::from_slice(&std::fs::read(input)?)?;
            match rest {
                [] => println!("{}", serde_json::to_string_pretty(&dot.prove()?)?),
                [evidence] => {
                    let proof: Certificate = serde_json::from_slice(&std::fs::read(evidence)?)?;
                    dot.verify(&proof)?;
                    println!("NVFP4 ordered f32 dot verified");
                }
                _ => bail!("expected --check-nvfp4 INPUT.json [CERTIFICATE.json]"),
            }
            return Ok(());
        }
        [flag, config, catalog, base, run, out, opts @ ..] if flag == "--review-history" => {
            return batches::review(
                config.as_ref(),
                catalog.as_ref(),
                base.as_ref(),
                run.as_ref(),
                out.as_ref(),
                opts,
            );
        }
        [
            flag,
            config,
            catalog,
            base,
            run,
            out,
            init,
            std_count,
            mathlib,
        ] if flag == "--assemble-unified" => {
            return batches::assemble_unified(
                config.as_ref(),
                catalog.as_ref(),
                base.as_ref(),
                run.as_ref(),
                out.as_ref(),
                [init.parse()?, std_count.parse()?, mathlib.parse()?],
            );
        }
        [flag, config, catalog, history, run, out] if flag == "--save-baseline" => {
            return batches::save(
                config.as_ref(),
                catalog.as_ref(),
                history.as_ref(),
                run.as_ref(),
                out.as_ref(),
            );
        }
        [flag, run, directory, opts @ ..] if flag == "--verify-unified" => {
            return batches::verify_unified(run.as_ref(), directory.as_ref(), opts);
        }
        [
            flag,
            config,
            catalog,
            latest,
            base,
            run,
            out,
            size,
            opts @ ..,
        ] if flag == "--extend-history" => {
            return batches::extend(
                config.as_ref(),
                catalog.as_ref(),
                latest.as_ref(),
                base.as_ref(),
                run.as_ref(),
                out.as_ref(),
                size.parse()?,
                opts,
            );
        }
        [flag, config, catalog, out, dirs @ ..] if flag == "--batch-history" => {
            return batches::history(config.as_ref(), catalog.as_ref(), out.as_ref(), dirs);
        }
        [flag, config, catalog, low, high, out, size, opts @ ..] if flag == "--batch-library" => {
            return batches::run(
                config.as_ref(),
                catalog.as_ref(),
                low,
                high,
                out.as_ref(),
                size.parse()?,
                opts,
            );
        }
        [flag, config, project, out] if flag == "--catalog" => {
            return batches::extract(config.as_ref(), project.as_ref(), out.as_ref());
        }
        [flag, config, out, files @ ..] if flag == "--prepare-library" && !files.is_empty() => {
            let files = files.iter().map(Into::into).collect::<Vec<_>>();
            let plan = RootManifest::prepare(config.as_ref(), out.as_ref(), &files)?;
            println!(
                "{} public roots (pending bundle and kernel check)",
                plan.entries().count()
            );
            return Ok(());
        }
        [flag, before, after] if flag == "--compare-surveys" || flag == "--compare-trials" => {
            return survey::compare(before, after, flag == "--compare-trials");
        }
        [flag, path, options @ ..] if flag == "--survey" => return survey::run(path, options),
        [flag, path, options @ ..] if flag == "--resident" => {
            return resident::run(path, options);
        }
        [flag, path, options @ ..] if flag == "--compat" => {
            return survey::compatibility(path, options);
        }
        [flag, path, names @ ..] if flag == "--profile" && !names.is_empty() => {
            return survey::profile(path, names, None);
        }
        [flag, path, names @ ..] if flag == "--library" && !names.is_empty() => {
            return survey::library(path, names);
        }
        [flag, path, name, alias, options @ ..]
            if flag == "--library-reference" || flag == "--reference" =>
        {
            anyhow::ensure!(
                flag == "--library-reference" || options.is_empty(),
                "per-root reference uses fixed budgets"
            );
            let mut budget = Default::default();
            let mut options = options.iter();
            while let Some(flag) = options.next() {
                survey::budget_option(&mut budget, flag, options.next())?;
            }
            if formal.report && flag == "--library-reference" {
                eprintln!("proof-budget {}", serde_json::to_string(&budget)?);
            }
            let (data, report) = read(path, name)
                .and_then(|env| {
                    env.export_reference_with_policy(
                        name,
                        alias,
                        (flag == "--library-reference").then_some(budget),
                        formal.policy.clone(),
                    )
                })
                .inspect_err(|e| formal.rejected(alias, e))?;
            formal.emit(&report);
            io::stdout().lock().write_all(data.as_bytes())?;
            return Ok(());
        }
        [flag, path] if flag == "--emit" => {
            let source = std::fs::read_to_string(path).with_context(|| path.to_owned())?;
            let export = emit_proof(&source).with_context(|| path.to_owned())?;
            io::stdout().lock().write_all(export.as_bytes())?;
            return Ok(());
        }
        [flag, target, rest @ ..] if flag == "--bundle" => {
            let mut args = rest.iter();
            let mut capacity = 8usize << 20;
            let mut inputs = Vec::<BundleInput>::new();
            let mut origins = vec![];
            let mut manifest = None;
            while let Some(flag) = args.next() {
                match flag.as_str() {
                    "--roots" => {
                        anyhow::ensure!(manifest.is_none(), "duplicate --roots");
                        manifest = Some(RootManifest::open(
                            args.next().context("missing root manifest")?,
                        )?);
                    }
                    "--origins" => origins.push(args.next().context("missing origin file")?.into()),
                    "--module" => inputs.push(BundleInput {
                        module: args.next().context("missing module name")?.clone(),
                        path: args.next().context("missing module file")?.into(),
                        exports: vec![],
                    }),
                    "--export" => inputs
                        .last_mut()
                        .context("expected --module before --export")?
                        .exports
                        .push(args.next().context("missing root")?.clone()),
                    "--max-bytes" => {
                        capacity = args.next().context("missing byte capacity")?.parse()?
                    }
                    _ => bail!("unknown bundle option {flag}"),
                }
            }
            let stats = if let Some(plan) = manifest {
                let [source] = inputs.as_slice() else {
                    bail!("--roots requires one --module input")
                };
                plan.bundle(target, capacity, source, &origins)?
            } else {
                bundle_with_origins(target, capacity, &inputs, &origins)?
            };
            println!(
                "{} roots, {} declarations, {} shared, {} chunks, {} bytes, {} reused bytes, {} index bytes, {} reused index bytes (pending kernel check)",
                stats.roots,
                stats.declarations,
                stats.shared,
                stats.chunks,
                stats.bytes,
                stats.reused_bytes,
                stats.index_bytes,
                stats.reused_index_bytes
            );
            return Ok(());
        }
        [flag, path] if flag == "--list" && path.ends_with(".airpi") => {
            for (root, module) in Bundle::open(path)?.roots() {
                println!("pub {root} in {module} (pending kernel check)");
            }
            return Ok(());
        }
        [flag, path, names @ ..] if flag == "--audit" && !names.is_empty() => {
            use std::collections::HashSet;
            let data = Pending::open_roots(path, names)?;
            let mut union = HashSet::new();
            let mut common = None::<HashSet<_>>;
            for name in names {
                let d = data
                    .find(name)
                    .with_context(|| format!("unknown root {name}"))?;
                let deps = data.dependencies(d.name).unwrap();
                let mut axioms = deps
                    .axioms
                    .iter()
                    .map(|&n| data.display_name(n))
                    .collect::<Vec<_>>();
                axioms.sort();
                println!(
                    "{name}: {} dependencies, axioms {axioms:?}",
                    deps.names.len()
                );
                union.extend(deps.names.iter().copied());
                match &mut common {
                    Some(c) => c.retain(|n| deps.names.contains(n)),
                    None => common = Some(deps.names),
                }
            }
            println!(
                "{} roots, {} common dependencies, {} distinct dependencies, {} declarations (pending kernel check)",
                names.len(),
                common.unwrap().len(),
                union.len(),
                data.declarations().count()
            );
            return Ok(());
        }
        [flag, input, output, rest @ ..] if flag == "--pack" => {
            let mut exports = vec![];
            for pair in rest.chunks(2) {
                anyhow::ensure!(
                    pair.len() == 2 && pair[0] == "--export",
                    "expected --export NAME"
                );
                exports.push(pair[1].clone());
            }
            return pack(input, output, &exports).with_context(|| output.to_owned());
        }
        [flag, path] if flag == "--list" => {
            let module = Module::open(path)?;
            let mut out = io::BufWriter::new(io::stdout().lock());
            writeln!(
                out,
                "pending kernel check, directory {} bytes, Lean {}",
                module.directory_bytes(),
                module.metadata.lean.version
            )?;
            for e in module.entries() {
                let deps = module
                    .dependencies(e)
                    .map(|d| d.display())
                    .collect::<Vec<_>>();
                writeln!(
                    out,
                    "{} {} {} -> {}",
                    if e.public { "pub" } else { "private" },
                    e.kind(),
                    e.name.display(),
                    deps.join(", ")
                )?;
            }
            return Ok(());
        }
        [flag, path, name] if flag == "--signature" => {
            let module = Module::open(path)?;
            println!("read {} bytes", module.signature_bytes());
            print!("{}", module.signature(name)?);
            return Ok(());
        }
        [path, name] if !path.starts_with("--") => (path, name),
        [flag, path, names @ ..] if flag == "--check" && !names.is_empty() => {
            let rejected = selection::check(path, names, &mut formal)?;
            if formal.report && formal.budget.is_some() {
                eprintln!("proof-usage {}", serde_json::to_string(&formal.totals)?);
            }
            if formal.totals.untested > 0 {
                bail!(
                    "{} declaration(s) rejected, {} untested",
                    rejected - formal.totals.untested,
                    formal.totals.untested
                );
            }
            anyhow::ensure!(rejected == 0, "{rejected} declaration(s) rejected");
            return Ok(());
        }
        [flag, target, path, name, rest @ ..] if flag == "--verify" && rest.len() <= 1 => {
            let proof = rest.first().unwrap_or(name);
            let mut goals = vec![name.clone()];
            goals.extend(formal.helpers.iter().map(|(goal, _)| goal.clone()));
            let env = Pending::open_roots(target, &goals)
                .with_context(|| format!("{target}, requested declaration {name}"))
                .inspect_err(|e| formal.rejected(name, e))?;
            let candidate = read(path, proof).inspect_err(|e| formal.rejected(name, e))?;
            let helpers: Vec<_> = formal
                .helpers
                .iter()
                .map(|(target, proof)| (target.as_str(), proof.as_str()))
                .collect();
            let options = airr_proof_ir::ProofOptions {
                policy: formal.policy.clone(),
                budget: formal.budget,
            };
            let result = env
                .verify_as_with_helpers(name, candidate, proof, &helpers, options)
                .inspect_err(|e| formal.rejected(name, e))?;
            let report = result.axiom_report();
            formal.emit(&report);
            let goal = if proof == name {
                String::new()
            } else {
                format!(" ({name})")
            };
            println!(
                "{proof} verified against {target}{goal}, {} dependencies, {}",
                result.dependencies().count(),
                assumptions(&report)
            );
            return Ok(());
        }
        _ => bail!(
            "usage: airr-proof-ir FILE THEOREM\n       airr-proof-ir --check-nvfp4 INPUT.json [CERTIFICATE.json]\n       airr-proof-ir --resident FILE [--sha256 DIGEST] [--origins FILE] [--root-list FILE]\n       airr-proof-ir --compat FILE [--resources] [--compare-generics] [--batch-roots N [--batch-workers N]] [--load-root PUBLIC]... [--allow-axiom NAME]... [BUDGET OPTIONS] DECLARATION...\n       airr-proof-ir --profile FILE DECLARATION...\n       airr-proof-ir --library FILE [--depth N] [--local-frames N] [--total-frames N] [--local-terms N] [--expansion N] [--total-terms N] [--instances N] [--visits N] [--arena-bytes N] DECLARATION...\n       airr-proof-ir --library-reference FILE THEOREM ALIAS [BUDGET OPTIONS]\n       airr-proof-ir --catalog CONFIG MATHLIB OUT\n       airr-proof-ir --batch-history CONFIG CATALOG OUT BATCH_DIR...\n       airr-proof-ir --extend-history CONFIG CATALOG LATEST BASE RUN OUT SIZE --depth N [BUDGET OPTIONS] (--coverage | --accept SOURCE TOOL AIRR)\n       airr-proof-ir --review-history CONFIG CATALOG BASE RUN OUT [--paired RUN] [--evidence INDEX DIR]... (--coverage | --depth N [BUDGET OPTIONS] --accept SOURCE TOOL AIRR)\n       airr-proof-ir --save-baseline CONFIG CATALOG HISTORY RUN OUT\n       airr-proof-ir --assemble-unified CONFIG CATALOG BASE RUN OUT INIT STD MATHLIB\n       airr-proof-ir --verify-unified RUN DIR --depth N [BUDGET OPTIONS] --accept TOOL AIRR\n       airr-proof-ir --batch-library CONFIG CATALOG (LOW.log HIGH.log | --scan DEPTH | --trials FILE | --history DIR) OUT SIZE [--depth N (required for --trials and --history)] [--after PREVIOUS.log] [--after-batch DIR]... [--retry-results RESULTS.ndjson] [--batch-workers N] [--arena-bytes N] [--local-frames N] [--local-terms N] [--expansion N] [--coverage [--merge-retry BATCH RETRY_BATCH_DIR]... | --accept SOURCE AIRR [BATCHES|pending|resume]]\n       airr-proof-ir --survey FILE.ndjson [--library [--batch-roots N [--batch-workers N | --fill-gaps PREVIOUS.log]] [--lean-compatible] [BUDGET OPTIONS]] [--list-checked] [--blockers] [--outcomes]\n       airr-proof-ir --compare-surveys BEFORE.log AFTER.log\n       airr-proof-ir --compare-trials BEFORE.log AFTER.log\n       airr-proof-ir --pack FILE.ndjson FILE.airp [--export NAME]...\n       airr-proof-ir --list FILE.airp|FILE.airpi\n       airr-proof-ir --audit FILE ROOT...\n       airr-proof-ir --prepare-library CONFIG OUT ORIGINS...\n       airr-proof-ir --bundle DIR|FILE.airpi [--max-bytes N] [--origins FILE] --module NAME FILE (--export ROOT... | --roots MANIFEST.json)\n       airr-proof-ir --signature FILE.airp NAME\n       airr-proof-ir --reference FILE THEOREM ALIAS\n       airr-proof-ir --check FILE|DIR (DECLARATION... | --roots MANIFEST.json) [--proof-library [--depth N] [--local-frames N] [--local-terms N] [--expansion N]] [--max-load-bytes N] [--max-records N]\n       airr-proof-ir --verify TARGET FILE THEOREM [CANDIDATE] [--proof-helper TARGET PROOF]... [--proof-library [BUDGET OPTIONS]]\nFormal check, verify and reference options: [--proof-axioms=airr-strict|lean-compatible] [--proof-root DIRECTORY] [--proof-report]\n       airr-proof-ir --emit FILE.airr"
        ),
    };
    let start = Instant::now();
    let data = read(path, name)?;
    let elapsed = start.elapsed();
    let root = data
        .find(name)
        .with_context(|| format!("unknown theorem {name}"))?;
    let Kind::Theorem { value, .. } = root.kind else {
        bail!("{name} is not a theorem");
    };
    let deps = data.dependencies(root.name).unwrap();
    let mut axioms: Vec<_> = deps.axioms.iter().map(|&n| data.display_name(n)).collect();
    axioms.sort();
    println!(
        "{name} (pending kernel check), Lean {}, export {}",
        data.metadata.lean.version, data.metadata.format.version
    );
    println!(
        "statement nodes {}, proof nodes {}, dependencies {}, axioms {:?}",
        data.walk(root.ty).count(),
        data.walk(value).count(),
        deps.names.len(),
        axioms
    );
    let stats = data.statistics();
    println!(
        "import {elapsed:?}, {} declarations, {} names, {} levels, {} expressions",
        stats.declarations, stats.names, stats.levels, stats.expressions
    );
    println!(
        "max depth {}, shared {} ({:.2}%), {:?}",
        stats.max_depth,
        stats.shared,
        100.0 * stats.shared as f64 / stats.expressions as f64,
        stats.kinds
    );
    Ok(())
}

fn check_batch(
    path: &str,
    index: &Bundle,
    names: &[String],
    limits: LoadLimits,
    plan: Option<&RootManifest>,
    formal: &mut Formal,
) -> usize {
    if formal.totals.exhausted.is_some() {
        return formal.untested(names);
    }
    let start = Instant::now();
    let load = || {
        if let Some(plan) = plan {
            plan.check_index(index, names)?;
        }
        index.load_with_limits(names, limits)
    };
    match load() {
        Ok(data) => check_roots(path, &data, names, start.elapsed(), formal),
        // Isolate a missing or damaged private fragment from other roots.
        Err(_) if names.len() > 1 => {
            let (left, right) = names.split_at(names.len() / 2);
            check_batch(path, index, left, limits, plan, formal)
                + check_batch(path, index, right, limits, plan, formal)
        }
        Err(e) => {
            formal.rejected(&names[0], &e);
            eprintln!("{path}: {}: {e:#}", names[0]);
            1
        }
    }
}

fn check_roots(
    path: &str,
    data: &Pending,
    names: &[String],
    import: std::time::Duration,
    formal: &mut Formal,
) -> usize {
    let mut checker = data.checker_with_policy(formal.policy.clone());
    let mut library = formal.budget.map(|budget| {
        data.library_with_policy(formal.totals.remaining(budget), formal.policy.clone())
    });
    let mut rejected = 0;
    for (i, name) in names.iter().enumerate() {
        if formal.totals.exhausted.is_some() {
            rejected += formal.untested(&names[i..]);
            break;
        }
        let start = Instant::now();
        let result = match &mut library {
            Some(shared) => shared.check_named(name, false),
            None => checker.check_named(name, false),
        };
        match result {
            Ok(checked) => {
                let report = checked.axiom_report();
                formal.emit(&report);
                let usage = assumptions(&report);
                let root = data.find(name).unwrap();
                if let Kind::Inductive { ref ctors, .. } = root.kind {
                    let group = data
                        .groups()
                        .iter()
                        .find(|g| g.types.contains(&root.name))
                        .unwrap();
                    println!(
                        "{name} checked, constructors {}, recursors {}, {usage}",
                        ctors.len(),
                        group.recs.len()
                    );
                } else {
                    let prefix = if matches!(root.kind, Kind::Definition { .. }) {
                        "definition "
                    } else {
                        ""
                    };
                    println!(
                        "{prefix}{name} checked, {} dependencies, {usage}",
                        checked.dependencies().count()
                    );
                }
            }
            Err(e) => {
                formal.rejected(name, &e);
                formal.totals.exhausted = library.as_ref().and_then(|lib| lib.exhausted());
                rejected += 1;
                eprintln!("{path}: {name}: {e:#}");
            }
        }
        if env::var_os("AIRR_PROOF_TIMINGS").is_some() {
            eprintln!("import {import:?}, kernel {name} {:?}", start.elapsed());
        }
    }
    if let Some(shared) = library {
        formal.totals.record(shared.usage());
    }
    rejected
}
