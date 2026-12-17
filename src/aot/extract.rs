//! Check Lean declarations before extraction, then validate the typed
//! AirR control flow against the original body or a proven equation.
mod euclid;
use super::{Cfg, Project, Ty, check, publish_text, structured};
use crate::CommandError;
use airr_proof_ir::{BinderInfo, Declaration, Expr, ExprId, Kind, Level, Pending, Safety};
use anyhow::{Context, Result, bail, ensure};
use euclid::Euclid;
use std::ffi::OsString;
use std::fs::File;
use std::io::{BufReader, Read};
use std::path::Path;

const USAGE: &str = "Usage: airr extract [--offline] --entry NAME FILE.ndjson (-o FILE.airr | --verify-airr FILE.airr)
  [--check-theorem NAME]... [--equation THEOREM [--equivalence THEOREM]]
  [--proof-axioms=airr-strict|lean-compatible]
Extract a polymorphic data projection or supply a Euclidean recurrence and Nat.mod_lt.
--verify-airr checks an existing implementation without writing it.";

#[derive(Default)]
struct Evidence<'a> {
    theorems: Vec<&'a str>,
    equation: Option<&'a str>,
    equivalence: Option<&'a str>,
}

pub(crate) fn command(args: &[OsString], mut cfg: Cfg) -> Result<(), CommandError> {
    let usage = || CommandError::Usage(USAGE.into());
    let (mut input, mut output, mut entry) = (None, None, None);
    let mut evidence = Evidence::default();
    let mut verify = false;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("-h" | "--help") => {
                println!("{USAGE}");
                return Ok(());
            }
            Some("--offline") => (),
            Some("--entry") if entry.is_none() => {
                entry = Some(args.next().and_then(|s| s.to_str()).ok_or_else(usage)?)
            }
            Some("--check-theorem") => evidence
                .theorems
                .push(args.next().and_then(|s| s.to_str()).ok_or_else(usage)?),
            Some("--equation") if evidence.equation.is_none() => {
                evidence.equation = Some(args.next().and_then(|s| s.to_str()).ok_or_else(usage)?)
            }
            Some("--equivalence") if evidence.equivalence.is_none() => {
                evidence.equivalence = Some(args.next().and_then(|s| s.to_str()).ok_or_else(usage)?)
            }
            Some(flag) if flag.starts_with("--proof-axioms=") => {
                cfg.set_proof_policy(&flag["--proof-axioms=".len()..])
                    .map_err(CommandError::Usage)?;
            }
            Some(flag @ ("-o" | "--verify-airr")) if output.is_none() => {
                verify = flag == "--verify-airr";
                output = Some(Path::new(args.next().ok_or_else(usage)?))
            }
            Some(file) if !file.starts_with('-') && input.is_none() => {
                input = Some(Path::new(file))
            }
            _ => {
                return Err(CommandError::Usage(format!(
                    "unexpected argument {}\n{USAGE}",
                    arg.to_string_lossy()
                )));
            }
        }
    }
    let (Some(input), Some(output), Some(entry)) = (input, output, entry) else {
        return Err(usage());
    };
    if output.extension().is_none_or(|e| e != "airr") {
        return Err(CommandError::Usage(
            "extract requires an .airr output".into(),
        ));
    }
    if input == output
        || input
            .canonicalize()
            .is_ok_and(|p| output.canonicalize().ok() == Some(p))
    {
        return Err(CommandError::Usage(
            "extraction input and output must be distinct".into(),
        ));
    }
    if evidence.equivalence.is_some() && evidence.equation.is_none() {
        return Err(CommandError::Usage(
            "--equivalence requires --equation".into(),
        ));
    }
    cfg.offline = true;
    extract(input, output, entry, evidence, verify, &cfg).map_err(|e| {
        CommandError::Failure(format!(
            "ExtractionError  {}  {entry}: {e:#}",
            input.display()
        ))
    })
}

fn extract(
    input: &Path,
    output: &Path,
    entry: &str,
    evidence: Evidence<'_>,
    verify: bool,
    cfg: &Cfg,
) -> Result<()> {
    const LIMIT: u64 = 64 << 20;
    let file = File::open(input)?;
    ensure!(
        file.metadata()?.len() <= LIMIT,
        "Lean export exceeds 64 MiB"
    );
    let mut reader = BufReader::new(file.take(LIMIT + 1));
    let env = Pending::read(&mut reader)?;
    ensure!(reader.get_ref().limit() != 0, "Lean export exceeds 64 MiB");
    let decl = env.find(entry).context("unknown Lean declaration")?;
    let mut kernel =
        env.library_with_policy(Default::default(), cfg.proof_policy.unwrap_or_default());
    let value = match decl.kind {
        Kind::Theorem { .. } => {
            kernel.check_named(entry, true)?;
            bail!("checked theorem is erased and has no runtime entry")
        }
        Kind::Definition {
            safety: Safety::Safe,
            value,
            ..
        } => value,
        _ => bail!("expected a safe, transparent Lean definition"),
    };
    let definition = kernel
        .check_named(entry, false)
        .context("definition failed kernel checking")?;
    let used =
        |checked: airr_proof_ir::Checked<'_>| checked.axiom_report().used.unwrap_or_default();
    eprintln!(
        "Lean definition {entry} checked axioms={:?}",
        used(definition)
    );
    let Evidence {
        theorems,
        equation,
        equivalence,
    } = evidence;
    for name in theorems
        .into_iter()
        .chain(equation)
        .chain(equation.map(|_| "Nat.mod_lt"))
        .chain(equivalence)
    {
        let theorem = kernel
            .check_named(name, true)
            .with_context(|| format!("failed to check theorem {name}"))?;
        eprintln!(
            "Lean theorem {name} checked, erased axioms={:?}",
            used(theorem)
        );
    }

    let name = entry.rsplit('.').next().unwrap();
    ensure!(
        structured::ident(name).is_some(),
        "expected a simple AirR and Rust identifier"
    );
    let (model, inputs, generated) = if let Some(eq) = equation {
        Euclid::check_primitives(&env, equivalence.is_some())?;
        let rule = Euclid::from_lean(&env, entry, eq)
            .context("expected a Euclidean equation for the selected definition")?;
        if let Some(proof) = equivalence {
            ensure!(
                rule.equivalence(&env, entry, proof).is_some(),
                "expected an equivalence between Euclid.Runs and the selected definition"
            );
        }
        (Model::Euclid(rule, eq), vec![Ty::Nat; 2], rule.source(name))
    } else {
        let rule = Projection::from_lean(&env, decl, value)
            .context("expected a polymorphic data projection or an explicit --equation")?;
        (
            Model::Projection(rule),
            vec![Ty::type_parameter("T"); rule.arity],
            rule.source(name),
        )
    };
    let source = if verify {
        std::fs::read_to_string(output)?
    } else {
        generated
    };
    let arena = typed_arena::Arena::new();
    let path = output.to_string_lossy();
    let project = Project::open(
        output,
        Some(source.clone()),
        path.to_string(),
        &arena,
        false,
        cfg,
    )
    .map_err(|e| anyhow::anyhow!("{}", e.at(&path)))?;
    check::check_file(&project, 0, None).map_err(|e| anyhow::anyhow!("{}", e.at(&path)))?;
    let file = &project.modules[0].file;
    let function = file
        .functions
        .iter()
        .find(|f| f.name == name && f.is_module_export())
        .context("missing public AirR entry")?;
    ensure!(
        !function.is_async
            && !function.tile
            && !function.return_origins.is_reference()
            && !function.contract.active()
            && function
                .parameters
                .iter()
                .all(|p| !p.reference && !p.mutable),
        "expected a pure data signature"
    );
    let program = check::typed_entry(&project, name, &inputs)
        .map_err(|e| anyhow::anyhow!("{}", e.at(&path)))?;
    match model {
        Model::Projection(rule) => {
            ensure!(
                super::directory::generic_projection(function)
                    && Projection::from_airr(&program) == Some(rule),
                "typed AirR result differs from the Lean projection"
            );
            eprintln!(
                "AirR projection {name} checked arity={} argument={}",
                rule.arity, rule.argument
            );
        }
        Model::Euclid(rule, eq) => {
            ensure!(
                !function.is_generic() && rule.matches(&program),
                "typed AirR loop differs from the Lean equation"
            );
            eprintln!("AirR loop {name} checked equation={eq} decrease=Nat.mod_lt");
            if let Some(proof) = equivalence {
                eprintln!("AirR equivalence {name} checked theorem={proof} model=Euclid.Runs");
            }
        }
    }
    if !verify {
        publish_text(output, &source).map_err(anyhow::Error::msg)?;
    }
    Ok(())
}

enum Model<'a> {
    Projection(Projection),
    Euclid(Euclid, &'a str),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Projection {
    arity: usize,
    argument: usize,
}

impl Projection {
    // Match ∀ {α : Sort u}, α → … → α at data universes. In each
    // successive binder, α is one de Bruijn index further out.
    fn from_lean(env: &Pending, decl: &Declaration, value: ExprId) -> Option<Self> {
        let ([u], Expr::Forall(t), Expr::Lam(v)) =
            (&decl.level_params[..], env.expr(decl.ty), env.expr(value))
        else {
            return None;
        };
        if t.info != BinderInfo::Implicit || v.info != t.info
            || ![t.domain, v.domain].iter().all(|&d| {
                matches!(env.expr(d), Expr::Sort(l) if matches!(env.level(*l), Level::Param(p) if p == u))
            }) {
            return None;
        }
        let (mut ty, mut body) = (t.body, v.body);
        let mut arity = 0;
        while let (Expr::Forall(t), Expr::Lam(v)) = (env.expr(ty), env.expr(body)) {
            if t.info != BinderInfo::Default
                || v.info != t.info
                || ![t.domain, v.domain]
                    .iter()
                    .all(|&d| matches!(env.expr(d), Expr::BVar(i) if *i == arity))
            {
                return None;
            }
            arity += 1;
            (ty, body) = (t.body, v.body);
        }
        let (Expr::BVar(result), Expr::BVar(i)) = (env.expr(ty), env.expr(body)) else {
            return None;
        };
        if *result != arity || *i >= arity {
            return None;
        }
        Some(Self {
            arity: arity as usize,
            argument: (arity - 1 - i) as usize,
        })
    }

    fn source(self, name: &str) -> String {
        // Alpha-rename the binders instead of splicing Lean names into code.
        let param = |i| {
            if i == 0 {
                "a".to_owned()
            } else {
                format!("a{i}")
            }
        };
        let args = (0..self.arity)
            .map(|i| format!("{}: T", param(i)))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "pub fn {name}<T>({args}) -> T {{ {} }}\n",
            param(self.argument)
        )
    }

    fn from_airr(program: &check::Checked) -> Option<Self> {
        let ([block], [result]) = (&program.blocks[..], &program.outputs[..]) else {
            return None;
        };
        if !matches!(block.end, Some(check::Terminator::Return)) {
            return None;
        }
        let mut origins = Vec::new();
        for (id, step) in program.steps.iter().enumerate() {
            if step.ty.parameter_name() != Some("T") {
                return None;
            }
            let arg = match step.instruction {
                check::Instruction::BlockArgument(i) if block.arguments.get(i) == Some(&id) => i,
                check::Instruction::Alias(source) => *origins.get(source)?,
                _ => return None,
            };
            origins.push(arg);
        }
        Some(Self {
            arity: block.arguments.len(),
            argument: *origins.get(*result)?,
        })
    }
}
