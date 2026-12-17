//! Project-selected declaration syntax and checked host rewrites.
mod build;
mod offload;
pub(crate) use offload::partition;

use crate::cfg::Cfg;
use airr_plugin::{CheckedAdd, Registry, Rule};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    sync::OnceLock,
};

static LINKED: OnceLock<Registry> = OnceLock::new();

pub(super) fn install(registry: Registry) {
    assert!(
        LINKED.set(registry).is_ok(),
        "compiler registry already installed"
    );
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plugin {
    path: PathBuf,
    package: String,
}

#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct Pipeline {
    #[serde(default)]
    after_check: Vec<String>,
    offload: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Compiler {
    plugins: BTreeMap<String, Plugin>,
    #[serde(default)]
    pipeline: Pipeline,
    #[serde(default)]
    syntax: BTreeMap<String, String>,
}

#[derive(Default)]
pub(crate) struct Options {
    pub trust: bool,
    pub explain: bool,
    pub locked: bool,
}

pub(crate) fn prepare(file: &Path, cfg: &mut Cfg, options: &Options) -> Result<()> {
    let Ok(source) = file.canonicalize() else {
        return Ok(());
    };
    let Some(path) = source
        .ancestors()
        .map(|p| p.join("AirR.toml"))
        .find(|p| p.is_file())
    else {
        return Ok(());
    };
    let root = path.parent().unwrap();
    // Let the normal package loader diagnose unrelated malformed manifests.
    let Ok(manifest) = fs::read_to_string(&path)?.parse::<toml::Table>() else {
        return Ok(());
    };
    let Some(section) = manifest.get("compiler") else {
        return Ok(());
    };
    ensure!(
        source.is_file(),
        "compiler plugins currently require a single host source"
    );
    let compiler: Compiler = section.clone().try_into()?;
    let passes = compiler.pipeline.after_check;
    let offload = compiler.pipeline.offload;
    let syntax = compiler.syntax;
    if passes.is_empty() && syntax.is_empty() && offload.is_none() {
        return Ok(());
    }
    let active = passes
        .iter()
        .chain(syntax.values())
        .chain(offload.iter())
        .map(|name| {
            name.split_once('/')
                .map(|(alias, _)| alias)
                .context("pass must use alias/name")
        })
        .collect::<Result<BTreeSet<_>>>()?;
    let mut declarations = BTreeSet::new();
    let mut entries = BTreeSet::new();
    let mut planners = BTreeSet::new();
    let mut packages = BTreeMap::new();
    for (alias, plugin) in compiler.plugins {
        if !active.contains(alias.as_str()) {
            continue;
        }
        ensure!(
            alias
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_')
                && !alias.is_empty(),
            "invalid plugin alias {alias}"
        );
        let dir = root.join(plugin.path).canonicalize()?;
        let cargo = fs::read_to_string(dir.join("Cargo.toml"))?.parse::<toml::Table>()?;
        let package = cargo.get("package").context("missing plugin package")?;
        ensure!(
            package.get("name").and_then(|s| s.as_str()) == Some(plugin.package.as_str()),
            "package name mismatch for {alias}"
        );
        let metadata = package
            .get("metadata")
            .and_then(|m| m.get("airr"))
            .context("missing package.metadata.airr")?;
        for item in metadata
            .get("syntax")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let name = item
                .get("name")
                .and_then(|v| v.as_str())
                .context("syntax name")?;
            ensure!(
                item.get("input").and_then(|v| v.as_str()) == Some("airr.items.v1"),
                "unsupported syntax input for {alias}/{name}"
            );
            ensure!(
                entries.insert(format!("{alias}/{name}")),
                "duplicate syntax {name}"
            );
        }
        for item in metadata
            .get("passes")
            .and_then(|v| v.as_array())
            .into_iter()
            .flatten()
        {
            let name = item
                .get("name")
                .and_then(|v| v.as_str())
                .context("pass name")?;
            if item.get("stage").and_then(|v| v.as_str()) == Some("plan") {
                ensure!(
                    item.get("input").and_then(|v| v.as_str()) == Some("airr.tensor.f32.v1"),
                    "unsupported graph version for {alias}/{name}"
                );
                ensure!(
                    planners.insert(format!("{alias}/{name}")),
                    "duplicate planner {name}"
                );
                continue;
            }
            ensure!(
                item.get("stage").and_then(|v| v.as_str()) == Some("after_check")
                    && item.get("input").and_then(|v| v.as_str()) == Some("airr.func.v1"),
                "unsupported stage or IR version for {alias}/{name}"
            );
            ensure!(
                declarations.insert(format!("{alias}/{name}")),
                "duplicate pass {name}"
            );
        }
        packages.insert(alias, (plugin.package, dir));
    }
    for (name, entry) in &syntax {
        ensure!(
            name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
                && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
                && !matches!(
                    name.as_str(),
                    "vec" | "print" | "println" | "format" | "assert" | "assert_eq"
                ),
            "invalid or reserved syntax name {name}"
        );
        ensure!(entries.contains(entry), "unknown plugin syntax {entry}");
    }
    let mut seen = BTreeSet::new();
    if let Some(name) = &offload {
        ensure!(planners.contains(name), "unknown offload planner {name}");
    }
    for pass in &passes {
        ensure!(
            declarations.contains(pass) && seen.insert(pass),
            "unknown or duplicate pass {pass}"
        );
    }
    ensure!(
        options.trust,
        "native plugins require --trust-plugins before Cargo can run build scripts, macros or plugin code"
    );
    if let Some(registry) = LINKED.get() {
        ensure!(
            registry.names().eq(declarations.iter().map(String::as_str))
                && registry
                    .syntax_names()
                    .eq(entries.iter().map(String::as_str))
                && registry
                    .planner_names()
                    .eq(planners.iter().map(String::as_str)),
            "registered passes, syntax or planners differ from plugin manifests"
        );
        if options.explain {
            eprintln!("plugins after_check={}", passes.join(","));
            for (name, entry) in &syntax {
                eprintln!("plugins syntax={name} entry={entry}");
            }
        }
        cfg.passes = passes;
        cfg.offload = offload;
        cfg.plugin_syntax = syntax;
        cfg.explain_rewrites |= options.explain;
        return Ok(());
    }
    build::launch(root, &packages, options, cfg.offline)
}

pub(crate) fn syntax(cfg: &Cfg, name: &str) -> Option<airr_plugin::ItemSyntax> {
    let entry = cfg.plugin_syntax.get(name)?;
    LINKED.get()?.syntax(entry)
}

pub(crate) fn fold(cfg: &Cfg, op: &CheckedAdd) -> bool {
    for name in &cfg.passes {
        let pass = LINKED.get().unwrap().get(name).unwrap();
        let Some(edit) = pass(op) else { continue };
        let accepted = accepts(op, edit);
        if cfg.explain_rewrites {
            eprintln!(
                "plugin pass={name} op={} accepted={accepted} rule=CheckedAddZero",
                op.result
            );
        }
        if accepted {
            return true;
        }
    }
    false
}

fn accepts(op: &CheckedAdd, edit: airr_plugin::Edit<'_>) -> bool {
    std::ptr::eq(edit.origin, op)
        && edit.replacement == op.lhs
        && matches!(edit.rule, Rule::CheckedAddZero)
        && op.rhs_literal == Some(0)
}
