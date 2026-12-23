//! Import a narrow AirR interface. Parse signatures with the regular frontend,
//! replacing only their synthetic bodies with typed, fallible foreign calls.
use super::{Diagnostic, Position, Target, exports};
use crate::{
    modules::Project,
    parser::{self, SourceFile, TypeName},
};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

pub(super) fn names(
    dir: &Path,
    table: &toml::Value,
    key: &str,
) -> Result<BTreeSet<String>, Diagnostic> {
    let Some(spec) = table.get(key) else {
        return Ok(BTreeSet::new());
    };
    let bad = || {
        Diagnostic::new(
            "PackageError",
            Position::START,
            format!("ts.{key} expects an array of distinct public function names"),
        )
        .in_file(&dir.join("AirR.toml").to_string_lossy())
    };
    let mut names = BTreeSet::new();
    for entry in spec.as_array().ok_or_else(bad)? {
        let name = entry
            .as_str()
            .filter(|s| exports::identifier(s))
            .ok_or_else(bad)?;
        if !names.insert(name.to_owned()) {
            return Err(bad());
        }
    }
    Ok(names)
}

pub(crate) fn load<'a>(
    project: &mut Project<'a>,
    dir: &Path,
    name: &str,
    spec: &toml::Value,
) -> Result<(PathBuf, SourceFile<'a>, &'a str), Diagnostic> {
    let bad = |reason: &str| {
        Diagnostic::new(
            "PackageError",
            Position::START,
            format!("ts.bindings.{name}: {reason}"),
        )
        .in_file(&dir.join("AirR.toml").to_string_lossy())
    };
    let table = spec
        .as_table()
        .ok_or_else(|| bad("expected a binding table"))?;
    if table.keys().any(|k| {
        !matches!(
            k.as_str(),
            "module" | "api" | "runtime" | "none" | "opaque" | "exports" | "pure_callbacks"
        )
    }) {
        return Err(bad(
            "expected api, module and optional runtime, none, opaque, exports or pure_callbacks",
        ));
    }
    // Only selected imports reach this point. Check before opening either
    // file so a cfg-disabled adapter does not need to be installed.
    if let Some(value) = table.get("runtime") {
        let (runtime, flag) = match value.as_str() {
            Some("bun") => (super::Runtime::Bun, "--backend=bun"),
            Some("browser") => (super::Runtime::Browser, "--backend=browser"),
            _ => return Err(bad("expected runtime = \"bun\" or \"browser\"")),
        };
        if project.cfg.runtime != runtime {
            return Err(bad(&format!("this adapter requires {flag}")));
        }
    }
    let file = |key: &str, extension: &str| {
        let path = spec
            .get(key)
            .and_then(toml::Value::as_str)
            .ok_or_else(|| bad(&format!("expected {key} path")))?;
        let file = dir.join(path);
        let file = project
            .workspace
            .map_or_else(|| file.canonicalize(), |w| w.identity(&file))
            .map_err(|e| bad(&format!("{path}: {e}")))?;
        let exists = project
            .workspace
            .map_or_else(|| file.is_file(), |w| w.is_file(&file));
        if file.extension().is_none_or(|s| s != extension) || !exists {
            return Err(bad(&format!("expected a .{extension} file for {key}")));
        }
        Ok(file)
    };
    let api = file("api", "airr")?;
    let module = file("module", "ts")?;
    let none = spec
        .get("none")
        .map(|v| v.as_table().ok_or_else(|| bad("expected none table")))
        .transpose()?;
    let text = project
        .workspace
        .map_or_else(|| fs::read_to_string(&api), |w| w.read(&api));
    let original = project.keep_source(text.map_err(|e| bad(&e.to_string()))?);
    let at = |pos, reason: &str| {
        Diagnostic::new("BindingError", pos, reason).in_file(&api.to_string_lossy())
    };
    let mut source = String::new();
    for (i, line) in original.lines().enumerate() {
        let line = line.split_once("//").map_or(line, |(s, _)| s).trim_end();
        if let Some(names) = line.trim().strip_prefix("use std::js::") {
            let names = names
                .strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .unwrap_or(names);
            let pos = Position {
                line: i + 1,
                column: 1,
            };
            for name in names.split(',') {
                match super::opaque::Js::named(name.trim()) {
                    Some(super::opaque::Js::Callback) => {
                        return Err(at(
                            pos,
                            "JsCallback stays in AirR. Declare JsFunction in the binding and pass owner.as_function()",
                        ));
                    }
                    Some(_) => (),
                    None => return Err(at(pos, "expected std::js handle types")),
                }
            }
            source.push_str(line);
        } else if line.trim_start().starts_with("pub struct ")
            && line.ends_with('}')
            && line.matches('{').count() == 1
            && line.matches('}').count() == 1
            && !line.contains(';')
        {
            source.push_str(line);
        } else if !line.trim().is_empty() {
            let signature = line.trim_start();
            let signature = signature
                .strip_prefix("#[panic]")
                .unwrap_or(signature)
                .trim_start();
            if !(signature.starts_with("pub fn ") || signature.starts_with("pub async fn "))
                || line.contains(['{', '}', ';'])
            {
                return Err(at(
                    Position {
                        line: i + 1,
                        column: 1,
                    },
                    "expected one public function signature or record per line",
                ));
            }
            source.push_str(line);
            source.push_str(" { NULL }");
        }
        source.push('\n');
    }
    // Keep adapter::JsError source-compatible while allowing propagation
    // through a caller that combines several different adapters.
    source.push_str("pub use std::js::JsError\n");
    let source = project.keep_source(source);
    let mut file = parser::parse_from_line(source, 1, &project.cfg, false)
        .map_err(|e| e.diagnostic.in_file(&api.to_string_lossy()))?;
    if file.functions.is_empty() || !file.script.statements.is_empty() {
        return Err(bad("empty or invalid API"));
    }
    for record in &file.structs {
        if !record.public
            || !record.parameters.is_empty()
            || !record.private_fields.is_empty()
            || record.positional
            || record.proof_field.is_some()
            || record.refinement.is_some()
        {
            return Err(at(
                record.pos,
                "expected a concrete record with public fields",
            ));
        }
    }
    if let Some(declarations) = spec.get("opaque") {
        for (name, spec) in declarations
            .as_table()
            .ok_or_else(|| bad("expected opaque table"))?
        {
            let record = file
                .structs
                .iter_mut()
                .find(|r| r.name == name && r.fields.is_empty())
                .ok_or_else(|| bad("opaque requires a matching empty public record"))?;
            super::opaque::bind(record, spec, &module).map_err(bad)?;
        }
    }
    let mut placements = project
        .ts_exports
        .register(&api, &file, spec)
        .map_err(|e| bad(&e))?;
    let pure = names(dir, spec, "pure_callbacks")?;
    for name in &pure {
        let Some(f) = file.functions.iter().find(|f| f.name == name) else {
            return Err(bad(&format!("unknown function in pure_callbacks: {name}")));
        };
        if !f
            .parameters
            .iter()
            .any(|p| super::callback::bound(f, p).is_some())
        {
            return Err(bad(&format!("{name} has no callback parameters")));
        }
    }
    for f in &mut file.functions {
        let placement = placements.remove(f.name);
        let direct = matches!(placement, Some(super::policy::Placement::Entry { .. }));
        if f.is_async && (placement.is_some() || f.is_generic()) {
            return Err(at(
                f.pos,
                "async bindings require concrete signatures without placement constraints",
            ));
        }
        let valid_effects = if direct {
            f.allow_panic && f.raises.is_none() && !f.is_generic()
        } else {
            f.raises
                .as_deref()
                .is_some_and(|types| matches!(types, [ty] if ty == "JsError"))
        };
        if !exports::identifier(f.name)
            || !super::callback::concrete(f)
            || f.body.len() != 1
            || !valid_effects
            || f.return_origins.is_reference()
            || !f.contract.requires.is_empty()
            || !f.contract.ensures.is_empty()
        {
            return Err(at(
                f.pos,
                if direct {
                    "expected #[panic] pub fn name(...) -> T without raises or generics"
                } else {
                    "expected pub fn name(...) raises JsError -> T"
                },
            ));
        }
        let output = f
            .returns
            .clone()
            .ok_or_else(|| at(f.pos, "missing return type"))?;
        for p in &f.parameters {
            if p.ty.is_none() || p.reference || p.mutable || p.default.is_some() {
                return Err(at(
                    f.pos,
                    "expected typed, by-value parameters without defaults",
                ));
            }
        }
        let optional =
            matches!(&output, TypeName::Applied {constructor,..} if constructor == "Option");
        let rule = none.and_then(|m| m.get(f.name));
        if (optional && rule.and_then(toml::Value::as_str) != Some("undefined"))
            || (!optional && rule.is_some())
        {
            return Err(bad(&format!(
                "only Option<T> requires none.{} = \"undefined\"",
                f.name
            )));
        }
        let target = Target::Binding {
            module: module.clone(),
            name: f.name.into(),
            placement: placement.map(Box::new),
            pure_callbacks: pure.contains(f.name),
            is_async: f.is_async,
            optional,
            callbacks: f
                .parameters
                .iter()
                .map(|p| super::callback::bound(f, p).map(|bound| bound.arguments[0].clone()))
                .collect(),
        };
        if direct && optional {
            return Err(at(
                f.pos,
                "an entry-only binding must return a direct value",
            ));
        }
        super::js::install(f, target);
    }
    if let Some(key) = none.and_then(|t| {
        t.keys()
            .find(|k| !file.functions.iter().any(|f| f.name == *k))
    }) {
        return Err(bad(&format!("unknown function in none: {key}")));
    }
    Ok((api, file, original))
}
