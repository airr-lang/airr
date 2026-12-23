use super::*;
use crate::{modules::Project, parser::DefaultArgument};
use std::collections::BTreeMap;

pub struct Module {
    pub source: String,
    pub declarations: String,
    #[cfg(target_arch = "wasm32")]
    pub(crate) mappings: Vec<(usize, usize, usize)>,
    #[cfg(feature = "compiler")]
    pub(super) imports: Vec<foreign::Import>,
    #[cfg(feature = "compiler")]
    pub(super) host_imports: bool,
    #[cfg(feature = "compiler")]
    pub(super) type_imports: BTreeSet<String>,
    #[cfg(feature = "compiler")]
    pub(crate) locations: crate::aot::source_map::Locations,
}

#[derive(Default)]
pub(super) struct Types {
    declarations: BTreeMap<String, String>,
    #[cfg(feature = "compiler")]
    pub(super) imports: BTreeSet<String>,
}

pub(super) const STRING: &str = r#"function $string(s: unknown): string {
  if (typeof s !== "string" || /[\uD800-\uDFFF]/u.test(s)) throw new TypeError("expected Unicode string");
  return s;
}"#;

pub(super) const BOOL: &str = r#"function $bool(b: unknown): boolean {
  if (typeof b !== "boolean") throw new TypeError("expected boolean");
  return b;
}"#;

const RESULT: &str =
    r#"export type Result<T, E> = { tag: "Ok", value: T } | { tag: "Err", error: E };"#;
const OPTION: &str = r#"export type Option<T> = { tag: "Some", value: T } | { tag: "None" };"#;

pub(crate) fn check_boundary(
    project: &Project<'_>,
    ty: &Ty,
    pos: Position,
) -> Result<(), Diagnostic> {
    check_value(project, ty, pos, Boundary::Public)
}

// Generic JS collection conversions must not smuggle adapter-private
// handles into another binding through an untyped JS array.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Boundary {
    Public,
    Standard,
    #[cfg(feature = "compiler")]
    Binding,
}

pub(super) fn check_value(
    project: &Project<'_>,
    ty: &Ty,
    pos: Position,
    boundary: Boundary,
) -> Result<(), Diagnostic> {
    render(project, ty, &mut Types::default(), boundary).ok_or_else(|| {
        Diagnostic::new(
            "BackendError",
            pos,
            format!("unsupported or private TypeScript value {ty:?}"),
        )
    })?;
    Ok(())
}

pub(super) fn type_identifier(name: &str) -> bool {
    identifier(name)
        && !matches!(
            name,
            "Result"
                | "Option"
                | "Array"
                | "Uint8Array"
                | "ArrayBuffer"
                | "DataView"
                | "Record"
                | "unknown"
                | "never"
                | "any"
                | "number"
                | "boolean"
                | "bigint"
                | "string"
                | "object"
                | "symbol"
                | "undefined"
        )
}

fn declare(types: &mut Types, name: &str, body: &str) -> Option<String> {
    let decl = format!("export type {name} = {body};");
    if types
        .declarations
        .get(name)
        .is_some_and(|other| other != &decl)
    {
        return None;
    }
    types.declarations.insert(name.into(), decl);
    Some(name.into())
}

// Emit only types reachable from the signatures. A private or ambiguous type
// must not silently change the ABI of the package.
pub(super) fn public_type(project: &Project<'_>, ty: &Ty, types: &mut Types) -> Option<String> {
    render(project, ty, types, Boundary::Public)
}

fn render(project: &Project<'_>, ty: &Ty, types: &mut Types, boundary: Boundary) -> Option<String> {
    match ty {
        Ty::Closure(c) => match &c.0.code {
            crate::value::Code::TsCallback(input, result) => {
                callback::signature(input, result, |t| render(project, t, types, boundary))
            }
            _ => None,
        },
        Ty::BigInt
        | Ty::Nat
        | Ty::I64
        | Ty::Usize
        | Ty::U8
        | Ty::F64
        | Ty::Char
        | Ty::String
        | Ty::Bool
        | Ty::Null
        | Ty::RustNumber(_) => type_name(ty),
        Ty::Hash(table) => super::hash::shape(table, |t| render(project, t, types, boundary)),
        Ty::Vector(e) => Some(format!(
            "Array<{}>",
            render(project, &e.ty(), types, boundary)?
        )),
        Ty::Struct(s) if s.is_tuple() || s.is_array() && s.indexed_owner().is_none() => {
            if let Some((element, n)) = ty.array_parts() {
                let t = render(project, element, types, boundary)?;
                return Some(format!("[{}]", vec![t; n].join(", ")));
            }
            let items =
                s.0.fields
                    .iter()
                    .map(|f| render(project, &f.ty, types, boundary))
                    .collect::<Option<Vec<_>>>()?;
            Some(format!("[{}]", items.join(", ")))
        }
        Ty::Struct(s) if let Some(host) = opaque::host(s) => {
            if matches!(host, opaque::Host::Standard(opaque::Js::Callback)) {
                return None;
            }
            if matches!(host, opaque::Host::Standard(_)) {
                return (boundary != Boundary::Public).then(|| host.type_name(true));
            }
            #[cfg(feature = "compiler")]
            if matches!(host, opaque::Host::Private { .. }) {
                return (boundary == Boundary::Binding).then(|| host.type_name(true));
            }
            // A return-only type can appear in the declarations
            // without needing a runtime guard or a JS import.
            #[cfg(feature = "compiler")]
            if let opaque::Host::Public { package, .. } = &host {
                types.imports.insert((*package).to_owned());
            }
            declare(types, &s.0.name, &host.type_name(true))
        }
        Ty::Struct(s) => {
            let name = &s.0.name;
            let module = project.modules.iter().find(|m| m.identity == s.0.module)?;
            let record = module.file.structs.iter().find(|r| r.name == name)?;
            if !record.public
                || !record.private_fields.is_empty()
                || record.positional
                || record.refinement.is_some()
                || record.proof_field.is_some()
                || !s.0.arguments.is_empty()
                || !type_identifier(name)
            {
                return None;
            }
            let mut fields = vec![];
            for field in &s.0.fields {
                let ty = render(project, &field.ty, types, boundary)?;
                fields.push(format!("{}: {ty}", field.name));
            }
            declare(types, name, &format!("{{ {} }}", fields.join(", ")))
        }
        Ty::Enum(e) => {
            let name = &e.0.name;
            let (id, module) = project
                .modules
                .iter()
                .enumerate()
                .find(|(_, m)| m.identity == e.0.module)?;
            if name == "Result"
                && project.is_standard(id)
                && let [ok, err] = &e.0.arguments[..]
            {
                let t = render(project, ok, types, boundary)?;
                let error = render(project, err, types, boundary)?;
                types.declarations.insert("Result".into(), RESULT.into());
                return Some(format!("Result<{t}, {error}>"));
            }
            if name == "Option"
                && project.is_standard(id)
                && let [value] = &e.0.arguments[..]
            {
                let t = render(project, value, types, boundary)?;
                types.declarations.insert("Option".into(), OPTION.into());
                return Some(format!("Option<{t}>"));
            }
            if !e.0.arguments.is_empty()
                || e.0.variants.is_empty()
                || !type_identifier(name)
                || !module
                    .file
                    .enums
                    .iter()
                    .any(|item| item.public && item.name == name)
            {
                return None;
            }
            let mut cases = Vec::new();
            for v in &e.0.variants {
                let tag = quote(&v.name);
                cases.push(match payload_type(&v.fields) {
                    None => format!("{{ tag: {tag} }}"),
                    Some(field) => format!(
                        "{{ tag: {tag}, value: {} }}",
                        render(project, &field, types, boundary)?
                    ),
                });
            }
            declare(types, name, &cases.join(" | "))
        }
        _ => None,
    }
}

pub(super) fn identifier(s: &str) -> bool {
    !s.is_empty()
        && s.starts_with(|c: char| c == '_' || c.is_alphabetic())
        && s.chars().all(|c| c == '_' || c.is_alphanumeric())
        && !matches!(
            s,
            "arguments"
                | "eval"
                | "await"
                | "break"
                | "case"
                | "catch"
                | "class"
                | "const"
                | "continue"
                | "debugger"
                | "default"
                | "delete"
                | "do"
                | "else"
                | "enum"
                | "export"
                | "extends"
                | "false"
                | "finally"
                | "for"
                | "function"
                | "if"
                | "implements"
                | "import"
                | "in"
                | "instanceof"
                | "interface"
                | "let"
                | "new"
                | "null"
                | "package"
                | "private"
                | "protected"
                | "public"
                | "return"
                | "static"
                | "super"
                | "switch"
                | "this"
                | "throw"
                | "true"
                | "try"
                | "typeof"
                | "var"
                | "void"
                | "while"
                | "with"
                | "yield"
        )
}

// Plain scalar functions share their JS and AirR representation. Validate
// every argument in declaration order, even when the body ignores one.
fn scalar_checks(
    emitter: &mut Emitter,
    f: &crate::parser::Function<'_>,
    inputs: &[Ty],
) -> Option<()> {
    if let Some(first @ (Ty::F64 | Ty::Bool)) = inputs.first()
        && inputs.iter().all(|t| t == first)
    {
        let kind = type_name(first)?;
        let checks = f
            .parameters
            .iter()
            .map(|p| format!(r#"typeof {} !== "{kind}""#, p.name))
            .collect::<Vec<_>>()
            .join(" || ");
        writeln!(
            emitter.body,
            r#"  if ({checks}) throw new TypeError("expected {kind}");"#
        )
        .unwrap();
    } else {
        for (p, t) in f.parameters.iter().zip(inputs) {
            let value = emitter.input(t, p.name)?;
            writeln!(emitter.body, "  {} = {value};", p.name).unwrap();
        }
    }
    Some(())
}

pub(super) fn generate(project: &Project<'_>) -> Result<Module, Diagnostic> {
    let file = &project.modules[0].file;
    if !file.script.statements.is_empty() {
        return Err(Diagnostic::new(
            "BackendError",
            Position::START,
            "a TypeScript library cannot contain top-level statements",
        ));
    }
    #[cfg(feature = "compiler")]
    project.ts_exports.check_names(file)?;
    emit(project, None, None)
}

// A source preview or .ts file can have both an exported API and a script.
// Use one emitter so the two share runtime helpers and source locations.
pub(super) fn emit(
    project: &Project<'_>,
    script: Option<&Checked>,
    bun_args: Option<&'static str>,
) -> Result<Module, Diagnostic> {
    let file = &project.modules[0].file;
    let exports = file.functions.iter().filter(|f| {
        // Script helpers can be specialized by their callers even when they
        // have no by-value JavaScript signature. Libraries validate every export.
        f.is_module_export()
            && (script.is_none()
                || (f.name != "main"
                    && callback::concrete(f)
                    && !f.tile
                    && !f.return_origins.is_reference()
                    && f.parameters
                        .iter()
                        .all(|p| !p.mutable && !p.reference && p.ty.is_some())))
    });
    if exports.clone().next().is_none() {
        return script_module(script, bun_args);
    }
    let mut emitter = Emitter {
        bun_args,
        ..Default::default()
    };
    let mut declarations = String::new();
    for (index, f) in exports.clone().enumerate() {
        let name = f.name;
        let error = |what: &str| {
            Diagnostic::new(
                "BackendError",
                f.pos,
                format!("cannot export {name} to TypeScript: {what}"),
            )
        };
        if !identifier(name)
            || matches!(
                name,
                "BigInt"
                    | "String"
                    | "Number"
                    | "Object"
                    | "Array"
                    | "Reflect"
                    | "Promise"
                    | "JSON"
                    | "Error"
                    | "TypeError"
                    | "RangeError"
                    | "TextDecoder"
                    | "TextEncoder"
                    | "Uint8Array"
                    | "DataView"
                    | "ArrayBuffer"
                    | "console"
                    | "Symbol"
                    | "Math"
                    | "Boolean"
                    | "RegExp"
                    | "undefined"
                    | "Infinity"
                    | "NaN"
            )
        {
            return Err(error("unsupported JavaScript identifier"));
        }
        if !callback::concrete(f) || f.return_origins.is_reference() || f.tile {
            return Err(error(
                "expected a concrete signature with a by-value return",
            ));
        }
        let mut inputs = vec![];
        let mut params = vec![];
        let mut signature = vec![];
        let mut optional = false;
        #[cfg(feature = "compiler")]
        let (object_name, implementation_prefix) = {
            let profile = project.ts_exports.profile(name);
            if profile.is_some_and(|p| p.direct_return) && (f.is_async || f.raises.is_some()) {
                return Err(error(
                    "this export requires a synchronous, direct return value",
                ));
            }
            (
                profile
                    .and_then(|p| p.object.as_deref())
                    .filter(|_| !f.parameters.is_empty()),
                profile.and_then(|p| p.implementation_prefix.as_deref()),
            )
        };
        #[cfg(not(feature = "compiler"))]
        let (object_name, implementation_prefix): (Option<&str>, Option<&str>) = (None, None);
        let object = object_name.is_some();
        for param in &f.parameters {
            let n = param.name;
            let invalid = || error(&format!("unsupported parameter {n}"));
            if param.mutable || param.reference || !identifier(n) {
                return Err(invalid());
            }
            let input = if let Some(bound) = callback::bound(f, param) {
                callback::import(project, bound, f.pos)?
            } else {
                project.bound_type(
                    0,
                    param.ty.as_ref().ok_or_else(invalid)?,
                    &Default::default(),
                    None,
                    f.pos,
                )?
            };
            let ty = public_type(project, &input, &mut emitter.types).ok_or_else(|| {
                if let Ty::Struct(record) = &input
                    && matches!(opaque::host(record), Some(opaque::Host::Standard(_)))
                {
                    return error(&format!(
                        "unsupported parameter {n} of private JS type {input:?}"
                    ));
                }
                invalid()
            })?;
            let default = match (param.default.as_deref(), &input) {
                (Some(DefaultArgument::Integer(x)), Ty::I64) => format!(" = {x}n"),
                (Some(DefaultArgument::Float(x)), Ty::F64) => {
                    format!(" = {}", numeric::float_literal(*x))
                }
                (Some(DefaultArgument::Bool(b)), Ty::Bool) => format!(" = {b}"),
                (Some(DefaultArgument::Text(s)), Ty::String) => format!(" = {}", quote(s)),
                (None, _) if !optional || object => String::new(),
                _ => return Err(invalid()),
            };
            optional = param.default.is_some();
            params.push(if object {
                format!("{n}{default}")
            } else {
                format!("{n}: {ty}{default}")
            });
            signature.push(format!("{n}{}: {ty}", if optional { "?" } else { "" }));
            inputs.push(input);
        }
        if let Some(parameter) = object_name {
            let mut chars = parameter.chars();
            let first = chars.next().unwrap().to_uppercase();
            let alias = format!("{name}{first}{}", chars.as_str());
            let fields = format!("{{ {} }}", signature.join("; "));
            declare(&mut emitter.types, &alias, &fields)
                .ok_or_else(|| error("conflicting object parameter type"))?;
            params = vec![format!("{{ {} }}: {alias}", params.join(", "))];
            signature = vec![format!("{parameter}: {alias}")];
        }
        let mut program = check::typed_entry(project, name, &inputs)?;
        for (&id, param) in program.blocks[0].arguments.iter().zip(&f.parameters) {
            program.steps[id].binding_name = Some(param.name.into());
        }
        let output = &program.steps[program.outputs[0]].ty;
        let direct = !object
            && implementation_prefix.is_none()
            && !f.is_async
            && f.contract.requires.is_empty()
            // An owned vector of scalars already has its public array representation.
            && (locals::scalar(output) || matches!(output, Ty::Vector(e) if locals::scalar(&e.ty())))
            && inputs.iter().all(locals::scalar)
            && f.parameters.iter().all(|p| locals::available(p.name));
        let (prefix, wait) = if f.is_async {
            ("async ", "await ")
        } else {
            ("", "")
        };
        let (result, guards, wrapped) = if direct {
            (type_name(output).expect("direct return type"), vec![], None)
        } else {
            let mut args = vec![];
            for (input, param) in inputs.iter().zip(&f.parameters) {
                let n = param.name;
                args.push(
                    emitter
                        .input(input, n)
                        .ok_or_else(|| error(&format!("unsupported parameter {n}")))?,
                );
            }
            let guards = contracts::entry(&mut emitter, project, f, &inputs, &mut args)?;
            let implementation = if let Some(prefix) = implementation_prefix {
                format!("{prefix}$impl${index}")
            } else {
                format!("$impl{index}")
            };
            let call = format!("{wait}{implementation}({})", args.join(", "));
            let (result, value) = if let Ty::Closure(c) = output
                && !matches!(c.0.code, crate::value::Code::TsCallback(..))
            {
                let callback =
                    check::export_callback(project, output.clone(), f.pos, f.allow_panic)?;
                let result = callback
                    .declaration(project, &mut emitter.types)
                    .ok_or_else(|| error("unsupported or private callback signature"))?;
                let value = emitter.callback(&callback, &call)?;
                (result, value)
            } else {
                let result = public_type(project, output, &mut emitter.types).ok_or_else(|| {
                    error(&format!("unsupported or private return type {output:?}"))
                })?;
                let value = emitter
                    .output(output, &call)
                    .ok_or_else(|| error("unsupported output value"))?;
                (result, value)
            };
            let result = if f.is_async {
                format!("Promise<{result}>")
            } else {
                result
            };
            emitter.definition(&program, &implementation, None)?;
            (result, guards, Some(value))
        };
        emitter.mark(&project.modules[0].artifact_source, f.pos);
        writeln!(
            emitter.body,
            "export {prefix}function {name}({}): {result} {{",
            params.join(", ")
        )
        .unwrap();
        if !guards.is_empty() {
            for (pos, line) in guards {
                emitter.mark(&project.modules[0].artifact_source, pos);
                writeln!(emitter.body, "  {line}").unwrap();
            }
            emitter.mark(&project.modules[0].artifact_source, f.pos);
        }
        if let Some(value) = wrapped {
            writeln!(emitter.body, "  return {value};").unwrap();
        } else {
            scalar_checks(&mut emitter, f, &inputs)
                .ok_or_else(|| error("unsupported scalar parameter"))?;
            emitter.function(&program, Locals::new(&program, true), true, None)?;
        }
        emitter.body.push_str("}\n");
        writeln!(
            declarations,
            "export declare function {name}({}): {result};",
            signature.join(", ")
        )
        .unwrap();
    }
    if let Some(script) = script {
        let names = exports.map(|f| f.name.to_owned()).collect();
        let locals = Locals::with_reserved(script, false, names);
        emitter.function(script, locals, false, None)?;
    }
    let mut header = String::new();
    for decl in emitter.types.declarations.values() {
        writeln!(header, "{decl}").unwrap();
    }
    declarations.insert_str(0, &header);
    Ok(emitter.product(&header, declarations))
}
