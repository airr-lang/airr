#[cfg(feature = "compiler")]
mod expansion;
mod types;
#[cfg(feature = "compiler")]
pub(super) use expansion::{module_path, write_expansion};
use super::{emit_rust_blocks, host, structured};
use crate::{
    check,
    diagnostic::Diagnostic,
    modules::Project,
    parser::{self, Function, SourceFile, TypeName},
};
use crate::value::{NativeType, Ty};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};
#[cfg(feature = "compiler")]
use super::cargo;
#[cfg(feature = "compiler")]
use crate::{
    cfg::Cfg,
    diagnostic::Position,
    modules::RustInputs,
    rust_crates::{CargoProject, Layout, MODULE_HEADER, Package, run, write_if_changed},
};
#[cfg(feature = "compiler")]
use std::{
    fs,
    path::{Path, PathBuf},
    rc::Rc,
};
pub(super) use types::Types;

const GENERATED_ITEM: &str = "#[allow(dead_code, unused_imports, unused_variables, unused_assignments, unused_mut, unused_parens)]";

enum Boundary {
    Scalar(&'static str),
    Native(String),
    Str,
    String,
    Tuple(Vec<Self>),
    Option(Box<Self>),
    Result(Box<Self>, Box<Self>),
}

impl Boundary {
    fn annotation(ty: &TypeName, types: &Types) -> Option<Self> {
        Self::with_params(ty, types, &[])
    }

    fn with_params(ty: &TypeName, types: &Types, params: &[&str]) -> Option<Self> {
        if let Some((name, sources)) = ty.boxed_trait() {
            let bound = if sources.is_empty() { "" } else { " + '_" };
            return Some(Self::Native(format!("Box<dyn {name}{bound}>")));
        }
        Some(match ty {
            TypeName::Const(_)
            | TypeName::NatLiteral(_)
            | TypeName::Dyn { .. }
            | TypeName::SourcedRef { .. } => return None,
            TypeName::Named(name) => match name.as_str() {
                n if params.contains(&n) => Self::Native(n.to_owned()),
                "usize" => Self::Scalar("usize"),
                n if let Some(NativeType::Scalar(Ty::RustNumber(kind))) = NativeType::named(n) => {
                    Self::Scalar(kind.name())
                }
                "i64" => Self::Scalar("i64"),
                "u8" => Self::Scalar("u8"),
                "f64" => Self::Scalar("f64"),
                "bool" => Self::Scalar("bool"),
                "char" => Self::Scalar("char"),
                "Unit" | "Null" => Self::Scalar("()"),
                "String" | "std::string::String" => Self::String,
                "Nat" if types.name(name).is_none() => Self::Native("airr_host_std::Nat".into()),
                _ => Self::Native(types.name(name)?),
            },
            TypeName::Tuple(fields) => Self::Tuple(
                fields
                    .iter()
                    .map(|t| Self::annotation(t, types))
                    .collect::<Option<_>>()?,
            ),
            TypeName::Applied {
                constructor,
                arguments,
            } => match (constructor.as_str(), arguments.as_slice()) {
                (name, [item]) if types.is_box(name) => Self::Native(format!(
                    "::std::boxed::Box<{}>",
                    Self::with_params(item, types, params)?
                )),
                ("Vec" | "std::vec::Vec", [item]) => {
                    Self::Native(format!("Vec<{}>", Self::with_params(item, types, params)?))
                }
                ("HashSet" | "std::collections::HashSet", [item]) => Self::Native(format!(
                    "::std::collections::HashSet<{}>",
                    Self::annotation(item, types)?
                )),
                ("HashMap" | "std::collections::HashMap", [k, v]) => Self::Native(format!(
                    "::std::collections::HashMap<{}, {}>",
                    Self::annotation(k, types)?,
                    Self::annotation(v, types)?
                )),
                ("Ref" | "std::borrow::Ref", [item]) => match Self::with_params(item, types, params)? {
                    Self::String => Self::Str,
                    item => Self::Native(format!("&{item}")),
                },
                ("Option" | "std::option::Option", [item]) => {
                    Self::Option(Box::new(Self::with_params(item, types, params)?))
                }
                (name, [item]) if let Some(path) = types.arena_path(name) => {
                    Self::Native(format!("::{path}<{}>", Self::annotation(item, types)?))
                }
                ("Result" | "std::result::Result", [ok, error]) => Self::Result(
                    Box::new(Self::with_params(ok, types, params)?),
                    Box::new(Self::with_params(error, types, params)?),
                ),
                (name, args) => {
                    if let [item] = args
                        && let Some(marker) = types.marker(name, &Self::with_params(item, types, params)?)
                    {
                        return Some(Self::Native(marker));
                    }
                    let args = args.iter()
                        .map(|a| Some(Self::with_params(a, types, params)?.to_string()))
                        .collect::<Option<Vec<_>>>()?;
                    Self::Native(types.generic_record(name, &args)?)
                }
            },
        })
    }

    fn direct(&self) -> bool {
        match self {
            Self::Native(_) => true,
            Self::Tuple(fields) => fields.iter().any(Self::direct),
            Self::Option(item) => item.direct(),
            Self::Result(ok, err) => ok.direct() || err.direct(),
            _ => false,
        }
    }

    fn borrows_string(&self) -> bool {
        match self {
            Self::Str => true,
            Self::Native(t) => t.contains("'_") || t.starts_with('&'),
            Self::Tuple(t) => t.iter().any(Self::borrows_string),
            Self::Option(item) => item.borrows_string(),
            Self::Result(ok, err) => ok.borrows_string() || err.borrows_string(),
            _ => false,
        }
    }

    fn checked_input(&self, value: &str) -> String {
        // The checked backend uses Rust's owned strings, tuples, Option and
        // Result directly. Only borrowed text needs an owned snapshot.
        if !self.borrows_string() {
            return value.into();
        }
        match self {
            Self::Str => format!("::std::string::String::from({value})"),
            Self::Tuple(fields) => {
                let fields: Vec<_> = fields
                    .iter()
                    .enumerate()
                    .map(|(i, field)| field.checked_input(&format!("tuple.{i}")))
                    .collect();
                format!("{{ let tuple = {value}; ({},) }}", fields.join(", "))
            }
            Self::Option(item) => {
                format!("({value}).map(|item| {})", item.checked_input("item"))
            }
            Self::Result(ok, error) => format!(
                "({value}).map(|item| {}).map_err(|error| {})",
                ok.checked_input("item"),
                error.checked_input("error")
            ),
            _ => unreachable!("checked input containing a string borrow"),
        }
    }
}

impl fmt::Display for Boundary {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Native(ty) => out.write_str(ty),
            Self::Scalar(ty) => out.write_str(ty),
            Self::Str => out.write_str("&str"),
            Self::String => out.write_str("::std::string::String"),
            Self::Tuple(fields) => {
                out.write_str("(")?;
                for field in fields {
                    write!(out, "{field},")?;
                }
                out.write_str(")")
            }
            Self::Option(ty) => write!(out, "::std::option::Option<{ty}>"),
            Self::Result(ok, error) => write!(out, "::std::result::Result<{ok}, {error}>"),
        }
    }
}

struct Export {
    name: String,
    generics: Vec<String>,
    sized_generics: bool,
    ordered: bool,
    is_async: bool,
    inputs: Vec<Boundary>,
    output: Boundary,
    origins: parser::ReturnOrigins,
    boxed_sources: Option<Vec<usize>>,
    markers: parser::MarkerLifetimes,
}

impl Export {
    fn read(function: &Function<'_>, file: &str, types: &Types) -> Result<Self, String> {
        let error = |message: &str| {
            Diagnostic::new(
                "AbiError",
                function.pos,
                format!("{}: {message}", function.name),
            )
            .at(file)
        };
        let ordered = ordered_sequence(function);
        let sized_generics = generic_slice(function) || ordered || generic_projection(function);
        if function.tile
            || (function.is_generic()
                && !types.borrowed_function(function)
                && !sized_generics)
            || function.infer_raises
        {
            return Err(error(
                "Rust module exports require concrete host signatures",
            ));
        }
        let inputs: Vec<_> = function
            .parameters
            .iter()
            .map(|p| -> Result<_, String> {
                let ty =
                    p.ty.as_ref()
                        .and_then(|t| Boundary::with_params(t, types, &function.generics))
                        .ok_or_else(|| error("unsupported or missing Rust parameter type"))?;
                match (p.mutable, p.reference, ty) {
                    (true, _, Boundary::Native(ty))
                        if function.contract.slices.contains_key(p.name)
                            && ty.starts_with("Vec<") =>
                    {
                        Ok(Boundary::Native(format!("&mut [{}]", &ty[4..ty.len() - 1])))
                    }
                    (false, false, ty) => Ok(ty),
                    (false, true, Boundary::String) => Ok(Boundary::Str),
                    (true, _, ty) => Ok(Boundary::Native(format!("&mut {ty}"))),
                    (false, true, Boundary::Native(ty)) if ty.starts_with("Vec<") => {
                        Ok(Boundary::Native(format!("&[{}]", &ty[4..ty.len() - 1])))
                    }
                    (false, true, ty) => Ok(Boundary::Native(format!("&{ty}"))),
                }
            })
            .collect::<Result<_, _>>()?;
        let mut output = if let Some(ty) = &function.returns {
            Boundary::with_params(ty, types, &function.generics)
                .ok_or_else(|| error("unsupported Rust return type"))?
        } else {
            Boundary::Scalar("()")
        };
        if function.return_origins.is_reference() {
            output = Boundary::Native(reference_type(function, &output.to_string()));
        }
        if output.borrows_string()
            && !output.direct()
            && !inputs.iter().any(Boundary::direct)
            && inputs
                .iter()
                .filter(|ty| matches!(ty, Boundary::Str))
                .count()
                != 1
        {
            return Err(error(
                "Option<Ref<String>> needs exactly one ref String input as its lifetime source",
            ));
        }
        match function.raises.as_deref().unwrap_or_default() {
            [] => {}
            [never] if matches!(never.as_str(), "Never" | "std::convert::Infallible") => {}
            [string] if string == "String" => {
                output = Boundary::Result(Box::new(output), Box::new(Boundary::String));
            }
            [name] if types.name(name).is_some() => {
                output = Boundary::Result(
                    Box::new(output),
                    Box::new(Boundary::Native(types.name(name).unwrap())),
                )
            }
            _ => return Err(error("unsupported exported error type")),
        }
        if output.borrows_string() && !function.return_origins.is_static()
            && !inputs.iter().any(Boundary::borrows_string) {
            return Err(error(
                "a borrowed result needs an input carrying its lifetime",
            ));
        }
        Ok(Self {
            name: function.name.into(),
            generics: function.generics.iter().map(|n| {
                if ordered { format!("{n}: TotalPreorder") } else { n.to_string() }
            }).collect(),
            sized_generics,
            ordered,
            is_async: function.is_async,
            inputs,
            output,
            origins: function.return_origins.clone(),
            boxed_sources: function.boxed_sources(),
            markers: function.marker_lifetimes.clone(),
        })
    }

    fn declaration(&self, fields: Option<types::FieldSources>) -> String {
        let params: Vec<_> = self
            .inputs
            .iter()
            .enumerate()
            .map(|(i, ty)| format!("arg{i}: {ty}"))
            .collect();
        let name = format!("r#{}", self.name);
        let (name, args, output) = if !self.markers.is_empty() {
            self.markers.signature(&name, params, self.output.to_string())
        } else if let Some(sources) = &self.boxed_sources {
            object_signature(&name, params, self.output.to_string(), sources)
        } else if let Some(fields) = fields {
            fields.signature(&name, params, self.output.to_string())
        } else if !self.origins.is_reference() {
            signature(&name, params, self.output.to_string())
        } else {
            reference_signature(&name, params, self.output.to_string(), self.origins.parameters())
        };
        let name = if self.sized_generics {
            sized_parameters(name, &self.generics)
        } else {
            with_generics(name, self.generics.iter().map(String::as_str))
        };
        let qualifier = if self.is_async { "async " } else { "" };
        format!("pub {qualifier}fn {name}({args}) -> {output}")
    }
}

pub(super) use crate::check::ordered_sequence;

fn order_trait(exports: &[Export]) -> &'static str {
    if !exports.iter().any(|e| e.ordered) {
        return "";
    }
    r#"
/// Borrowed comparison only. External implementations are unverified.
/// Ordering guarantees require a pure, total and transitive comparison.
pub trait TotalPreorder {
    fn le(&self, other: &Self) -> bool;
}
impl TotalPreorder for i64 {
    fn le(&self, other: &Self) -> bool { self <= other }
}
impl TotalPreorder for u8 {
    fn le(&self, other: &Self) -> bool { self <= other }
}
"#
}

// Returning one owned parameter by value needs neither Copy nor Clone.
pub(super) fn generic_projection(f: &Function<'_>) -> bool {
    let ([t], [stmt]) = (&f.generics[..], &f.body[..]) else {
        return false;
    };
    let [(parser::Expr::Name(result), _)] = &stmt.expression[..] else {
        return false;
    };
    !f.is_async && !f.tile && !f.contract.active() && f.bounds.is_empty()
        && f.const_parameters.is_empty() && f.raises.is_none()
        && !f.return_origins.is_reference()
        && matches!(&f.returns, Some(TypeName::Named(n)) if n == t)
        && !stmt.discards_value() && stmt.pattern.is_none() && stmt.destination.is_empty()
        && f.parameters.iter().any(|p| p.name == result)
        && f.parameters.iter().all(|p| {
            !p.mutable && !p.reference && p.default.is_none() && p.ty == f.returns
        })
}

// Slice elements are Sized. Neither element moves nor a Clone impl are
// needed for references and in-place permutations.
fn generic_slice(f: &Function<'_>) -> bool {
    !f.generics.is_empty()
        && f.bounds.is_empty()
        && f.const_parameters.is_empty()
        && (f.returns.is_none() || f.return_origins.is_reference())
        && f.generics.iter().all(|t| {
            f.parameters.iter().any(|p| {
                let Some(TypeName::Applied { arguments, .. }) = &p.ty else {
                    return false;
                };
                f.contract.slices.contains_key(p.name)
                    && matches!(&arguments[..], [TypeName::Named(n)] if n == t)
            })
        })
        && f.parameters.iter().all(|p| {
            f.contract.slices.contains_key(p.name)
                || matches!(&p.ty, Some(TypeName::Named(n)) if matches!(n.as_str(), "i64" | "bool"))
        })
}

pub(super) fn sized_parameters(mut name: String, parameters: &[String]) -> String {
    if parameters.is_empty() {
        return name;
    }
    if name.ends_with('>') {
        name.pop();
        name.push_str(", ");
    } else {
        name.push('<');
    }
    name.push_str(&parameters.join(", "));
    name.push('>');
    name
}

pub(super) fn with_generics<'a>(
    mut name: String,
    parameters: impl Iterator<Item = &'a str>,
) -> String {
    for parameter in parameters {
        if name.ends_with('>') {
            name.pop();
            name.push_str(", ");
        } else {
            name.push('<');
        }
        write!(name, "{parameter}: ?Sized>").unwrap();
    }
    name
}

pub(super) fn object_signature(
    name: &str,
    mut params: Vec<String>,
    output: String,
    sources: &[usize],
) -> (String, String, String) {
    if sources.is_empty() {
        return (
            name.into(),
            params.join(", "),
            output.replace(" + '_>", ">"),
        );
    }
    for &index in sources {
        params[index] = params[index].replacen('&', "&'src ", 1);
    }
    (
        format!("{name}<'src>"),
        params.join(", "),
        output.replace("'_", "'src"),
    )
}

pub(super) fn reference_type(function: &Function<'_>, ty: &str) -> String {
    if function.return_origins.is_static() {
        return "&'static str".into();
    }
    if function
        .return_origins
        .parameters()
        .iter()
        .all(|&i| function.parameters[i].mutable)
    {
        if ty.starts_with("Vec<")
            && function.body.last().is_some_and(|last| {
                matches!(
                    last.expression
                        .iter()
                        .rev()
                        .find(|(e, _)| !matches!(e, parser::Expr::Return)),
                    Some((parser::Expr::Index { range: true }, _))
                )
            })
        {
            format!("&mut [{}]", &ty[4..ty.len() - 1])
        } else {
            format!("&mut {ty}")
        }
    } else if matches!(ty, "String" | "::std::string::String") {
        "&str".into()
    } else if ty.starts_with("Vec<") {
        format!("&[{}]", &ty[4..ty.len() - 1])
    } else {
        format!("&{ty}")
    }
}

// Only the declared sources must remain live while the result is in use.
pub(super) fn reference_signature(
    name: &str,
    mut params: Vec<String>,
    output: String,
    origins: &[usize],
) -> (String, String, String) {
    if origins.is_empty() || params
        .iter()
        .filter(|p| p.contains('&') || p.contains("'_"))
        .count()
        <= 1
    {
        return (name.into(), params.join(", "), output);
    }
    for &index in origins {
        params[index] = params[index].replacen('&', "&'src ", 1);
    }
    (
        format!("{name}<'src>"),
        params.join(", "),
        output.replacen('&', "&'src ", 1),
    )
}

// Name the common lifetime when Rust cannot infer which input supplies a
// borrowed field. Rust checks the body against this signature.
pub(super) fn signature(
    name: &str,
    params: Vec<String>,
    output: String,
) -> (String, String, String) {
    let borrows = params
        .iter()
        .map(|p| p.matches('&').count() + p.matches("'_").count())
        .sum::<usize>();
    if !(output.contains('&') || output.contains("'_")) || borrows <= 1 {
        return (name.into(), params.join(", "), output);
    }
    let explicit = |ty: String| ty.replace('&', "&'src ").replace("'_", "'src");
    let params = params
        .into_iter()
        .map(|param| {
            // A position or flag can be written again while the returned text is live.
            let ty = param.split_once(": ").map(|(_, ty)| ty).unwrap_or("");
            let scalar = ty.strip_prefix("&mut ").or_else(|| ty.strip_prefix('&'));
            if matches!(
                scalar,
                Some("usize" | "i64" | "u8" | "bool" | "char" | "f64" | "()")
            ) {
                param
            } else {
                explicit(param)
            }
        })
        .collect::<Vec<_>>()
        .join(", ");
    (format!("{name}<'src>"), params, explicit(output))
}

#[cfg(feature = "compiler")]
struct Module {
    airr: PathBuf,
    rust: PathBuf,
    exports: Vec<Export>,
    types: Types,
    native_alias: bool,
}

#[cfg(feature = "compiler")]
impl Module {
    fn parse(root: &Path, airr: PathBuf, package: &Package, cfg: &Cfg) -> Result<Self, String> {
        let path = root.join(&airr);
        let file = path.to_string_lossy();
        let source = fs::read_to_string(&path).map_err(|e| format!("{file}: {e}"))?;
        let cfg = crate::modules::Manifest::source_cfg(path.parent().unwrap(), cfg)
            .map_err(|e| e.at(&file))?;
        let parsed =
            parser::parse_from_line(&source, 1, &cfg, false).map_err(|e| e.diagnostic.at(&file))?;
        let rust = airr.with_extension("rs");
        let available = !package.includes(&rust) || expansion::available(&root.join(&rust))?;
        if !available && package.layout == Layout::Staged {
            return Err(format!(
                "{} conflicts with existing {}",
                airr.display(),
                rust.display()
            ));
        }
        let native_alias = available && rust != module_path(&airr);
        let types = Types::read(&parsed)?;
        let exports = exports(&parsed, &file, &types)?;
        Ok(Self {
            airr,
            rust,
            native_alias,
            exports,
            types,
        })
    }

    fn auxiliary(&self, kind: &str) -> PathBuf {
        self.rust.with_file_name(format!(
            ".airr-{kind}-{}",
            self.rust.file_name().unwrap().to_string_lossy()
        ))
    }

    fn expanded(&self) -> PathBuf {
        module_path(&self.airr)
    }

    fn declare(&self, project: &CargoProject) -> Result<(), String> {
        let signature = self.auxiliary("signature");
        // Absolute include! paths outside the Cargo view survive trim-paths
        // in panic locations. Use a sibling in both layouts.
        let body = self.auxiliary("body");
        let signatures: String = self
            .exports
            .iter()
            .map(|e| {
                format!(
                    "#[allow(unused_variables)]\n{} {{ unimplemented!() }}\n",
                    e.declaration(None)
                )
            })
            .collect();
        let declarations = format!(
            "{}{}{signatures}",
            self.types.declarations,
            order_trait(&self.exports)
        );
        let facade = format!(
            "{MODULE_HEADER}\n#[cfg(doc)]\ninclude!({:?});\n#[cfg(not(doc))]\ninclude!({:?});\n",
            signature.file_name().unwrap(),
            body.file_name().unwrap(),
        );
        let write = |path| write_if_changed(&project.dir().join(path), facade.as_bytes());
        write_if_changed(&project.dir().join(signature), declarations.as_bytes())
            .and_then(|_| write(self.expanded()))
            .and_then(|_| {
                if self.native_alias {
                    write(self.rust.clone())
                } else {
                    Ok(())
                }
            })
            .map_err(|e| format!("{}: {e}", self.rust.display()))
    }

    fn translate(
        &self,
        root: &Path,
        build: &Rc<CargoProject>,
        cfg: &Cfg,
        label: &str,
        features: &mut BTreeSet<&'static str>,
    ) -> Result<String, String> {
        with_module(
            &root.join(&self.airr),
            cfg,
            Some(build.clone()),
            |project| module_source(project, &self.exports, &self.types, label, features),
        )
    }
}

#[cfg(feature = "compiler")]
fn exports(parsed: &SourceFile<'_>, file: &str, types: &Types) -> Result<Vec<Export>, String> {
    if !parsed.script.statements.is_empty() {
        return Err(Diagnostic::new("ModuleError", Position::START,
                "a Rust module compiled from AirR must declare functions; use airr build FILE for a script",
            ).at(file));
    }
    parsed
        .functions
        .iter()
        .filter(|f| f.is_module_export())
        .map(|f| Export::read(f, file, types))
        .collect()
}

#[cfg(feature = "compiler")]
pub(super) fn source(file: &Path, cfg: &Cfg) -> Result<String, String> {
    let name = file.to_string_lossy();
    let absolute = file.canonicalize().map_err(|e| format!("{name}: {e}"))?;
    let (manifest, _) = crate::modules::Manifest::for_source(absolute.parent().unwrap())
        .map_err(|e| e.at(&name))?;
    if let Some(manifest) = manifest.filter(|m| m.dir.join("Cargo.toml").is_file()) {
        let root = &manifest.dir;
        let relative = absolute.strip_prefix(root).unwrap();
        let package = Package::read(root, cfg.offline, true, None)?;
        let index = package.modules().position(|p| p == relative);
        if let Some(index) = index {
            // rustdoc needs the module signatures even on the first export,
            // when the Rust entry already refers to the pending module.
            let (project, modules) = prepare(root, package, cfg)?;
            return modules[index].translate(root, &project, cfg, &name, &mut BTreeSet::new());
        }
    }
    with_module(file, cfg, None, |project| standalone(project, &name))
}

#[cfg(feature = "compiler")]
pub(super) fn standalone(project: &Project<'_>, name: &str) -> Result<String, String> {
    let types = Types::read(&project.modules[0].file)?;
    let exports = exports(&project.modules[0].file, name, &types)?;
    module_source(project, &exports, &types, name, &mut BTreeSet::new())
}

#[cfg(feature = "compiler")]
fn with_module(
    file: &Path,
    cfg: &Cfg,
    cargo: Option<Rc<CargoProject>>,
    emit: impl FnOnce(&Project<'_>) -> Result<String, String>,
) -> Result<String, String> {
    let name = file.to_string_lossy();
    let arena = typed_arena::Arena::new();
    let project = Project::open_with_cargo(
        file,
        None,
        name.to_string(),
        &arena,
        false,
        cfg,
        RustInputs::Module(cargo),
    )
    .map_err(|e| e.at(&name))?;
    emit(&project).or_else(|error| {
        // A signature or code generation error can stop emission before
        // typed_entry sees all deferred bodies. Report declaration errors first.
        check::validate_declarations(&project, &[], false).map_err(|e| e.at(&name))?;
        Err(error)
    })
}

#[cfg(feature = "compiler")]
fn module_source(
    project: &Project<'_>,
    exports: &[Export],
    types: &Types,
    name: &str,
    features: &mut BTreeSet<&'static str>,
) -> Result<String, String> {
    let mut result = format!(
        "{MODULE_HEADER}\n{}\n{}",
        super::source_header(&project.modules[0].artifact_source),
        types.declarations
    );
    // Directory builds read signatures before loading the project. Every
    // body deferred by validate_declarations must still have an entry here.
    let functions = project.modules[0]
        .file
        .functions
        .iter()
        .filter(|f| f.is_module_export());
    if !functions
        .clone()
        .map(|f| f.name)
        .eq(exports.iter().map(|e| e.name.as_str()))
    {
        return Err(format!("{name}: module exports changed during build"));
    }
    result.push_str(&module_items(project, exports, functions, types, name, features, None)?);
    // The editor consumes the markers itself to retain compact source maps.
    if !project.cfg.editor {
        super::source_map::finish(project, &mut result);
    }
    let cfg = &project.cfg;
    if cfg.resource_report || cfg.vc_report || cfg.vc_input.is_some() || cfg.vc_output.is_some() {
        let ordered = exports
            .iter()
            .filter(|e| e.ordered)
            .map(|e| e.name.as_str())
            .collect::<Vec<_>>();
        project
            .contracts
            .borrow()
            .finish_build(project, &result, Some(&ordered))?;
    }
    Ok(result)
}

// Source output can contain an executable entry and ordinary module items.
// The executable adapter owns main. A script may also use generic or inferred
// helpers that have no standalone Rust signature.
pub(super) fn script_items(
    project: &Project<'_>,
    features: &mut BTreeSet<&'static str>,
    direct: &mut BTreeMap<String, String>,
) -> Result<String, String> {
    let root = &project.modules[0];
    let functions = root.file.functions.iter().filter(|f| f.is_module_export() && f.name != "main");
    if functions.clone().next().is_none() {
        return Ok(String::new());
    }
    let types = Types::read(&root.file)?;
    let (exports, functions): (Vec<_>, Vec<_>) = functions
        .filter_map(|f| Export::read(f, &root.source, &types).ok().map(|e| (e, f)))
        .unzip();
    if exports.is_empty() {
        return Ok(String::new());
    }
    let items = module_items(
        project, &exports, functions.into_iter(), &types, &root.source, features, Some(direct),
    )?;
    Ok(types.declarations + &items)
}

fn module_items<'p, 'a: 'p>(
    project: &Project<'a>,
    exports: &[Export],
    functions: impl Iterator<Item = &'p Function<'a>>,
    types: &Types,
    name: &str,
    features: &mut BTreeSet<&'static str>,
    mut direct: Option<&mut BTreeMap<String, String>>,
) -> Result<String, String> {
    let mut result = order_trait(exports).to_owned();
    let mut emitted_impls = BTreeSet::new();
    let mut helpers = std::collections::BTreeMap::new();
    let files = structured::DiagnosticFiles::default();
    for (index, (export, function)) in exports.iter().zip(functions).enumerate() {
        if export.ordered && !check::ordered_parameter(project, 0, function, function.generics[0]) {
            return Err(Diagnostic::new("AbiError", function.pos, "expected std::cmp::TotalPreorder").at(name));
        }
        writeln!(result,"{}",project.source_comment(0,function.pos)).unwrap();
        let bindings = function.generics.iter()
            .map(|&name| (name.to_owned(), Ty::type_parameter(name)))
            .collect();
        let inputs = function
            .parameters
            .iter()
            .map(|p| {
                let ty = p.ty.as_ref().unwrap();
                project.bound_type(0, ty, &bindings, None, function.pos)
            })
            .collect::<Result<Vec<Ty>, _>>()
            .map_err(|e| e.at(name))?;
        let program = check::typed_entry(project, &export.name, &inputs).map_err(|e| e.at(name))?;
        super::std_features(&program, features);
        if program.frames().any(|frame| frame.steps.iter().any(|s| s.ty == Ty::Nat)) {
            features.insert("num-bigint");
        }
        #[cfg(feature = "compiler")]
        if project.cfg.prefix_rewrites && export.ordered {
            project.contracts.borrow_mut().prepare_prefix(project, function)?;
        }
        let fields = types.field_sources(function, &program);
        if function.is_generic() && fields.is_none() && !export.sized_generics {
            return Err(Diagnostic::new(
                "AbiError", function.pos, "cannot determine generic result borrow sources",
            ).at(name));
        }
        // Inline Rust needs the checked backend to emit its private items.
        // Ordinary helpers and runtime diagnostics already have an entry-local
        // scope in module_export, even for an all-scalar interface.
        if !program.frames().any(|f| {
            f.steps
                .iter()
                .any(|s| matches!(&s.instruction, check::Instruction::RustCall(f, _) if f.body.is_some()))
        }) && let Some(source) = structured::module_function(
            project, &program, &export.name, &inputs, types, &files, &mut helpers,
        )
        {
            if let Some(items) = direct.as_mut() {
                if let Some(body) = source.direct_body() {
                    items.insert(export.name.clone(), body.to_owned());
                }
            } else {
                writeln!(result, "{GENERATED_ITEM}").unwrap();
            }
            result.push_str(&source.module_export(
                index, &export.declaration(fields), inputs.len(), export.is_async, &mut emitted_impls,
            ));
            continue;
        }
        if function.contract.active() {
            return Err(Diagnostic::new(
                "AbiError",
                function.pos,
                "cannot emit this verified function with checked Rust inputs",
            )
            .at(name));
        }
        if export.is_async {
            return Err(Diagnostic::new("AbiError", function.pos, format!(
                "{}: cannot emit this async function directly as a Rust module", export.name
            )).at(name));
        }
        if export.output.borrows_string() {
            return Err(Diagnostic::new(
                "AbiError",
                function.pos,
                format!(
                    "{}: cannot emit this borrowed return directly from its input",
                    export.name
                ),
            )
            .at(name));
        }
        if export.inputs.iter().any(Boundary::direct) || export.output.direct() {
            return Err(Diagnostic::new(
                "AbiError",
                function.pos,
                format!(
                    "{}: cannot directly emit this native module interface",
                    function.name
                ),
            )
            .at(name));
        }
        let mut rust = host::source(&program, true, false, project, features)
            .map_err(|e| e.at(name))?;
        emit_rust_blocks(&mut rust, &program)?;
        let mut args = vec!["&::std::cell::Cell::new(0)".to_owned()];
        args.extend(
            export
                .inputs
                .iter()
                .enumerate()
                .map(|(i, ty)| ty.checked_input(&format!("arg{i}"))),
        );
        let call = format!(
            "program({}).unwrap_or_else(|message| panic!(\"{{}}\", message))",
            args.join(", ")
        );
        writeln!(
                result,
                "{GENERATED_ITEM}\nmod __airr_entry_{index} {{\n{rust}\n{} {{\n    {call}\n}}\n}}\npub use self::__airr_entry_{index}::r#{};",
                export.declaration(None), export.name,
            ).unwrap();
    }
    for helper in helpers.into_values() {
        writeln!(result, "{GENERATED_ITEM}").unwrap();
        result.push_str(&helper);
    }
    files.emit(&mut result);
    Ok(result)
}

#[cfg(feature = "compiler")]
fn prepare(
    dir: &Path,
    package: Package,
    cfg: &Cfg,
) -> Result<(Rc<CargoProject>, Vec<Module>), String> {
    let modules = package
        .modules()
        .map(|path| Module::parse(dir, path.to_owned(), &package, cfg))
        .collect::<Result<Vec<_>, _>>()?;
    let mut generated = BTreeSet::new();
    for module in &modules {
        generated.insert(module.expanded());
        generated.insert(module.auxiliary("signature"));
        if module.native_alias {
            generated.insert(module.rust.clone());
        }
        generated.insert(module.auxiliary("body"));
    }
    let project = CargoProject::directory(dir, cfg.offline, package, generated)?;
    for module in &modules {
        module.declare(&project)?;
    }
    Ok((project, modules))
}

#[cfg(feature = "compiler")]
pub(super) fn build(dir: &Path, cfg: &Cfg, layout_override: Option<Layout>) -> Result<(), String> {
    let dir = dir.canonicalize().map_err(|e| e.to_string())?;
    if !dir.join("AirR.toml").is_file() {
        return Err(format!(
            "{} needs AirR.toml next to Cargo.toml",
            dir.display()
        ));
    }
    let package = Package::read(&dir, cfg.offline, true, layout_override)?;
    let layout = package.layout;
    let (project, modules) = prepare(&dir, package, cfg)?;
    for module in &modules {
        if layout == Layout::InPlace && !expansion::available(&dir.join(module.expanded()))? {
            return Err(format!(
                "refusing to overwrite existing {}",
                dir.join(module.expanded()).display()
            ));
        }
    }
    let mut features = BTreeSet::new();
    let bodies = modules
        .iter()
        .map(|m| {
            m.translate(
                &dir,
                &project,
                cfg,
                &m.airr.to_string_lossy(),
                &mut features,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    if layout == Layout::InPlace {
        expansion::publish(&dir, &project.build_cache, &modules, &bodies)?;
    }
    for (module, body) in modules.iter().zip(bodies) {
        write_if_changed(
            &project.dir().join(module.auxiliary("body")),
            body.as_bytes(),
        )
        .map_err(|e| e.to_string())?;
    }
    let mut manifest = project.manifest()?;
    cargo::support_features(&mut manifest, &project, &features)?;
    project.write_manifest(&manifest)?;
    let mut cargo = project.command("build");
    if cfg.release() {
        cargo.arg("--release");
    }
    let output = run(cargo.arg("--message-format=json-render-diagnostics"))?;
    let manifest = project.dir().join("Cargo.toml");
    for item in serde_json::Deserializer::from_slice(&output).into_iter::<serde_json::Value>() {
        let item = item.map_err(|e| e.to_string())?;
        if item["reason"] == "compiler-artifact"
            && item["manifest_path"]
                .as_str()
                .is_some_and(|path| Path::new(path) == manifest)
            && let Some(path) = item["executable"].as_str()
        {
            println!("{path}");
        }
    }
    Ok(())
}
