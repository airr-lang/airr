//! Only the compiler can create these private field markers. A host predicate
//! validates typed handles. JsValue can wrap any JS value, including undefined.
use super::{Emitter, Ty, quote};
use crate::value::RecordType;
use std::fmt::Write;

pub(super) const JS_FIELD: &str = "#js:handle";

#[derive(Clone, Copy)]
pub(super) enum Js {
    Value,
    Object,
    Array,
    Symbol,
    Map,
    Set,
    RegExp,
    ArrayBuffer,
    Uint8Array,
    DataView,
    Function,
    Callback,
    Promise,
}

impl Js {
    pub(super) fn named(name: &str) -> Option<Self> {
        Some(match name {
            "JsValue" => Self::Value,
            "JsObject" => Self::Object,
            "JsArray" => Self::Array,
            "JsSymbol" => Self::Symbol,
            "JsMap" => Self::Map,
            "JsSet" => Self::Set,
            "JsRegExp" => Self::RegExp,
            "JsArrayBuffer" => Self::ArrayBuffer,
            "JsUint8Array" => Self::Uint8Array,
            "JsDataView" => Self::DataView,
            "JsFunction" => Self::Function,
            "JsCallback" => Self::Callback,
            "JsPromise" => Self::Promise,
            _ => return None,
        })
    }

    fn raw_type(self) -> &'static str {
        match self {
            Self::Value => "unknown",
            Self::Object => "object",
            Self::Array => "unknown[]",
            Self::Symbol => "symbol",
            // User records named Map and Set are legal exported types.
            Self::Map => "globalThis.Map<unknown, unknown>",
            Self::Set => "globalThis.Set<unknown>",
            Self::RegExp => "globalThis.RegExp",
            Self::ArrayBuffer => "globalThis.ArrayBuffer",
            Self::Uint8Array => "globalThis.Uint8Array",
            Self::DataView => "globalThis.DataView",
            Self::Function | Self::Callback => "(...args: unknown[]) => unknown",
            Self::Promise => "globalThis.Promise<unknown>",
        }
    }
}

pub(super) enum Host<'a> {
    Standard(Js),
    Public {
        package: &'a str,
        ty: &'a str,
        guard: &'a str,
    },
    #[cfg(feature = "compiler")]
    Private {
        module: &'a std::path::Path,
        guard: &'a str,
    },
}

pub(super) fn host(record: &RecordType) -> Option<Host<'_>> {
    let [field] = record.0.fields.as_slice() else {
        return None;
    };
    if field.name == JS_FIELD {
        return Js::named(&record.0.name).map(Host::Standard);
    }
    let (package, rest) = field.name.strip_prefix("#ts:")?.split_once(':')?;
    #[cfg(feature = "compiler")]
    if package.is_empty() {
        let (guard, module) = rest.split_once(':')?;
        return Some(Host::Private {
            module: module.as_ref(),
            guard,
        });
    }
    let (ty, guard) = rest.split_once(':')?;
    Some(Host::Public { package, ty, guard })
}

impl Host<'_> {
    pub(super) fn type_name(&self, external: bool) -> String {
        match self {
            Self::Standard(Js::Promise) if !external => super::js::PROMISE_TYPE.into(),
            Self::Standard(Js::Callback) => {
                "{ readonly raw: (...args: unknown[]) => unknown; readonly release: () => void }"
                    .into()
            }
            Self::Standard(js) if external => js.raw_type().into(),
            Self::Standard(js) => format!("{{ readonly raw: {} }}", js.raw_type()),
            Self::Public { package, ty, .. } => format!("import({}).{ty}", quote(package)),
            #[cfg(feature = "compiler")]
            Self::Private { .. } => "object".into(),
        }
    }

    pub(super) fn check(&self, emitter: &mut Emitter, index: usize, code: &mut String) {
        let (name, reason) = match self {
            Self::Standard(js) => {
                match js {
                    Js::Value => (),
                    Js::Promise => {
                        emitter.helpers.insert(super::js::OBSERVE);
                        code.push_str("  return $jsPromise(v);\n");
                        return;
                    }
                    Js::Object => {
                        emitter.helpers.insert(super::js::OBJECT);
                        code.push_str("  return { raw: $jsObject(v) };\n");
                        return;
                    }
                    Js::Array => code.push_str("  if (!Array.isArray(v)) throw new TypeError(\"expected array\");\n"),
                    Js::Symbol => code.push_str("  if (typeof v !== \"symbol\") throw new TypeError(\"expected symbol\");\n"),
                    Js::Function => {
                        code.push_str("  if (typeof v !== \"function\") throw new TypeError(\"expected function\");\n  return { raw: v as (...args: unknown[]) => unknown };\n");
                        return;
                    }
                    Js::Callback => unreachable!("only AirR can own a callback registration"),
                    Js::ArrayBuffer | Js::Uint8Array | Js::DataView => {
                        let guard = super::js::binary::guard(emitter, *js, "v");
                        writeln!(code, "  {guard};\n  return {{ raw: v as {} }};", js.raw_type()).unwrap();
                        return;
                    }
                    Js::RegExp => {
                        // The native getter checks the internal slot without running a match.
                        code.push_str(r#"  const proto = globalThis.RegExp.prototype;
  try {
    if (v === proto) throw new TypeError();
    Reflect.get(proto, "source", v);
  } catch { throw new TypeError("expected RegExp"); }
  return { raw: v as globalThis.RegExp };
"#);
                        return;
                    }
                    Js::Map | Js::Set => {
                        // Test the internal slot without relying on instanceof,
                        // user-defined methods or a spoofable toStringTag.
                        let class = if matches!(js, Js::Map) { "Map" } else { "Set" };
                        writeln!(code, "  try {{ globalThis.{class}.prototype.has.call(v, undefined); }} catch {{ throw new TypeError(\"expected {class}\"); }}").unwrap();
                        writeln!(code, "  return {{ raw: v as {} }};", js.raw_type()).unwrap();
                        return;
                    }
                }
                code.push_str("  return { raw: v };\n");
                return;
            }
            Self::Public { package, ty, guard } => {
                #[cfg(feature = "compiler")]
                {
                    emitter.host_imports = true;
                }
                let name = format!("$guard{index}");
                writeln!(
                    emitter.expressions,
                    "import {{ {guard} as {name} }} from {};",
                    quote(package)
                )
                .unwrap();
                (name, format!("expected {ty}"))
            }
            #[cfg(feature = "compiler")]
            Self::Private { module, guard } => (
                emitter.import_binding(module, guard, None),
                "invalid private adapter handle".into(),
            ),
        };
        writeln!(
            code,
            "  if (!{name}(v)) throw new TypeError({});",
            quote(&reason)
        )
        .unwrap();
        code.push_str("  return v;\n");
    }
}

pub(super) fn contains(ty: &Ty) -> bool {
    match ty {
        Ty::Struct(s) => host(s).is_some() || s.0.fields.iter().any(|f| contains(&f.ty)),
        Ty::Enum(e) => e.0.variants.iter().any(|v| v.fields.iter().any(contains)),
        Ty::Vector(e) => contains(&e.ty()),
        Ty::Hash(t) => t.0.iter().any(contains),
        _ => false,
    }
}

#[cfg(feature = "compiler")]
pub(super) fn bind(
    record: &mut crate::parser::Struct<'_>,
    spec: &toml::Value,
    module: &std::path::Path,
) -> Result<(), &'static str> {
    use crate::parser::TypeName;
    let invalid = "opaque expects guard, optionally with both from (npm package) and type";
    let field = |key| spec.get(key).and_then(toml::Value::as_str).ok_or(invalid);
    if spec.as_table().is_some_and(|t| t.len() == 1) {
        let guard = field("guard")?;
        if !super::exports::identifier(guard) {
            return Err(invalid);
        }
        let path = module.to_str().ok_or("expected UTF-8 module path")?;
        record.private_fields.push(0);
        record.fields.push((
            format!("#ts::{guard}:{path}"),
            TypeName::Named("Null".into()),
            record.pos,
        ));
        return Ok(());
    }
    let package = field("from")?;
    let ty = field("type")?;
    let guard = field("guard")?;
    let segment = |s: &str| {
        !s.is_empty()
            && !s.starts_with(['.', '_'])
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-_.".contains(&c))
    };
    let valid = match package.strip_prefix('@') {
        Some(rest) => rest
            .split_once('/')
            .is_some_and(|(scope, name)| segment(scope) && segment(name)),
        None => segment(package),
    };
    if !valid
        || !super::exports::identifier(ty)
        || !super::exports::identifier(guard)
        || !super::exports::type_identifier(record.name)
        || spec.as_table().is_none_or(|t| t.len() != 3)
    {
        return Err(invalid);
    }
    record.private_fields.push(0);
    record.fields.push((
        format!("#ts:{package}:{ty}:{guard}"),
        TypeName::Named("Null".into()),
        record.pos,
    ));
    Ok(())
}
