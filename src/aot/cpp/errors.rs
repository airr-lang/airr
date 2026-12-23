//! Keep the AirR error identity at the C++ boundary. C entry points still
//! report a status, and scripts report the failure at the propagation site.
use super::{Emitter, Ty, quote};
use std::fmt::Write;

// Several generated interfaces can appear in the same translation unit.
pub(super) const INTERFACE: &str = r#"
#ifndef AIRR_CPP_ERROR_V1
#define AIRR_CPP_ERROR_V1
namespace airr {
struct Error : std::runtime_error {
    std::string type;
    std::string variant;
    Error(const std::string& type_name, const std::string& variant_name,
          const std::string& message)
        : std::runtime_error(message), type(type_name), variant(variant_name) {}
};
}
#endif
"#;

pub(super) fn holds(value: &str, tag: usize) -> String {
    format!("std::holds_alternative<std::variant_alternative_t<{tag}, decltype({value})>>({value})")
}

fn detail(ty: &Ty, value: &str) -> String {
    match ty {
        Ty::String => value.into(),
        Ty::I64 | Ty::Usize | Ty::U8 | Ty::F64 => format!("std::to_string({value})"),
        Ty::Bool => format!("({value} ? \"true\" : \"false\")"),
        _ => quote("..."),
    }
}

fn describe<'a>(label: &str, fields: impl Iterator<Item = &'a Ty>, value: &str) -> String {
    let parts: Vec<_> = fields
        .enumerate()
        .map(|(i, ty)| detail(ty, &format!("std::get<{i}>({value})")))
        .collect();
    if parts.is_empty() {
        return quote(label);
    }
    let start = quote(&format!("{label}("));
    format!(
        "(std::string{{{start}}} + {} + \")\")",
        parts.join(" + \", \" + ")
    )
}

impl Emitter {
    fn report_error(&mut self, pad: &str, kind: &str, variant: &str, message: &str) {
        if self.boundary == super::Boundary::Cpp {
            self.business_errors = true;
            writeln!(
                self.code,
                "{pad}throw airr::Error({}, {}, {message});",
                quote(kind),
                quote(variant)
            )
            .unwrap();
        } else {
            // The caller handles the status before reading the output.
            self.failure(pad, &format!("std::string{{{message}}}"), true);
        }
    }

    pub(super) fn result_failure(&mut self, pad: &str, ty: &Ty, value: &str, prefix: &str) {
        self.includes.insert("string");
        let kind = format!("{ty:?}");
        let error = format!("{value}.error");
        writeln!(self.code, "{pad}if (!{value}.ok) {{").unwrap();
        let inner = format!("{pad}    ");
        match ty {
            Ty::Enum(e)
                if super::host::option_item(ty).is_none()
                    && super::host::result_items(ty).is_none()
                    && !e.0.variants.is_empty() =>
            {
                let plain = e.0.variants.iter().all(|v| v.fields.is_empty());
                for (i, variant) in e.0.variants.iter().enumerate() {
                    let last = i + 1 == e.0.variants.len();
                    if !last {
                        let test = if plain {
                            format!("{error} == {i}")
                        } else {
                            holds(&error, i)
                        };
                        writeln!(self.code, "{inner}if ({test}) {{").unwrap();
                    }
                    let message = describe(
                        &format!("{prefix}{kind}::{}", variant.name),
                        variant.fields.iter(),
                        &format!("std::get<{i}>({error}).fields"),
                    );
                    let indent = if last {
                        inner.clone()
                    } else {
                        format!("{inner}    ")
                    };
                    self.report_error(&indent, &kind, &variant.name, &message);
                    if !last {
                        writeln!(self.code, "{inner}}}").unwrap();
                    }
                }
            }
            _ => {
                let message = match ty {
                    Ty::String => error,
                    Ty::Struct(s) if s.0.fields.len() == 1 && s.0.fields[0].ty == Ty::String => {
                        format!("std::get<0>({error})")
                    }
                    Ty::Struct(s) => describe(&kind, s.0.fields.iter().map(|f| &f.ty), &error),
                    Ty::I64 | Ty::Usize | Ty::U8 | Ty::F64 | Ty::Bool => detail(ty, &error),
                    _ => quote(&kind),
                };
                let message = if prefix.is_empty() {
                    message
                } else {
                    format!("(std::string{{{}}} + {message})", quote(prefix))
                };
                self.report_error(&inner, &kind, "", &message);
            }
        }
        writeln!(self.code, "{pad}}}").unwrap();
    }
}
