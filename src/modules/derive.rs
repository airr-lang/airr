//! Expand structural derives before normal impl collection. Generated methods
//! use ordinary trait dispatch, including user implementations on nested fields.
use super::{Diagnostic, Position, Project, SourceFile, parser};

// A shared view implements Clone and Copy independently of its referent.
// Retain the normal bound if the parameter occurs in an owned field too.
fn parameters<'a, 't>(
    params: &[&'a str],
    fields: impl Iterator<Item = &'t parser::TypeName> + Clone,
) -> Vec<(&'a str, bool)> {
    fn owns(ty: &parser::TypeName, parameter: &str) -> bool {
        match ty {
            ty if ty.referent().is_some() => false,
            parser::TypeName::Tuple(items)
            | parser::TypeName::Applied {
                arguments: items, ..
            } => items.iter().any(|item| owns(item, parameter)),
            _ => ty.any_name(&|n| n == parameter),
        }
    }
    params
        .iter()
        .map(|&name| (name, fields.clone().any(|ty| owns(ty, name))))
        .collect()
}

impl<'a> Project<'a> {
    pub(super) fn expand_derives(&self, file: &mut SourceFile<'a>) -> Result<(), Diagnostic> {
        for record in file.structs.iter().filter(|r| r.derive_clone) {
            let fields: Vec<_> = record
                .fields
                .iter()
                .map(|(f, _, _)| {
                    if record.positional {
                        format!("std::clone::Clone::clone(self.{f})")
                    } else {
                        format!("{f} = std::clone::Clone::clone(self${f})")
                    }
                })
                .collect();
            let args = if record.parameters.is_empty() {
                String::new()
            } else {
                format!("::<{}>", record.parameters.join(", "))
            };
            let body = format!("{}{args}({})", record.name, fields.join(", "));
            file.implementations.push(self.derived_impl(
                record.name,
                &parameters(&record.parameters, record.fields.iter().map(|(_, ty, _)| ty)),
                "std::clone::Clone",
                format!("fn clone(self) -> Self {{ {body} }}"),
                record.pos,
            )?);
        }
        for e in file.enums.iter().filter(|e| e.derive_clone) {
            let mut arms = Vec::new();
            for (variant, fields) in &e.variants {
                let name = format!("{}::{variant}", e.name);
                let vars: Vec<_> = (0..fields.len()).map(|i| format!("__field{i}")).collect();
                let mut pattern = name.clone();
                let mut result = name;
                if !e.parameters.is_empty() {
                    result.push_str(&format!("::<{}>", e.parameters.join(", ")));
                }
                if !vars.is_empty() {
                    pattern.push_str(&format!("({})", vars.join(", ")));
                    let cloned: Vec<_> = vars
                        .iter()
                        .map(|v| format!("std::clone::Clone::clone({v})"))
                        .collect();
                    result.push_str(&format!("({})", cloned.join(", ")));
                }
                arms.push(format!("{pattern} => {result}"));
            }
            let body = format!("match self {{ {} }}", arms.join(", "));
            file.implementations.push(self.derived_impl(
                e.name,
                &parameters(&e.parameters, e.variants.iter().flat_map(|(_, fields)| fields)),
                "std::clone::Clone",
                format!("fn clone(self) -> Self {{ {body} }}"),
                e.pos,
            )?);
        }
        for (name, params, pos) in file
            .structs
            .iter()
            .filter(|r| r.derive_copy)
            .map(|r| {
                let params = parameters(&r.parameters, r.fields.iter().map(|(_, ty, _)| ty));
                (r.name, params, r.pos)
            })
            .chain(
                file.enums
                    .iter()
                    .filter(|e| e.derive_copy)
                    .map(|e| {
                        let fields = e.variants.iter().flat_map(|(_, fields)| fields);
                        (e.name, parameters(&e.parameters, fields), e.pos)
                    }),
            )
        {
            file.implementations.push(self.derived_impl(
                name,
                &params,
                "std::marker::Copy",
                String::new(),
                pos,
            )?);
        }
        Ok(())
    }

    pub(super) fn validate_derived_fields(&self) -> Result<(), Diagnostic> {
        let Some(std) = self.standard else {
            return Ok(());
        };
        let Ok(super::Item::Trait(clone)) = self.path(std, &["crate", "clone", "Clone"], false)
        else {
            return Ok(());
        };
        for (owner, module) in self.modules.iter().enumerate() {
            let check = |params: &[&str],
                         field: &parser::TypeName,
                         pos: Position|
             -> Result<(), Diagnostic> {
                // Concrete field obligations must hold even for an unused declaration.
                // Generic Clone bounds are resolved at each instantiation.
                if !field.any_name(&|n| params.contains(&n)) {
                    let ty = self.bound_type(owner, field, &Default::default(), None, pos)?;
                    if self.candidates(clone, &ty, Some(&[]), pos)?.is_empty() {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("derive(Clone) requires field type {ty:?} to implement Clone"),
                        )
                        .in_file(&module.source));
                    }
                }
                Ok(())
            };
            for r in module.file.structs.iter().filter(|r| r.derive_clone) {
                for (_, ty, pos) in &r.fields {
                    check(&r.parameters, ty, *pos)?;
                }
            }
            for e in module.file.enums.iter().filter(|e| e.derive_clone) {
                for (_, fields) in &e.variants {
                    for ty in fields {
                        check(&e.parameters, ty, e.pos)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn derived_impl(
        &self,
        name: &str,
        params: &[(&str, bool)],
        trait_path: &str,
        body: String,
        pos: Position,
    ) -> Result<parser::TraitImpl<'a>, Diagnostic> {
        let mut generics = String::new();
        let mut receiver = name.to_owned();
        if !params.is_empty() {
            let bounds: Vec<_> = params
                .iter()
                .map(|&(p, owned)| {
                    if !owned {
                        p.to_string()
                    } else if trait_path == "std::marker::Copy" {
                        format!("{p}: {trait_path} + std::clone::Clone")
                    } else {
                        format!("{p}: {trait_path}")
                    }
                })
                .collect();
            generics = format!("<{}>", bounds.join(", "));
            let names = params.iter().map(|(p, _)| *p).collect::<Vec<_>>();
            receiver.push_str(&format!("<{}>", names.join(", ")));
        }
        let source = self.keep_source(format!(
            "impl{generics} {trait_path} for {receiver} {{ {body} }}"
        ));
        let mut expanded =
            parser::parse_from_line(source, pos.line, self.cfg, false).map_err(|e| e.diagnostic)?;
        Ok(expanded
            .implementations
            .pop()
            .expect("generated derived implementation"))
    }
}
