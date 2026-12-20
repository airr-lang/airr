//! Expand structural derives before normal impl collection. Generated methods
//! use ordinary trait dispatch, including user implementations on nested fields.
use super::{Diagnostic, Position, Project, SourceFile, parser};
use crate::value::{HashType, Ty};

type FieldPath = Vec<(crate::value::RecordType, usize)>;

pub(crate) enum BorrowProjection {
    Field(FieldPath),
    Select(FieldPath, Box<Self>, Box<Self>),
}

fn borrow_body(
    key: &Ty,
    query: &Ty,
    body: &[parser::Statement<'_>],
    aliases: &[(&str, FieldPath)],
    resolve: &impl Fn(&parser::TypeName, Position) -> Option<Ty>,
) -> Option<BorrowProjection> {
    use parser::Expr;
    let (tail, prefix) = body.split_last()?;
    let mut aliases = aliases.to_vec();
    let path = |nodes: &[(Expr<'_>, Position)], aliases: &[(&str, FieldPath)]| {
        let nodes = match nodes {
            [(Expr::DottedName { projection, .. }, _)] => projection.as_slice(),
            _ => nodes,
        };
        let [(Expr::Name(root), _), fields @ ..] = nodes else {
            return None;
        };
        let mut path = if root == "self" {
            vec![]
        } else {
            aliases
                .iter()
                .rev()
                .find(|(name, _)| *name == root)?
                .1
                .clone()
        };
        for (expr, _) in fields {
            let Expr::Field(name) = expr else { return None };
            let base = path.last().map_or(key, |(s, i)| &s.0.fields[*i].ty);
            let Ty::Struct(s) = base else { return None };
            if !s.named_layout() && !s.is_tuple() {
                return None;
            }
            let index = s.0.fields.iter().position(|f| f.name == *name)?;
            path.push((s.clone(), index));
        }
        Some(path)
    };
    for line in prefix {
        if !line.reference || line.pattern.is_some() || !line.destination.is_empty() {
            return None;
        }
        let (name, pos) = line.binding?;
        let target = path(&line.expression, &aliases)?;
        if let Some(annotation) = &line.annotation {
            let ty = target.last().map_or(key, |(s, i)| &s.0.fields[*i].ty);
            if resolve(annotation, pos)? != *ty {
                return None;
            }
        }
        aliases.push((name, target));
    }
    if tail.binding.is_some() || tail.pattern.is_some() || !tail.destination.is_empty() {
        return None;
    }
    let mut nodes = tail.expression.as_slice();
    if let [rest @ .., (Expr::Return, _)] = nodes {
        nodes = rest;
    }
    let typed = |nodes: &[(Expr<'_>, Position)], expected: &Ty| {
        let path = path(nodes, &aliases)?;
        let (s, i) = path.last()?;
        (&s.0.fields[*i].ty == expected).then_some(path)
    };
    if let [test @ .., (Expr::If { yes, no: Some(no) }, _)] = nodes {
        Some(BorrowProjection::Select(
            typed(test, &Ty::Bool)?,
            Box::new(borrow_body(key, query, yes, &aliases, resolve)?),
            Box::new(borrow_body(key, query, no, &aliases, resolve)?),
        ))
    } else {
        Some(BorrowProjection::Field(typed(nodes, query)?))
    }
}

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
    pub(crate) fn structural_derives(&self, ty: &Ty) -> parser::StructuralDerives {
            match self.nominal_item(ty) {
                Some(super::Item::Struct(m, i)) => self.modules[m].file.structs[i].structural,
                Some(super::Item::Enum(m, i)) => self.modules[m].file.enums[i].structural,
                _ => Default::default(),
            }
    }

    pub(super) fn derives_trait(&self, ty: &Ty, name: &str) -> bool {
            self.structural_derives(ty).names().any(|derived| derived == name)
    }

    pub(crate) fn structural_trait(&self, ty: &Ty, name: &str) -> bool {
        HashType::structural(ty, name == "PartialEq", &|nominal| self.derives_trait(nominal, name))
    }

    pub(crate) fn implements_key_trait(&self, ty: &Ty, name: &str, pos: Position) -> Result<bool, Diagnostic> {
        if self.structural_trait(ty, name) {
            return Ok(true);
        }
        let module = if name == "Hash" { "hash" } else { "cmp" };
        let super::Item::Trait(id) = self.std_item(&[module, name], pos)? else {
            return Ok(false);
        };
        Ok(self.candidates(id, ty, Some(&[]), pos)?.len() == 1)
    }

    // Only express references that can be returned directly from self.
    // Unknown calls, effects and indexing keep the checked AirR implementation.
    pub(crate) fn borrowed_projections(&self, key: &Ty) -> Vec<(Ty, BorrowProjection)> {
        if !matches!(key, Ty::Struct(s) if s.named_layout()) {
            return vec![];
        }
        let pos = Position::START;
        let Ok(super::Item::Trait(id)) = self.std_item(&["borrow", "Borrow"], pos) else {
            return vec![];
        };
        let candidates = self.candidates(id, key, None, pos).unwrap_or_default();
        candidates.into_iter().filter_map(|index| {
            let implementation = self.instance(index);
            let [query] = implementation.arguments.as_slice() else { return None };
            if key == query || query.carries_borrow() { return None; }
            let [method] = implementation.methods.as_slice() else { return None };
            let (owner, f) = self.function(*method);
            let resolve = |ty: &parser::TypeName, pos| {
                self.bound_type(owner, ty, &implementation.types, None, pos).ok()
            };
            let projection = borrow_body(key, query, &f.body, &[], &resolve)?;
            Some((query.clone(), projection))
        }).collect()
    }

    pub(crate) fn has_borrowed_projection(&self, key: &Ty, query: &Ty) -> bool {
        key != query && self.borrowed_projections(key).iter().any(|(ty, _)| ty == query)
    }

    pub(crate) fn check_hash_key(&self, table: &HashType, pos: Position) -> Result<(), Diagnostic> {
        let key = table.key();
        if self.implements_key_trait(key, "Eq", pos)? && self.implements_key_trait(key, "Hash", pos)? {
            return Ok(());
        }
        Err(Diagnostic::new(
            "TypeError",
            pos,
            format!("{} key {key:?} must implement Eq + Hash", table.name()),
        ))
    }

    pub(super) fn expand_derives(&self, file: &mut SourceFile<'a>) -> Result<(), Diagnostic> {
        // Use ordinary trait calls for fields. A derived outer record can
        // contain a key whose equality deliberately ignores some fields.
        for r in file.structs.iter().filter(|r| r.structural.any()) {
            let params = parameters(&r.parameters, r.fields.iter().map(|(_, ty, _)| ty));
            let mut eq = vec![];
            let mut hash = vec![];
            for (name, _, _) in &r.fields {
                let field = if r.positional { format!(".{name}") } else { format!("${name}") };
                eq.push(format!("std::cmp::PartialEq::eq(self{field}, other{field})"));
                hash.push(format!("std::hash::Hash::hash(self{field}, mut __state)"));
            }
            for name in r.structural.names() {
                let body = match name {
                    "PartialEq" if eq.is_empty() => "true".into(),
                    "PartialEq" => eq.join(" && "),
                    "Hash" => hash.join("; "),
                    _ => String::new(),
                };
                file.implementations.push(self.key_impl(r.name, &params, name, body, r.pos)?);
            }
        }
        for e in file.enums.iter().filter(|e| e.structural.any()) {
            let params = parameters(&e.parameters, e.variants.iter().flat_map(|(_, fields)| fields));
            let mut eq = vec![];
            let mut hash = vec![];
            for (tag, (name, fields)) in e.variants.iter().enumerate() {
                let pattern = |prefix| {
                    let mut pattern = format!("{}::{name}", e.name);
                    if !fields.is_empty() {
                        let vars: Vec<_> = (0..fields.len()).map(|i| format!("{prefix}{i}")).collect();
                        pattern.push_str(&format!("({})", vars.join(", ")));
                    }
                    pattern
                };
                let left = pattern("__a");
                let right = pattern("__b");
                let mut tests = vec![];
                let mut writes = vec![];
                if e.variants.len() > 1 {
                    writes.push(format!("std::hash::Hasher::write_usize(mut __state, {tag}usize)"));
                }
                for i in 0..fields.len() {
                    tests.push(format!("std::cmp::PartialEq::eq(__a{i}, __b{i})"));
                    writes.push(format!("std::hash::Hash::hash(__a{i}, mut __state)"));
                }
                let compare = if tests.is_empty() { "true".into() } else { tests.join(" && ") };
                let rest = if e.variants.len() > 1 { ", _ => false" } else { "" };
                eq.push(format!("{left} => match other {{ {right} => {compare}{rest} }}"));
                hash.push(format!("{left} => {{ {} }}", writes.join("; ")));
            }
            for name in e.structural.names() {
                let body = match name {
                    "PartialEq" => format!("match self {{ {} }}", eq.join(", ")),
                    "Hash" => format!("match self {{ {} }}", hash.join(", ")),
                    _ => String::new(),
                };
                file.implementations.push(self.key_impl(e.name, &params, name, body, e.pos)?);
            }
        }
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
                         derive_clone: bool,
                         derives: parser::StructuralDerives,
                         field: &parser::TypeName,
                         pos: Position|
             -> Result<(), Diagnostic> {
                // Concrete field obligations must hold even for an unused declaration.
                // Generic bounds are resolved at each instantiation.
                if !field.any_name(&|n| params.contains(&n)) {
                    let ty = self.bound_type(owner, field, &Default::default(), None, pos)?;
                    if derive_clone && self.candidates(clone, &ty, Some(&[]), pos)?.is_empty() {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("derive(Clone) requires field type {ty:?} to implement Clone"),
                        )
                        .in_file(&module.source));
                    }
                    for name in derives.names() {
                        if !self.implements_key_trait(&ty, name, pos)? {
                            return Err(Diagnostic::new("TypeError", pos,
                                format!("derive({name}) requires field type {ty:?} to implement {name}"))
                                .in_file(&module.source));
                        }
                    }
                }
                Ok(())
            };
            for r in module.file.structs.iter().filter(|r| r.derive_clone || r.structural.any()) {
                for (_, ty, pos) in &r.fields {
                    check(&r.parameters, r.derive_clone, r.structural, ty, *pos)?;
                }
            }
            for e in module.file.enums.iter().filter(|e| e.derive_clone || e.structural.any()) {
                for (_, fields) in &e.variants {
                    for ty in fields {
                        check(&e.parameters, e.derive_clone, e.structural, ty, e.pos)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn key_impl(
        &self, name: &str, params: &[(&str, bool)], method: &str, body: String, pos: Position,
    ) -> Result<parser::TraitImpl<'a>, Diagnostic> {
        let (path, code) = match method {
            "PartialEq" => ("std::cmp::PartialEq", format!("fn eq(ref self, ref other: Self) -> bool {{ {body} }}")),
            "Hash" => ("std::hash::Hash", format!("fn hash<__H: std::hash::Hasher>(ref self, mut __state: __H) -> Unit {{ {body} }}")),
            "Eq" => ("std::cmp::Eq", String::new()),
            _ => unreachable!(),
        };
        self.derived_impl(name, params, path, code, pos)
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
                    } else if trait_path == "std::cmp::Eq" {
                        format!("{p}: {trait_path} + std::cmp::PartialEq")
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
            parser::parse_from_line(source, pos.line, &self.cfg, false).map_err(|e| e.diagnostic)?;
        Ok(expanded
            .implementations
            .pop()
            .expect("generated derived implementation"))
    }
}
