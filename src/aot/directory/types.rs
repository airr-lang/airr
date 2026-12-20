use super::{Boundary, Function, SourceFile, TypeName};
use crate::check::{Checked, Instruction, Terminator};
use crate::value::{MarkerKind, Operator};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(in crate::aot) struct Types {
    names: BTreeMap<String, bool>,
    // One lifetime per direct Ref field, independent of the referent type.
    slots: BTreeMap<String, Vec<String>>,
    borrowed_generics: BTreeMap<String, usize>,
    vector_refinements: BTreeSet<String>,
    arena_imports: BTreeMap<String, String>,
    box_names: BTreeSet<String>,
    markers: BTreeMap<String, String>,
    marker_aliases: Vec<(MarkerKind, String)>,
    pub(in crate::aot) declarations: String,
}

fn record_name(ty: &TypeName) -> Option<&str> {
    match ty {
        TypeName::Named(name)
        | TypeName::Applied {
            constructor: name, ..
        } => Some(name),
        _ => None,
    }
}

impl Types {
    // Rust module signatures are needed before the project's rustdoc pass.
    // A user declaration or import named Box can hide the prelude binding.
    fn for_file(file: &SourceFile<'_>) -> Self {
        let mut types = Self::default();
        types.box_names.insert("std::boxed::Box".into());
        if !file.structs.iter().any(|s| s.name == "Box")
            && !file.enums.iter().any(|e| e.name == "Box")
            && !file.type_aliases.iter().any(|a| a.name == "Box")
            && !file.imports.iter().any(|i| i.alias == "Box")
        {
            types.box_names.insert("Box".into());
        }
        for import in &file.imports {
            if import.path == ["std", "boxed", "Box"] {
                types.box_names.insert(import.alias.into());
            }
        }
        types
    }

    pub(super) fn is_box(&self, name: &str) -> bool {
        self.box_names.contains(name)
    }

    #[cfg(feature = "compiler")]
    pub(super) fn borrowed_function(&self, f: &Function<'_>) -> bool {
        let valid = |ty: &TypeName| {
            if !ty.any_name(&|name| f.generics.contains(&name)) {
                return true;
            }
            matches!(ty, TypeName::Applied {constructor, arguments}
                if (self.borrowed_generics.contains_key(constructor) || ty.referent().is_some())
                && arguments.iter().all(|arg| matches!(arg, TypeName::Named(_))))
        };
        !f.is_async
            && f.bounds.is_empty()
            && f.raises.is_none()
            && self.independent_output(f)
            && f.returns.as_ref().is_some_and(valid)
            && f.parameters
                .iter()
                .all(|p| !p.mutable && !p.reference && p.ty.as_ref().is_some_and(valid))
            && f.generics.iter().all(|name| {
                f.parameters
                    .iter()
                    .any(|p| p.ty.as_ref().is_some_and(|ty| ty.any_name(&|n| n == *name)))
            })
    }

    /// The REPL can share a concrete, owned record across cells by compiling
    /// its declaration into the session's persistent item library exactly once.
    #[cfg(feature = "compiler")]
    pub(in crate::aot) fn repl(
        file: &SourceFile<'_>,
        published: usize,
        items: &mut String,
    ) -> Self {
        let mut types = Self::for_file(file);
        for (index, record) in file.structs.iter().enumerate() {
            if record.positional || !record.parameters.is_empty() {
                continue;
            }
            let Some(fields) = record
                .fields
                .iter()
                .map(|(name, ty, _)| {
                    if types.borrows(ty) {
                        return None;
                    }
                    Some(format!("pub r#{name}: {}", types.field(ty).ok()?))
                })
                .collect::<Option<Vec<_>>>()
            else {
                continue;
            };
            types.names.insert(record.name.into(), false);
            if index >= published {
                *items += &derives(record.derive_clone, record.derive_copy);
                *items += &record.structural.rust();
                *items += &format!(
                    "#[derive(Debug)]\npub struct {} {{ {} }}\n",
                    record.name,
                    fields.join(", ")
                );
            }
        }
        types
    }

    #[cfg(feature = "compiler")]
    pub(in crate::aot) fn read(file: &SourceFile<'_>) -> Result<Self, String> {
        Self::collect(file, false)
    }

    pub(in crate::aot) fn script(file: &SourceFile<'_>) -> Result<Self, String> {
        Self::collect(file, true)
    }

    // Each exported field has at most one independent source. Option and
    // Result may wrap the view without owning its type parameter.
    fn field_referent<'t>(&self, ty: &'t TypeName, params: &[&str]) -> Option<&'t TypeName> {
        let TypeName::Applied {
            constructor,
            arguments,
        } = ty
        else {
            return None;
        };
        let independent = |other: &TypeName| {
            !self.borrows(other) && !other.any_name(&|name| params.contains(&name))
        };
        match (constructor.as_str(), arguments.as_slice()) {
            ("Option" | "std::option::Option", [item]) => item.referent(),
            ("Result" | "std::result::Result", [ok, err]) if independent(err) => ok.referent(),
            ("Result" | "std::result::Result", [ok, err]) if independent(ok) => err.referent(),
            _ => ty.referent(),
        }
    }

    fn collect(file: &SourceFile<'_>, script: bool) -> Result<Self, String> {
        let mut types = Self::for_file(file);
        let phantom = "::std::marker::PhantomData";
        types
            .markers
            .insert("std::rust::marker::PhantomData".into(), phantom.into());
        for import in &file.imports {
            if file.phantom_data(import.alias) {
                types.markers.insert(import.alias.into(), phantom.into());
            }
            if let [krate, "Arena"] = import.path.as_slice() {
                types
                    .arena_imports
                    .insert(import.alias.into(), format!("{krate}::Arena"));
            }
        }
        for alias in &file.type_aliases {
            let marker = file
                .marker_kind(alias)
                .ok_or_else(|| format!("unsupported type alias {}", alias.name))?;
            let param = alias.parameters[0];
            let visibility = if alias.public { "pub " } else { "" };
            types.markers.insert(alias.name.into(), alias.name.into());
            types.marker_aliases.push((marker, alias.name.into()));
            types.declarations += &format!(
                "{visibility}type {}<{param}> = {};\n",
                alias.name,
                marker.rust(param)
            );
        }
        let interfaces: BTreeSet<_> = file
            .functions
            .iter()
            .filter_map(|f| f.returns.as_ref()?.boxed_trait().map(|(name, _)| name))
            .collect();
        let records = file.structs.iter().filter(|s| {
            let visible = s.public
                || (script && s.fields.iter().any(|(_, ty, _)| types.borrows(ty)))
                || file.implementations.iter().any(|implementation| {
                    interfaces.contains(implementation.trait_name.name.as_str())
                        && matches!(&implementation.receiver, TypeName::Named(name) if name == s.name)
                });
            if !visible || s.parameters.is_empty() || s.refinement.is_some() {
                return visible;
            }
            // A ?Sized parameter is only valid behind a reference. Keep one
            // lifetime per field even when two fields refer to the same T.
            let mut used = BTreeSet::new();
            for (_, ty, _) in &s.fields {
                if let Some(TypeName::Named(n)) = types.field_referent(ty, &s.parameters)
                    && s.parameters.contains(&n.as_str())
                {
                    used.insert(n);
                } else if ty.any_name(&|n| s.parameters.contains(&n)) {
                    return false;
                }
            }
            used.len() == s.parameters.len()
        }).collect::<Vec<_>>();
        let mut fields = BTreeMap::new();
        for s in &records {
            if !s.parameters.is_empty() && s.refinement.is_some() {
                types.vector_refinements.insert(s.name.into());
            } else if !s.parameters.is_empty() {
                types.borrowed_generics.insert(s.name.into(), s.parameters.len());
            }
            fields.insert(
                s.name,
                s.fields.iter().map(|(_, ty, _)| ty).collect::<Vec<_>>(),
            );
        }
        for e in file
            .enums
            .iter()
            .filter(|e| e.public && e.parameters.is_empty())
        {
            fields.insert(
                e.name,
                e.variants.iter().flat_map(|(_, fields)| fields).collect(),
            );
        }
        for &name in fields.keys() {
            types.names.insert(name.into(), false);
        }
        loop {
            let mut changed = false;
            for (&name, fields) in &fields {
                if !types.names[name] && fields.iter().any(|t| types.borrows(t)) {
                    types.names.insert(name.into(), true);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for s in records {
            let refs: Vec<_> = s
                .fields
                .iter()
                .filter(|(_, ty, _)| types.borrows(ty))
                .collect();
            // Recursive arena links borrow the same arena as their referent.
            // Only independent leaf views get separate lifetimes.
            if (refs.len() > 1 || !s.parameters.is_empty() && s.refinement.is_none())
                && refs.iter().all(|(_, ty, _)| {
                    types.field_referent(ty, &s.parameters)
                        .is_some_and(|item| !types.borrows(item))
                })
            {
                types.slots.insert(
                    s.name.into(),
                    refs.iter().map(|(field, ..)| field.to_string()).collect(),
                );
            }
        }
        for s in file
            .structs
            .iter()
            .filter(|s| types.names.contains_key(s.name))
        {
            let slots = types.slots.get(s.name);
            let name = if types.vector_refinements.contains(s.name) {
                format!("{}<{}>", s.name, s.parameters[0])
            } else if let Some(fields) = slots {
                let lifetimes = (0..fields.len())
                    .map(|i| format!("'src{i}"))
                    .chain(s.parameters.iter().map(|p| format!("{p}: ?Sized")))
                    .collect::<Vec<_>>();
                format!("{}<{}>", s.name, lifetimes.join(", "))
            } else if s.parameters.is_empty() {
                types.name(s.name).unwrap().replace("'_", "'src")
            } else {
                return Err(format!("{}: expected one borrow source per generic field", s.name));
            };
            let mut decl = if matches!(s.refinement, Some(crate::parser::Refinement::Scalar(_))) {
                "#[repr(transparent)]\n#[derive(Clone, Copy)]\n".into()
            } else if s.refinement.is_some() {
                "#[repr(transparent)]\n".into()
            } else if s.parameters.is_empty() {
                derives(s.derive_clone, s.derive_copy)
            } else {
                String::new()
            };
            decl += &s.structural.rust();
            if s.public {
                decl += "pub ";
            }
            decl += &format!("struct {name}");
            let members = s
                .fields
                .iter()
                .map(|(field, ty, _)| {
                    let mut rust = types.field_with_params(ty, &s.parameters)?;
                    if let Some(slot) =
                        slots.and_then(|slots| slots.iter().position(|name| name == field))
                    {
                        rust = rust.replace("'src", &format!("'src{slot}"));
                    }
                    Ok(if s.positional {
                        format!("pub {rust}")
                    } else if s.refinement.is_some() || s.proof_field.is_some() {
                        format!("r#{field}: {rust}")
                    } else {
                        format!("pub r#{field}: {rust}")
                    })
                })
                .collect::<Result<Vec<_>, String>>()?
                .join(", ");
            if s.positional {
                decl += &format!("({members});\n");
            } else {
                decl += &format!(" {{ {members} }}\n");
            }
            if !s.parameters.is_empty() && (s.derive_clone || s.derive_copy) {
                // Rust's derive adds T: Copy/Clone even for &T. The exported
                // type parameters occur only behind shared references.
                let params = s.parameters.iter()
                    .map(|p| format!("{p}: ?Sized"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let mut args = vec!["'_"; slots.map_or(0, Vec::len)];
                args.extend_from_slice(&s.parameters);
                let template = format!("{}<{}>", s.name, args.join(", "));
                let body = if s.derive_copy {
                    decl += &format!("impl<{params}> ::std::marker::Copy for {template} {{}}\n");
                    "*self".to_owned()
                } else {
                    let fields = s.fields.iter().enumerate()
                        .map(|(i, (field, ty, _))| {
                            let name = if s.positional { i.to_string() } else { format!("r#{field}") };
                            let copy = if ty.referent().is_some() { "" } else { ".clone()" };
                            format!("{name}: self.{name}{copy}")
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("Self {{ {fields} }}")
                };
                decl += &format!("impl<{params}> ::std::clone::Clone for {template} {{ fn clone(&self) -> Self {{ {body} }} }}\n");
            }
            types.declarations += &decl;
        }
        for e in file
            .enums
            .iter()
            .filter(|e| types.names.contains_key(e.name))
        {
            let name = types.name(e.name).unwrap().replace("'_", "'src");
            let mut decl = derives(e.derive_clone, e.derive_copy);
            decl += &e.structural.rust();
            decl += &format!("pub enum {name} {{\n");
            for (variant, fields) in &e.variants {
                decl += &format!("    r#{variant}");
                if !fields.is_empty() {
                    let fields = fields
                        .iter()
                        .map(|ty| types.field(ty))
                        .collect::<Result<Vec<_>, _>>()?;
                    decl += &format!("({})", fields.join(", "));
                }
                decl += ",\n";
            }
            types.declarations += &decl;
            types.declarations += "}\n";
        }
        for interface in file.traits.iter().filter(|t| interfaces.contains(t.name)) {
            let visibility = if interface.public { "pub " } else { "" };
            types.declarations += &format!("{visibility}trait {} {{\n", interface.name);
            for method in &interface.methods {
                let f = &method.function;
                let output = match &f.returns {
                    Some(ty) => types.field(ty)?,
                    None => "()".into(),
                };
                types.declarations += &format!("    fn {}(&self) -> {output};\n", f.name);
            }
            types.declarations += "}\n";
        }
        Ok(types)
    }

    pub(in crate::aot) fn independent_output(&self, function: &Function<'_>) -> bool {
        !function.return_origins.is_reference()
            && function.returns.as_ref().is_some_and(|ty| {
                record_name(ty).is_some_and(|name| self.slots.contains_key(name))
                    || ty.referent().is_some()
            })
    }

    // Follow the checked values, not the spelling or order of constructor
    // arguments. Inlined callbacks, early returns and branches all use this IR.
    pub(in crate::aot) fn field_sources(
        &self,
        function: &Function<'_>,
        program: &Checked,
    ) -> Option<FieldSources> {
        // A generic helper such as identity<T>(v: T) -> T may be specialized
        // with a record. Use that record's slots instead of joining its loans.
        let slots = |ty: &TypeName, value: Option<&usize>| {
            let name = record_name(ty)?;
            if matches!(ty, TypeName::Named(_)) && function.generics.contains(&name) {
                let crate::value::Ty::Struct(s) = &program.steps[*value?].ty else {
                    return None;
                };
                return self.slots.get(&s.0.name);
            }
            self.slots.get(name)
        };
        let result = slots(function.returns.as_ref()?, program.outputs.first());
        if function.return_origins.is_reference()
            || (result.is_none() && !self.independent_output(function))
        {
            return None;
        }
        let fields = match result {
            Some(slots) => slots
                .iter()
                .map(|n| Some(n.as_str()))
                .collect(),
            _ => vec![None],
        };
        let mut inputs = BTreeMap::new();
        let mut counts = Vec::new();
        for (index, param) in function.parameters.iter().enumerate() {
            let start = inputs.len();
            match param.ty.as_ref()? {
                ty if let Some(fields) = slots(ty, program.blocks.first()?.arguments.get(index)) => {
                    for field in fields {
                        inputs.insert((index, Some(field.as_str())), inputs.len());
                    }
                }
                ty if ty.referent().is_some()
                    || (param.reference
                        && matches!(Boundary::annotation(ty, self), Some(Boundary::String))) =>
                {
                    inputs.insert((index, None), inputs.len());
                }
                ty if self.borrows(ty) => return None,
                _ => {}
            }
            counts.push(inputs.len() - start);
        }
        let mut sources = Vec::new();
        for field in fields {
            let mut work = vec![(*program.outputs.first()?, field)];
            let mut seen = BTreeSet::new();
            let mut origins = BTreeSet::new();
            while let Some((id, field)) = work.pop() {
                if !seen.insert((id, field)) {
                    continue;
                }
                let step = &program.steps[id];
                match &step.instruction {
                    Instruction::Alias(input) => work.push((*input, field)),
                    Instruction::Apply(Operator::BorrowStr, args) => work.push((args[0], field)),
                    // A derived Clone matches Option/Result and rebuilds the
                    // active variant. None and owned payloads supply no loan.
                    Instruction::Apply(Operator::Variant(..), args) if field.is_none() => {
                        for &arg in args {
                            if program.steps[arg].ty.carries_borrow() {
                                work.push((arg, None));
                            }
                        }
                    }
                    Instruction::Apply(Operator::Payload(..) | Operator::Unwrap, args)
                        if field.is_none() && step.ty.carries_borrow() =>
                    {
                        work.push((args[0], None));
                    }
                    Instruction::Apply(Operator::Field(name), args) if field.is_none() => {
                        work.push((args[0], Some(name)));
                    }
                    Instruction::Apply(Operator::Construct(record), args) => {
                        let name = field?;
                        let idx = record.0.fields.iter().position(|f| f.name == name)?;
                        work.push((args[idx], None));
                    }
                    Instruction::BlockArgument(slot) if step.block == 0 => {
                        origins.insert(*inputs.get(&(*slot, field))?);
                    }
                    Instruction::BlockArgument(slot) => {
                        for block in &program.blocks {
                            if let Some(Terminator::Jump { to, args }) = &block.end
                                && *to == step.block
                            {
                                work.push((args[*slot], field));
                            }
                        }
                    }
                    _ if step.static_text => {}
                    _ => return None,
                }
            }
            sources.push(origins);
        }
        Some(FieldSources { counts, sources })
    }

    pub(in crate::aot) fn generic_record(&self, name: &str, args: &[String]) -> Option<String> {
        if self.vector_refinements.contains(name)
            && let [element] = args
        {
            return Some(format!("{name}<{element}>"));
        }
        if self.borrowed_generics.get(name).copied()? != args.len() {
            return None;
        }
        let mut params = vec!["'_"; self.slots.get(name)?.len()];
        params.extend(args.iter().map(|arg| match arg.as_str() {
            "String" | "::std::string::String" => "str",
            other => other,
        }));
        Some(format!("{name}<{}>", params.join(", ")))
    }

    pub(super) fn marker(&self, name: &str, item: &Boundary) -> Option<String> {
        Some(format!("{}<{item}>", self.markers.get(name)?))
    }

    // Keep an elided reference outside fn(...). Writing fn(&str) here would
    // quantify over a fresh lifetime instead of the caller's lifetime.
    pub(in crate::aot) fn marker_alias(&self, marker: MarkerKind) -> Option<&str> {
        self.marker_aliases
            .iter()
            .find(|(kind, _)| *kind == marker)
            .map(|(_, name)| name.as_str())
    }

    pub(super) fn arena_path<'a>(&'a self, path: &'a str) -> Option<&'a str> {
        self.arena_imports
            .get(path)
            .map(String::as_str)
            .or_else(|| path.ends_with("::Arena").then_some(path))
    }

    fn borrows(&self, ty: &TypeName) -> bool {
        match ty {
            TypeName::Const(_) | TypeName::NatLiteral(_) => false,
            TypeName::SourcedRef { .. } => true,
            TypeName::Dyn { sources, .. } => !sources.is_empty(),
            TypeName::Named(name) => self.names.get(name).copied().unwrap_or(false),
            TypeName::Applied { constructor, .. }
                if matches!(constructor.as_str(), "Ref" | "std::borrow::Ref") =>
            {
                true
            }
            TypeName::Applied { constructor, .. } if self.borrowed_generics.contains_key(constructor) => true,
            TypeName::Applied { arguments, .. } | TypeName::Tuple(arguments) => {
                arguments.iter().any(|a| self.borrows(a))
            }
        }
    }

    fn field(&self, ty: &TypeName) -> Result<String, String> {
        self.field_with_params(ty, &[])
    }

    fn field_with_params(&self, ty: &TypeName, params: &[&str]) -> Result<String, String> {
        let field = Boundary::with_params(ty, self, params)
            .ok_or_else(|| format!("unsupported exported field type {ty}"))?;
        Ok(field
            .to_string()
            .replace('&', "&'src ")
            .replace("'_", "'src"))
    }

    pub(in crate::aot) fn declares(&self, name: &str) -> bool {
        self.names.contains_key(name)
    }

    pub(in crate::aot) fn name(&self, name: &str) -> Option<String> {
        self.names.get(name).map(|borrow| {
            if *borrow {
                let count = self.slots.get(name).map_or(1, Vec::len);
                format!("{name}<{}>", vec!["'_"; count].join(", "))
            } else {
                name.into()
            }
        })
    }
}

impl crate::parser::MarkerLifetimes {
    pub(in crate::aot) fn signature(
        &self,
        name: &str,
        mut params: Vec<String>,
        mut output: String,
    ) -> (String, String, String) {
        // Give each distinct intersection a lifetime. For example ref[a]
        // outlives ref[a, b], while ref[a] and ref[b] are independent.
        let mut sets = BTreeSet::new();
        for sources in self.inputs.values().chain(&self.output) {
            for &i in sources {
                sets.insert(BTreeSet::from([i]));
            }
            if !sources.is_empty() {
                sets.insert(sources.clone());
            }
        }
        let lifetime = |set: &BTreeSet<usize>| {
            if set.is_empty() {
                "'static".to_owned()
            } else {
                format!(
                    "'src{}",
                    set.iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join("_")
                )
            }
        };
        let mut declarations = Vec::new();
        for sources in &sets {
            let label = lifetime(sources);
            if sources.len() == 1 {
                let i = *sources.first().unwrap();
                params[i] = params[i].replacen('&', &format!("&{label} "), 1);
            }
            let bounds = sets
                .iter()
                .filter(|s| sources != *s && sources.is_subset(s))
                .map(lifetime)
                .collect::<Vec<_>>();
            declarations.push(if bounds.is_empty() {
                label
            } else {
                format!("{label}: {}", bounds.join(" + "))
            });
        }
        for (&i, sources) in &self.inputs {
            params[i] = params[i].replacen('&', &format!("&{} ", lifetime(sources)), 1);
        }
        if let Some(sources) = &self.output {
            output = output.replacen('&', &format!("&{} ", lifetime(sources)), 1);
        }
        let name = if declarations.is_empty() {
            name.into()
        } else {
            format!("{name}<{}>", declarations.join(", "))
        };
        (name, params.join(", "), output)
    }
}

pub(in crate::aot) struct FieldSources {
    counts: Vec<usize>,
    sources: Vec<BTreeSet<usize>>,
}

impl FieldSources {
    // Only the possible suppliers share the callback's result lifetime.
    pub(in crate::aot) fn callback_bound(
        &self,
        mut params: Vec<String>,
        output: &str,
    ) -> Option<String> {
        let [sources] = self.sources.as_slice() else {
            return None;
        };
        let item = output.strip_prefix('&')?;
        let mut next = 0;
        for (param, &count) in params.iter_mut().zip(&self.counts) {
            if count == 0 {
                continue;
            }
            if count != 1 || !param.starts_with('&') {
                return None;
            }
            if sources.contains(&next) {
                param.insert_str(1, "'call ");
            }
            next += 1;
        }
        let args = params.join(", ");
        Some(if sources.is_empty() {
            format!("impl Fn({args}) -> &'static {item}")
        } else {
            format!("impl for<'call> Fn({args}) -> &'call {item}")
        })
    }

    pub(in crate::aot) fn signature(
        &self,
        name: &str,
        mut params: Vec<String>,
        mut output: String,
    ) -> (String, String, String) {
        let mut lifetimes = Vec::new();
        for (param, &count) in params.iter_mut().zip(&self.counts) {
            for _ in 0..count {
                let lifetime = format!("'src{}", lifetimes.len());
                *param = if param.contains("'_") {
                    param.replacen("'_", &lifetime, 1)
                } else {
                    param.replacen('&', &format!("&{lifetime} "), 1)
                };
                lifetimes.push(lifetime);
            }
        }
        let mut declarations = lifetimes.clone();
        for (slot, sources) in self.sources.iter().enumerate() {
            let lifetime = match sources.len() {
                0 => "'static".to_owned(),
                1 => lifetimes[*sources.first().unwrap()].clone(),
                _ => {
                    // This field alone is limited by all possible suppliers.
                    // Other fields keep their independent input lifetimes.
                    let common = format!("'out{slot}");
                    for &index in sources {
                        let sep = if declarations[index].contains(':') {
                            " + "
                        } else {
                            ": "
                        };
                        declarations[index].push_str(sep);
                        declarations[index].push_str(&common);
                    }
                    declarations.push(common.clone());
                    common
                }
            };
            if output.contains("'_") {
                output = output.replacen("'_", &lifetime, 1);
            } else {
                output = output.replacen('&', &format!("&{lifetime} "), 1);
            }
        }
        let name = if declarations.is_empty() {
            name.to_owned()
        } else {
            format!("{name}<{}>", declarations.join(", "))
        };
        (name, params.join(", "), output)
    }
}

fn derives(clone: bool, copy: bool) -> String {
    if copy {
        "#[derive(Clone, Copy)]\n".into()
    } else if clone {
        "#[derive(Clone)]\n".into()
    } else {
        String::new()
    }
}
