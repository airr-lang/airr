use super::{Diagnostic, Item, NativeType, Position, Project, RecordType, parser};
use crate::value::{EnumLayout, EnumType, Field, Layout, Ty, VariantLayout};
use std::collections::HashMap;

impl<'a> Project<'a> {
    pub(crate) fn check_field(
        &self,
        from: usize,
        ty: &Ty,
        field: &str,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if let Some(Item::Struct(owner, index)) = self.nominal_item(ty) {
            if self.modules[owner].file.structs[index]
                .proof_field
                .as_ref()
                .is_some_and(|p| p.name == field)
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("proof field {field} has no runtime value"),
                ));
            }
            self.check_public_fields(from, owner, index, Some(field), pos)?;
        }
        Ok(())
    }

    /// A constructor exposes every field, including fields omitted at the call site.
    pub(crate) fn check_public_fields(
        &self,
        from: usize,
        owner: usize,
        index: usize,
        selected: Option<&str>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let decl = &self.modules[owner].file.structs[index];
        #[cfg(feature = "ts")]
        if self.cfg.is_ts() && decl.fields.iter().any(|(name, _, _)| name.starts_with("#ts:")) {
            return Err(Diagnostic::new(
                "FieldError", pos, format!("{} is an opaque handle provided by its TypeScript adapter", decl.name),
            ));
        }
        if self.package(from) != self.package(owner)
            && let Some(field) = decl
                .private_fields
                .iter()
                .map(|&i| &decl.fields[i].0)
                .find(|name| selected.is_none_or(|s| s == name.as_str()))
        {
            return Err(Diagnostic::new(
                "FieldError",
                pos,
                format!("private field {}.{field}", decl.name),
            ));
        }
        Ok(())
    }

    pub fn object_trait(
        &self,
        owner: usize,
        name: &str,
        pos: Position,
    ) -> Result<super::TraitId, Diagnostic> {
        let Some(Item::Trait(id)) = self.resolve_item(owner, name, pos, None)? else {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("expected trait {name}"),
            ));
        };
        let decl = self.trait_decl(id);
        if !decl.parameters.is_empty() || !decl.associated.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("dyn {name} needs concrete trait arguments and associated types"),
            ));
        }
        for method in &decl.methods {
            let f = &method.function;
            if !matches!(&f.parameters[..], [p] if p.name == "self" && p.reference && !p.mutable)
                || f.is_async
                || f.is_generic()
                || f.return_origins.is_reference()
                || f.raises.is_some()
                || f.infer_raises
                || f.returns
                    .as_ref()
                    .is_some_and(|ty| ty.any_name(&|n| n == "Self"))
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "dyn {name} currently requires a shared receiver and a concrete result for {}",
                        f.name
                    ),
                ));
            }
        }
        Ok(id)
    }

    pub(super) fn validate_types(&self) -> Result<(), Diagnostic> {
        for (owner, module) in self.modules.iter().enumerate() {
            for rule in &module.file.proof_impls {
                self.validate_proof_impl(owner, rule).map_err(|e| {
                    Diagnostic::new("ProofError", rule.pos, format!("invalid proof impl: {e:#}"))
                        .in_file(&module.source)
                })?;
            }
            // Constant initializers may already use a predicate's decision.
            // Check the whole declaration group before evaluating any of them.
            for (index, p) in module.file.predicates.iter().enumerate() {
                let shadowed = match &p.family {
                    parser::PredicateFamily::Nat(_) if self.nat_shadowed(owner, p.pos)? => Some("Nat"),
                    parser::PredicateFamily::Lists(_) => match self.resolve_item(owner, "List", p.pos, None)? {
                        None | Some(Item::Module(_)) => None,
                        Some(Item::Enum(m, i)) if self.is_std_enum(m, i, "List") => None,
                        _ => Some("List"),
                    },
                    _ => None,
                };
                if let Some(data) = shadowed {
                    return Err(Diagnostic::new(
                        "ProofError",
                        p.pos,
                        format!("indexed propositions require the logical {data}, shadowed by a local declaration"),
                    )
                    .in_file(&module.source));
                }
                let check = match &p.family {
                    parser::PredicateFamily::Lists(_) => {
                        self.with_list_predicate(owner, index, airr_proof_ir::ListPredicate::check_with)
                    }
                    _ => p.family.check(&self.proof_name(owner, p.name)),
                };
                check.map_err(|e| {
                    Diagnostic::new("ProofError", p.pos, format!("{}: {e:#}", p.name))
                        .in_file(&module.source)
                })?;
            }
            for alias in &module.file.type_aliases {
                if module.file.marker_kind(alias).is_none() {
                    return Err(Diagnostic::new(
                        "TypeError", alias.pos,
                        "expected a type alias for PhantomData<T>, PhantomData<fn(T)> or PhantomData<Cell<T>>",
                    ).in_file(&module.source));
                }
            }
            for (index, record) in module.file.structs.iter().enumerate() {
                let arguments = (0..record.parameters.len()).map(Ty::Infer).collect();
                let layout = self.record_type(owner, index, arguments, &mut vec![])?;
                if let Some(constraint) = &record.refinement {
                    let base = &layout.0.fields[0].ty;
                    let valid = match constraint {
                        parser::Refinement::Scalar(tests) => *base == tests[0].bound.ty(),
                        parser::Refinement::NonEmpty => base.vector_element().is_some(),
                        parser::Refinement::Sorted { .. } => {
                            if record.parameters.is_empty() {
                                self.sorted_order(&layout)?;
                            } else {
                                for ty in [Ty::I64, Ty::U8] {
                                    let concrete =
                                        self.record_type(owner, index, vec![ty], &mut vec![])?;
                                    self.sorted_order(&concrete)?;
                                }
                            }
                            true
                        }
                    };
                    if !valid {
                        return Err(Diagnostic::new(
                            "TypeError",
                            record.pos,
                            "a refinement requires the built-in type and predicate",
                        )
                        .in_file(&module.source));
                    }
                }
                if let Some(proof) = &record.proof_field {
                    if !record.parameters.is_empty()
                        || record.private_fields != [0]
                        || !matches!(layout.0.fields.as_slice(), [f] if f.ty == Ty::Nat && f.name == proof.index)
                    {
                        return Err(Diagnostic::new(
                            "ProofError",
                            proof.pos,
                            "expected one private Nat field before the proof field",
                        )
                        .in_file(&module.source));
                    }
                    if let parser::FieldClaim::Predicate(name) = &proof.claim {
                        self.field_predicate(owner, name, proof.pos)
                            .map_err(|e| e.in_file(&module.source))?;
                    } else if self.nat_shadowed(owner, proof.pos)? {
                        return Err(Diagnostic::new(
                            "ProofError",
                            proof.pos,
                            "Nat bound requires the standard Nat",
                        )
                        .in_file(&module.source));
                    }
                }
            }
            for (index, declaration) in module.file.enums.iter().enumerate() {
                if declaration.successor.is_some() {
                    if self.nat_shadowed(owner, declaration.pos)? {
                        return Err(Diagnostic::new(
                            "TypeError",
                            declaration.pos,
                            "length index Nat is shadowed by a local declaration",
                        )
                        .in_file(&module.source));
                    }
                    crate::check::inductive::family(self, owner, index)?;
                    continue;
                }
                let arguments = (0..declaration.parameters.len()).map(Ty::Infer).collect();
                self.enum_type(owner, index, arguments, &mut vec![])
                    .map_err(|e| e.in_file(&module.source))?;
            }
            for function in &module.file.functions {
                self.validate_signature(owner, function, HashMap::new())
                    .map_err(|e| e.in_file(&module.source))?;
            }
            for (index, declaration) in module.file.traits.iter().enumerate() {
                let mut scope = self
                    .symbolic_trait(super::TraitId { owner, index })
                    .map_err(|e| e.in_file(&module.source))?;
                if super::instances::algebraic(declaration) {
                    // Proof domains have no runtime layout. Keep them distinct
                    // from Self until the algebraic signature check.
                    scope.insert("Int".into(), Ty::Infer(scope.len()));
                    if super::instances::uses_uint64(declaration) {
                        scope.insert("UInt64".into(), Ty::Infer(scope.len()));
                    }
                }
                for method in &declaration.methods {
                    self.validate_signature(owner, &method.function, scope.clone())
                        .map_err(|e| e.in_file(&module.source))?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn validate_signature(
        &self,
        owner: usize,
        function: &parser::Function<'_>,
        mut bindings: HashMap<String, Ty>,
    ) -> Result<(), Diagnostic> {
        let pos = function.pos;
        if function.is_indexed() {
            bindings.insert("Nat".into(), Ty::I64);
            crate::check::indexed::validate(self, owner, function)?;
        }
        self.bind_proof_types(owner, function, None, &mut bindings)?;
        for &p in &function.generics {
            if bindings
                .insert(p.into(), Ty::Infer(bindings.len()))
                .is_some()
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("duplicate type parameter {p}"),
                ));
            }
        }
        self.symbolic_bounds(owner, &function.bounds, &mut bindings, &[], pos)?;
        if function.return_origins.is_static()
            && let Some(result) = &function.returns
            && self.bound_type(owner, result, &bindings, None, pos)? != Ty::String
        {
            return Err(Diagnostic::new(
                "TypeError", pos, "ref[static] currently requires a String result",
            ));
        }
        if let Some(raised) = &function.raises {
            self.raise_contract(owner, raised, &bindings, pos)?;
        }
        let mut result = function.returns.as_ref();
        let markers = &function.marker_lifetimes;
        if !markers.is_empty() {
            let check = |ty: &parser::TypeName| -> Result<(), Diagnostic> {
                let resolved = self.bound_type(owner, ty, &bindings, None, pos)?;
                if resolved.borrowed_marker().is_none() {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "nested ref sources require a PhantomData marker",
                    ));
                }
                Ok(())
            };
            for &i in markers.inputs.keys() {
                let param = &function.parameters[i];
                if param.mutable || param.reference {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        "pass a lifetime marker by value",
                    ));
                }
                check(param.ty.as_ref().unwrap())?;
            }
            if markers.output.is_some() {
                check(result.unwrap())?;
            }
        }
        if let Some((name, sources)) = result.and_then(parser::TypeName::boxed_trait) {
            if let Some(parser::TypeName::Applied { constructor, .. }) = result
                && self.type_item(owner, constructor, pos, None)?
                    != Some(Item::Type(NativeType::Boxed))
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "expected std::boxed::Box for a trait object",
                ));
            }
            self.object_trait(owner, name, pos)?;
            if function.return_origins.is_reference()
                || function.is_async
                || function.infer_raises
                || function.raises.is_some()
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "expected a synchronous owned trait object return",
                ));
            }
            for source in sources {
                if !function
                    .parameters
                    .iter()
                    .any(|p| p.name == source && (p.reference || p.mutable))
                {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        format!("dyn {name} source {source} must be a borrowed parameter"),
                    ));
                }
            }
            result = None;
        }
        // Check the element types without allocating a speculative layout.
        // The call checks each length again using its actual value.
        let length = |name: &str, index: bool| {
            if index && function.contract.implicit.is_some_and(|(n, _)| n == name) {
                return Ok(Some(parser::TypeName::Const(
                    parser::ConstLiteral::Integer(0),
                )));
            }
            if index
                && function
                    .parameters
                    .iter()
                    .any(|p| p.name == name && p.ty.as_ref().is_some_and(parser::TypeName::is_nat))
            {
                return Ok(Some(parser::TypeName::Const(
                    parser::ConstLiteral::Integer(0),
                )));
            }
            Ok(function
                .const_parameters
                .iter()
                .find(|p| p.name == name)
                .map(|p| {
                    if p.ty == "bool" {
                        parser::ConstLiteral::Bool(false)
                    } else {
                        parser::ConstLiteral::Integer(0)
                    }
                })
                .map(parser::TypeName::Const))
        };
        for ty in function
            .parameters
            .iter()
            .filter_map(|p| p.ty.as_ref())
            .chain(result)
            .chain(
                function
                    .bounds
                    .iter()
                    .flat_map(|(_, bound)| &bound.arguments),
            )
        {
            let ty = crate::check::specialize_lengths(ty, length)?;
            self.bound_type(owner, &ty, &bindings, None, pos)?;
        }
        Ok(())
    }

    pub fn raise_contract<'n>(
        &self,
        module: usize,
        names: &'n [String],
        bindings: &HashMap<String, Ty>,
        pos: Position,
    ) -> Result<(Option<(&'n str, Ty)>, crate::value::ErrorSet), Diagnostic> {
        let mut user_error = None;
        let mut diagnostics = Vec::new();
        for name in names {
            if let Some(Ty::Errors(set)) = bindings.get(name) {
                diagnostics.extend(set.0.iter().cloned());
                continue;
            }
            let ty = match self.bound_type(
                module,
                &parser::TypeName::Named(name.clone()),
                bindings,
                None,
                pos,
            ) {
                Ok(ty) => ty,
                Err(_)
                    if matches!(
                        name.as_str(),
                        "IoError"
                            | "LengthError"
                            | "AssertionError"
                            | "DivisionByZeroError"
                            | "ArgumentError"
                            | "PrecisionLossError"
                            | "RegexError"
                            | "ParseError"
                            | "FormatError"
                            | "ShapeError"
                            | "ThreadError"
                            | "Utf8Error"
                            | "RuntimeError"
                            | "TypeError"
                    ) =>
                {
                    diagnostics.push(name.clone());
                    continue;
                }
                Err(_)
                    if name
                        .split_once("::")
                        .is_some_and(|(base, _)| bindings.contains_key(base)) =>
                {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("unknown or ambiguous associated error type or error set {name}"),
                    ));
                }
                Err(error) => return Err(error),
            };
            // Existing effect sets such as LengthError | IndexError retain
            // their diagnostic contract. A single named type is recoverable.
            if names.len() > 1 && self.runtime_effect(&ty) {
                diagnostics.push(name.clone());
                continue;
            }
            if user_error.as_ref().is_some_and(|(_, prior)| prior != &ty) {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "raises requires one error type; use a named error enum and From conversions",
                ));
            }
            user_error = Some((name.as_str(), ty));
        }
        diagnostics.sort();
        diagnostics.dedup();
        Ok((user_error, crate::value::ErrorSet(diagnostics)))
    }

    pub fn result_type(&self, success: Ty, error: Ty, pos: Position) -> Result<Ty, Diagnostic> {
        let Item::Enum(m, i) = self.std_item(&["result", "Result"], pos)? else {
            return Err(Diagnostic::compiler("missing std::result::Result"));
        };
        self.enum_type(m, i, vec![success, error], &mut vec![])
            .map(Ty::Enum)
    }

    pub fn result_items<'t>(&self, ty: &'t Ty, pos: Position) -> Option<(&'t Ty, &'t Ty)> {
        let Ty::Enum(layout) = ty else { return None };
        let [value, error] = layout.0.arguments.as_slice() else {
            return None;
        };
        if layout.0.name != "Result" {
            return None;
        }
        let Item::Enum(owner, _) = self.std_item(&["result", "Result"], pos).ok()? else {
            return None;
        };
        (layout.0.module == self.modules[owner].identity).then_some((value, error))
    }

    pub(crate) fn field_predicate(
        &self,
        owner: usize,
        name: &str,
        pos: Position,
    ) -> Result<(usize, usize), Diagnostic> {
        match self.resolve_item(owner, name, pos, None)? {
            Some(Item::Predicate(m, i))
                if self.modules[m].file.predicates[i].family.as_nat().is_some() =>
            {
                Ok((m, i))
            }
            _ => Err(Diagnostic::new(
                "ProofError",
                pos,
                "expected a Nat-indexed proposition",
            )),
        }
    }

    pub(crate) fn refinement(&self, ty: &Ty) -> Option<&parser::Refinement> {
        let Item::Struct(m, i) = self.nominal_item(ty)? else { return None };
        self.modules[m].file.structs[i].refinement.as_ref()
    }

    pub(crate) fn is_refined_vector(&self, ty: &Ty) -> bool {
        matches!(
            self.refinement(ty),
            Some(parser::Refinement::NonEmpty | parser::Refinement::Sorted { .. })
        )
    }

    pub(crate) fn proof_record(&self, ty: &Ty) -> Option<&parser::ProofField<'a>> {
        let Item::Struct(m, i) = self.nominal_item(ty)? else { return None };
        self.modules[m].file.structs[i].proof_field.as_ref()
    }

    pub(crate) fn nat_layout(&self, pos: Position) -> Result<EnumType, Diagnostic> {
        let Item::Enum(m, i) = self.std_item(&["nat", "Nat"], pos)? else {
            return Err(Diagnostic::compiler("invalid standard Nat"));
        };
        self.enum_type(m, i, vec![], &mut vec![])
    }

    pub(crate) fn is_std_list(&self, layout: &EnumType) -> bool {
        layout.0.name == "List"
            && matches!(self.std_item(&["list", "List"], Position::START),
                Ok(Item::Enum(m, _)) if self.modules[m].identity == layout.0.module)
    }

    pub fn runtime_effect(&self, ty: &Ty) -> bool {
        self.is_index_error(ty) || self.is_overflow_error(ty)
    }

    pub fn is_index_error(&self, ty: &Ty) -> bool {
        matches!((ty, self.std_item(&["slice", "IndexError"], Position::START)), (Ty::Struct(s), Ok(Item::Struct(m, i)))
            if s.0.module == self.modules[m].identity && s.0.name == self.modules[m].file.structs[i].name)
    }

    pub fn is_overflow_error(&self, ty: &Ty) -> bool {
        matches!((ty, self.std_item(&["num", "OverflowError"], Position::START)), (Ty::Struct(s), Ok(Item::Struct(m, i)))
            if s.0.module == self.modules[m].identity && s.0.name == self.modules[m].file.structs[i].name)
    }

    pub fn resolve_type(
        &self,
        owner: usize,
        ty: &parser::TypeName,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
    ) -> Result<Ty, Diagnostic> {
        self.bound_type(owner, ty, &HashMap::new(), imports, pos)
    }

    pub fn bound_type(
        &self,
        owner: usize,
        ty: &parser::TypeName,
        bindings: &HashMap<String, Ty>,
        imports: Option<&[parser::Import<'a>]>,
        pos: Position,
    ) -> Result<Ty, Diagnostic> {
        self.resolve_field_type(owner, ty, bindings, pos, imports, &mut vec![])
            .map_err(|e| e.in_file(&self.modules[owner].source))
    }

    fn nat_bound(
        &self,
        owner: usize,
        bound: &parser::TypeName,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
    ) -> Result<num_bigint::BigUint, Diagnostic> {
        use crate::value::Value;
        use parser::{ConstLiteral, TypeName};
        let invalid = || Diagnostic::new("TypeError", pos, format!("expected a constant Nat bound, received {bound}"));
        match bound {
            TypeName::Const(ConstLiteral::Integer(n)) => (*n).try_into().map_err(|_| invalid()),
            TypeName::NatLiteral(s) => s.parse().map_err(|_| invalid()),
            TypeName::Named(name) => {
                if let Some(Item::Constant(m, i)) = self.resolve_item(owner, name, pos, imports)?
                    && let Value::Nat(n) = crate::check::constant_value(self, m, i)?
                {
                    return n.as_str().parse().map_err(|_| invalid());
                }
                Err(invalid())
            }
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "#sum" => arguments
                .iter()
                .try_fold(num_bigint::BigUint::default(), |sum, term| {
                    Ok(sum + self.nat_bound(owner, term, pos, imports)?)
                }),
            _ => Err(invalid()),
        }
    }

    fn array_length(
        &self,
        owner: usize,
        length: &parser::TypeName,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
    ) -> Result<usize, Diagnostic> {
        use crate::value::Value;
        use parser::{ConstLiteral, TypeName};
        let invalid = || {
            Diagnostic::new(
                "TypeError",
                pos,
                format!("expected a nonnegative constant array length, received {length}"),
            )
        };
        match length {
            TypeName::Const(ConstLiteral::Integer(n)) => usize::try_from(*n).map_err(|_| invalid()),
            TypeName::Named(name) => {
                let Some(Item::Constant(m, i)) = self.resolve_item(owner, name, pos, imports)?
                else {
                    return Err(invalid());
                };
                match crate::check::constant_value(self, m, i)? {
                    Value::Usize(n) => Ok(n),
                    Value::I64(n) => usize::try_from(n).map_err(|_| invalid()),
                    _ => Err(invalid()),
                }
            }
            TypeName::Applied {
                constructor,
                arguments,
            } if constructor == "#sum" => arguments.iter().try_fold(0usize, |total, term| {
                let part = self.array_length(owner, term, pos, imports)?;
                total
                    .checked_add(part)
                    .ok_or_else(|| Diagnostic::new("OverflowError", pos, "array length overflow"))
            }),
            _ => Err(invalid()),
        }
    }

    pub(crate) fn type_item(
        &self,
        owner: usize,
        name: &str,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
    ) -> Result<Option<Item>, Diagnostic> {
        // Only the bundled module that owns an adapter can name its private state.
        if self.is_standard(owner) {
            use crate::value::RustObject;
            let state: Option<&'static Ty> = match (self.modules[owner].name.as_str(), name) {
                ("std.python.tempfile", "TempOwner") => Some(&Ty::RustObject(RustObject::Temporary)),
                ("std.python.hashlib", "DigestState") => Some(&Ty::RustObject(RustObject::Digest)),
                ("std.python.tomllib", "TomlNode") => Some(&Ty::RustObject(RustObject::TomlValue)),
                ("std.python.csv", "CsvInput") => Some(&Ty::RustObject(RustObject::CsvReader)),
                ("std.python.csv", "CsvOutput") => Some(&Ty::RustObject(RustObject::CsvWriter)),
                ("std.python.zipfile", "ZipState") => Some(&Ty::RustObject(RustObject::ZipArchive)),
                ("std.python.tarfile", "TarState") => Some(&Ty::RustObject(RustObject::TarArchive)),
                ("std.python.argparse", "ParserState") => Some(&Ty::RustObject(RustObject::Arguments)),
                ("std.python.argparse", "ParsedState") => Some(&Ty::RustObject(RustObject::Namespace)),
                ("std.python.io" | "std.python.gzip", "StreamState") => Some(&Ty::RustObject(RustObject::Stream)),
                ("std.python.collections", "ContainerState") => Some(&Ty::RustObject(RustObject::Container)),
                ("std.compat.queues", "QueueState") => Some(&Ty::RustObject(RustObject::Container)),
                _ => None,
            };
            if let Some(ty) = state {
                return Ok(Some(Item::Type(NativeType::Scalar(ty))));
            }
        }
        let item = self.resolve_item(owner, name, pos, imports)?.or_else(|| NativeType::named(name).map(Item::Type));
        #[cfg(feature = "compiler")]
        if let Some(item) = item {
            if let Some((module, name)) = self.rust.nominal(item, |path| match path {
                "core::option::Option" => Some(("option", "Option")),
                "core::result::Result" => Some(("result", "Result")),
                _ => None,
            }) {
                return Ok(Some(self.std_item(&[module, name], pos)?));
            }
            if let Some(ty) = self.rust.nominal(item, |path| match path {
                "alloc::string::String" => Some(NativeType::Scalar(&Ty::String)),
                "alloc::vec::Vec" => Some(NativeType::Vector),
                "std::collections::hash::map::HashMap" => Some(NativeType::HashMap),
                "std::collections::hash::set::HashSet" => Some(NativeType::HashSet),
                name if !name.contains("::") => NativeType::named(name),
                _ => None,
            }) {
                return Ok(Some(Item::Type(ty)));
            }
        }
        Ok(item)
    }

    fn resolve_field_type(
        &self,
        owner: usize,
        ty: &parser::TypeName,
        bindings: &HashMap<String, Ty>,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
        active: &mut Vec<Item>,
    ) -> Result<Ty, Diagnostic> {
        self.field_type(owner, ty, bindings, pos, imports, (active, false))
    }

    fn field_type(
        &self,
        owner: usize,
        ty: &parser::TypeName,
        bindings: &HashMap<String, Ty>,
        pos: Position,
        imports: Option<&[parser::Import<'a>]>,
        mode: (&mut Vec<Item>, bool),
    ) -> Result<Ty, Diagnostic> {
        let (active, nominal) = mode;
        let (name, args) = match ty {
            parser::TypeName::SourcedRef { .. } => return Err(Diagnostic::new("TypeError", pos, "nested ref sources require a PhantomData function signature")),
            parser::TypeName::Dyn { .. } => return Err(Diagnostic::new("TypeError", pos, "dyn currently requires a Box return type")),
            parser::TypeName::Const(_) | parser::TypeName::NatLiteral(_) => return Err(Diagnostic::new("TypeError", pos, "expected a type, received a const argument")),
            parser::TypeName::Named(name) => {
                if let Some(ty) = bindings.get(name) {
                    if matches!(ty, Ty::Errors(_)) {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("{name} is an error set, expected a value type"),
                        ));
                    }
                    return if nominal {
                        Ok(ty.box_key())
                    } else {
                        self.expand_box_key(ty, pos)
                    };
                }
                if name
                    .split_once("::")
                    .is_some_and(|(base, _)| bindings.contains_key(base))
                {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("unknown or ambiguous associated type {name}"),
                    ));
                }
                (name, &[][..])
            }
            parser::TypeName::Tuple(arguments) => {
                let items = arguments
                    .iter()
                    .map(|t| self.field_type(owner, t, bindings, pos, imports, (active, nominal)))
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(Ty::Struct(RecordType::tuple(items)));
            }
            parser::TypeName::Applied {
                constructor,
                arguments,
            } => (constructor, arguments.as_slice()),
        };
        if name == "Array" {
            let [item, length] = args else {
                return Err(Diagnostic::new("TypeError", pos, "expected Array<T, N>"));
            };
            let item = self.field_type(owner, item, bindings, pos, imports, (active, nominal))?;
            let len = self.array_length(owner, length, pos, imports)?;
            return RecordType::array(item, len)
                .map(Ty::Struct)
                .map_err(|why| Diagnostic::new("CompileError", pos, why));
        }
        if matches!(name.as_str(), "#mut" | "#mut_slice")
            && let [arg] = args
        {
            let item = self.field_type(owner, arg, bindings, pos, imports, (active, nominal))?;
            return Ok(Ty::Struct(RecordType::mutable_parameter(
                item,
                name == "#mut_slice",
            )));
        }
        let item = self.type_item(owner, name, pos, imports)?;
        if let Some(Item::Struct(m, i)) = item
            && self.modules[m].file.structs[i].nat_bound().is_some()
        {
            let (_, bound) = ty.bounded_parts().ok_or_else(|| {
                Diagnostic::new("TypeError", pos, format!("{name} expects one Nat bound"))
            })?;
            let n = self.nat_bound(owner, bound, pos, imports)?;
            return self
                .record_type(m, i, vec![RecordType::nat_argument(&n)], active)
                .map(Ty::Struct);
        }
        if let Some((_, element, length)) = ty.indexed_parts() {
            if let Some(Item::Enum(m, i)) = item
                && let family = &self.modules[m].file.enums[i]
                && family.successor.is_some()
            {
                let element =
                    self.field_type(owner, element, bindings, pos, imports, (active, nominal))?;
                let len = self.array_length(owner, length, pos, imports)?;
                return RecordType::indexed(&self.modules[m].identity, family.name, element, len)
                    .map(Ty::Struct)
                    .map_err(|why| Diagnostic::new("CompileError", pos, why));
            }
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("{name} is not a length-indexed family"),
            ));
        }
        let arity = match item {
            Some(Item::Enum(m, i)) => self.modules[m].file.enums[i].parameters.len(),
            Some(Item::Struct(m, i)) => self.modules[m].file.structs[i].parameters.len(),
            Some(Item::TypeAlias(m, i)) => self.modules[m].file.type_aliases[i].parameters.len(),
            Some(Item::Type(NativeType::Vector | NativeType::Tensor(_))) => 1,
            Some(Item::Type(NativeType::HashMap)) => 2,
            Some(Item::Type(NativeType::HashSet)) => 1,
            Some(Item::Type(NativeType::Ref)) => 1,
            Some(Item::Type(NativeType::Arena(_))) => 1,
            Some(Item::Type(NativeType::Boxed | NativeType::JoinHandle)) => 1,
            #[cfg(feature = "compiler")]
            Some(item) if self.rust.generic_type(item).is_some() => 1,
            _ => 0,
        };
        if arity != args.len() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!(
                    "{name} expects {arity} type arguments, received {}",
                    args.len()
                ),
            ));
        }
        // Keep the full payload layout for ordinary map and storage views. A
        // reference which closes a cycle needs only the target's nominal identity.
        if item == Some(Item::Type(NativeType::Ref)) && !nominal {
            let target = match self.field_type(
                owner,
                &args[0],
                bindings,
                pos,
                imports,
                (&mut active.clone(), false),
            ) {
                Err(e)
                    if e.message.starts_with("recursive struct ")
                        || e.message.starts_with("recursive enum ") =>
                {
                    self.field_type(owner, &args[0], bindings, pos, imports, (active, true))?
                }
                result => result?,
            };
            return Ok(Ty::Struct(RecordType::borrowed(target)));
        }
        let arguments = args
            .iter()
            .map(|arg| {
                self.field_type(
                    owner,
                    arg,
                    bindings,
                    pos,
                    imports,
                    (
                        active,
                        nominal
                            || matches!(
                                item,
                                Some(Item::Type(NativeType::Boxed | NativeType::Arena(_)))
                            ),
                    ),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        match item {
            Some(Item::Type(NativeType::JoinHandle)) => Ok(Ty::Struct(RecordType::join_handle(
                arguments[0].clone(),
                crate::value::ErrorSet(vec!["#inferred".into()]),
            ))),
            Some(Item::Type(NativeType::Regex)) => Ok(Ty::Regex),
            Some(Item::Type(NativeType::Arena(id))) => Ok(Ty::Struct(RecordType::arena(
                self.rust
                    .dependency_alias(id)
                    .expect("resolved arena crate"),
                arguments[0].clone(),
            ))),
            Some(Item::Type(NativeType::BigInt)) => Ok(Ty::BigInt),
            Some(Item::Type(NativeType::Tensor(kind))) => kind.ty(arguments[0].clone())
                .map_err(|why| Diagnostic::new("TypeError", pos, why)),
            Some(Item::Type(NativeType::Boxed)) => Ok(Ty::Struct(RecordType::boxed(&arguments[0]))),
            Some(Item::Struct(m, i)) if nominal => {
                Ok(Ty::Struct(RecordType(std::sync::Arc::new(Layout {
                    module: self.modules[m].identity.clone(),
                    name: self.modules[m].file.structs[i].name.into(),
                    arguments,
                    fields: vec![],
                }))))
            }
            Some(Item::Enum(m, i)) if self.is_std_enum(m, i, "Nat") => Ok(Ty::Nat),
            Some(Item::Enum(m, i)) if nominal => {
                Ok(Ty::Enum(EnumType(std::sync::Arc::new(EnumLayout {
                    module: self.modules[m].identity.clone(),
                    name: self.modules[m].file.enums[i].name.into(),
                    arguments,
                    variants: vec![],
                }))))
            }
            Some(Item::Type(NativeType::Ref)) => {
                Ok(Ty::Struct(RecordType::borrowed(arguments[0].clone())))
            }
            Some(Item::Type(NativeType::HashMap | NativeType::HashSet)) => {
                Ok(Ty::Hash(crate::value::HashType(arguments)))
            }
            Some(Item::Type(NativeType::Opaque(id))) => {
                Ok(Ty::Struct(self.rust.opaque_types[id].clone()))
            }
            Some(Item::Type(NativeType::Scalar(ty))) => Ok(ty.clone()),
            Some(Item::Type(NativeType::Null)) => Ok(Ty::Null),
            Some(Item::Type(NativeType::ByteView)) => Ok(Ty::ByteView),
            Some(Item::Type(NativeType::Stream(stream))) => Ok(Ty::Stream(stream)),
            Some(Item::Type(NativeType::Vector)) => Ty::vector_of(&arguments[0]).ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("unsupported vector element type {:?}", arguments[0]),
                )
            }),
            Some(Item::Struct(m, i)) => self.record_type(m, i, arguments, active).map(Ty::Struct),
            Some(Item::TypeAlias(m, i)) => {
                let file = &self.modules[m].file;
                let kind = file.marker_kind(&file.type_aliases[i]).ok_or_else(|| {
                    Diagnostic::new("TypeError", pos, format!("unsupported type alias {name}"))
                })?;
                Ok(Ty::Struct(kind.layout(arguments[0].clone())))
            }
            #[cfg(feature = "compiler")]
            Some(item) if let Some(kind) = self.rust.generic_type(item) => {
                let payload = &arguments[0];
                if kind != crate::value::NativeGeneric::PhantomData
                    && !crate::rust_crates::RustType::native_element(kind, payload) {
                    return Err(Diagnostic::new("AbiError", pos, format!("unsupported native type argument {payload:?}")));
                }
                Ok(Ty::Struct(kind.layout(payload.clone())))
            }
            #[cfg(feature = "compiler")]
            Some(item) if let Some(obj)=self.rust.object_type(item) => Ok(Ty::RustObject(obj)),
            Some(Item::RustFunction(i))
                if let Some(record) = self.rust.function(i).record_constructor() =>
            {
                Ok(Ty::Struct(record.clone()))
            }
            Some(Item::Enum(m, i)) => self.enum_type(m, i, arguments, active).map(Ty::Enum),
            _ => Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("unknown type {name}"),
            )),
        }
    }

    pub(crate) fn expand_box_key(&self, ty: &Ty, pos: Position) -> Result<Ty, Diagnostic> {
        let (module, name, args) = match ty {
            Ty::Struct(s) if ty.parameter_name().is_some() || s.opaque_path().is_some()
                || s.0.module == "<nat-index>" => return Ok(ty.clone()),
            Ty::Vector(el) if el.is_aggregate() => {
                let ty = self.expand_box_key(&el.ty(), pos)?;
                return Ty::vector_of(&ty).ok_or_else(|| {
                    Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("unsupported vector element type {ty:?}"),
                    )
                });
            }
            Ty::Struct(s) if s.is_tuple() => {
                return Ok(Ty::Struct(RecordType::tuple(
                    s.0.arguments
                        .iter()
                        .map(|t| self.expand_box_key(t, pos))
                        .collect::<Result<_, _>>()?,
                )));
            }
            Ty::Struct(s) if s.0.module != "<builtin>" && s.arena_element().is_none() && s.0.fields.is_empty() => {
                (&s.0.module, &s.0.name, &s.0.arguments)
            }
            Ty::Enum(e) if e.0.variants.is_empty() => (&e.0.module, &e.0.name, &e.0.arguments),
            Ty::Hash(t) => {
                return Ok(Ty::Hash(crate::value::HashType(
                    t.0.iter()
                        .map(|t| self.expand_box_key(t, pos))
                        .collect::<Result<_, _>>()?,
                )));
            }
            _ => return Ok(ty.clone()),
        };
        let owner = self
            .modules
            .iter()
            .position(|m| &m.identity == module)
            .ok_or_else(|| {
                Diagnostic::new(
                    "TypeError",
                    pos,
                    format!("unknown defining module for {name}"),
                )
            })?;
        let arguments = args
            .iter()
            .map(|t| self.expand_box_key(t, pos))
            .collect::<Result<_, _>>()?;
        match self.direct(owner, name).map(|p| p.0) {
            Some(Item::Struct(m, i)) => self
                .record_type(m, i, arguments, &mut vec![])
                .map(Ty::Struct),
            Some(Item::Enum(m, i)) => self.enum_type(m, i, arguments, &mut vec![]).map(Ty::Enum),
            _ => Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("unknown boxed type {name}"),
            )),
        }
    }

    pub fn enum_type(
        &self,
        owner: usize,
        index: usize,
        arguments: Vec<Ty>,
        active: &mut Vec<Item>,
    ) -> Result<EnumType, Diagnostic> {
        let module = &self.modules[owner];
        let e = &module.file.enums[index];
        if e.successor.is_some() {
            return Err(Diagnostic::new(
                "TypeError",
                e.pos,
                format!("{} requires a length index", e.name),
            ));
        }
        let key = Item::Enum(owner, index);
        if active.contains(&key) {
            return Err(Diagnostic::new(
                "TypeError",
                e.pos,
                format!("recursive enum {}", e.name),
            ));
        }
        if active.len() >= 128 {
            return Err(Diagnostic::new(
                "TypeError",
                e.pos,
                format!("enum nesting too deep: {}", e.name),
            ));
        }
        active.push(key);
        let bindings = e
            .parameters
            .iter()
            .map(|p| p.to_string())
            .zip(arguments.iter().cloned())
            .collect();
        let auto_box = self.is_std_enum(owner, index, "List");
        let variants = e
            .variants
            .iter()
            .map(|(name, types)| {
                let fields = types
                    .iter()
                    .enumerate()
                    .map(|(field, t)| {
                        if auto_box && field == 1 {
                            // Only the standard list gets an implicit box. Its
                            // public constructor and patterns still mention List<T>.
                            let key =
                                self.field_type(owner, t, &bindings, e.pos, None, (active, true))?;
                            return Ok(Ty::Struct(RecordType::boxed(&key)));
                        }
                        self.resolve_field_type(owner, t, &bindings, e.pos, None, active)
                    })
                    .collect::<Result<_, _>>()?;
                Ok(VariantLayout {
                    name: (*name).into(),
                    fields,
                })
            })
            .collect::<Result<_, Diagnostic>>()?;
        active.pop();
        Ok(EnumType(std::sync::Arc::new(EnumLayout {
            module: module.identity.clone(),
            name: e.name.into(),
            arguments,
            variants,
        })))
    }

    pub fn record_type(
        &self,
        owner: usize,
        index: usize,
        arguments: Vec<Ty>,
        active: &mut Vec<Item>,
    ) -> Result<RecordType, Diagnostic> {
        let key = (owner, index, arguments.clone());
        if let Some(record) = self.layouts.borrow().get(&key) {
            return Ok(record.clone());
        }
        let module = &self.modules[owner];
        let decl = &module.file.structs[index];
        if active.contains(&Item::Struct(owner, index)) {
            return Err(Diagnostic::new(
                "TypeError",
                decl.pos,
                format!("recursive struct {}", decl.name),
            )
            .in_file(&module.source));
        }
        if active.len() >= 128 {
            return Err(
                Diagnostic::new("TypeError", decl.pos, "struct nesting too deep")
                    .in_file(&module.source),
            );
        }
        active.push(Item::Struct(owner, index));
        let bindings = decl
            .parameters
            .iter()
            .map(|p| p.to_string())
            .zip(arguments.iter().cloned())
            .collect();
        let fields = decl
            .fields
            .iter()
            .map(|(name, ty, pos)| {
                Ok(Field {
                    name: name.clone(),
                    ty: self
                        .resolve_field_type(owner, ty, &bindings, *pos, None, active)
                        .map_err(|e| e.in_file(&module.source))?,
                })
            })
            .collect::<Result<Vec<_>, Diagnostic>>()?;
        active.pop();
        if matches!(
            decl.refinement,
            Some(parser::Refinement::Sorted { key: None, .. })
        ) && let Some(element) = fields[0].ty.vector_element()
            && !matches!(element, Ty::Infer(_) | Ty::I64 | Ty::U8)
        {
            return Err(Diagnostic::new(
                "RefinementError",
                decl.pos,
                format!("no verified TotalPreorder for {element:?}"),
            )
            .in_file(&module.source));
        }
        let record = RecordType(std::sync::Arc::new(Layout {
            module: module.identity.clone(),
            name: decl.name.into(),
            arguments,
            fields,
        }));
        self.layouts.borrow_mut().insert(key, record.clone());
        Ok(record)
    }
}
