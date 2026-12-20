use super::{Compiler, Diagnostic, Instruction, Locals, Operator, Position, Ty};
use crate::{
    parser::TypeName,
    rust_crates::RustType,
    value::native_type_argument,
};
#[cfg(feature = "compiler")]
use crate::{rust_crates::{RustFunction, Signature}, value::Element};
#[cfg(feature = "compiler")]
use std::hash::{DefaultHasher, Hash, Hasher};
use std::rc::Rc;

#[cfg(feature = "compiler")]
fn boundary(compiler: &Compiler<'_, '_>, ty: &Ty, input: bool, pos: Position) -> Option<RustType> {
    Some(match ty {
        Ty::I64 | Ty::Usize | Ty::U8 | Ty::F64 | Ty::Bool | Ty::Char | Ty::Null => {
            RustType::Scalar(ty.clone())
        }
        Ty::String if input => RustType::Str,
        Ty::RustObject(kind) if kind.is_python_adapter() => {
            let owner = RustType::Object(*kind);
            if input { RustType::Shared(Box::new(owner)) } else { owner }
        }
        Ty::Vector(Element::String) if input => RustType::StringSlice,
        Ty::Vector(Element::Struct(record)) if input && record.is_tuple()
            && record.0.fields.iter().all(|f| f.ty == Ty::String) => {
            RustType::Slice(Box::new(boundary(compiler, &Ty::Struct(record.clone()), false, pos)?))
        }
        Ty::Vector(element @ (Element::U8 | Element::I64 | Element::F64
            | Element::Bool | Element::Char | Element::Usize)) if input => {
            RustType::Slice(Box::new(RustType::Scalar(element.ty())))
        }
        Ty::Vector(element) if !input => {
            let item = boundary(compiler, &element.ty(), false, pos)?;
            RustType::Collection(crate::rust_crates::Container::Vec, vec![item])
        }
        Ty::String => RustType::String,
        Ty::Struct(t) if t.is_tuple() && t.0.fields.is_empty() => RustType::Scalar(ty.clone()),
        Ty::Struct(t) if t.is_tuple() && !input => RustType::Tuple(
            t.0.fields
                .iter()
                .map(|f| boundary(compiler, &f.ty, false, pos))
                .collect::<Option<_>>()?,
        ),
        Ty::Enum(e) if !input && e.0.name == "Option" => {
            let item = e.0.arguments.first()?;
            if compiler.option_of(item.clone(), pos).ok()? != *e {
                return None;
            }
            RustType::Option(Box::new(boundary(compiler, item, false, pos)?))
        }
        Ty::Enum(e) if !input && compiler.is_std_result(ty, pos) => RustType::Result(
            Box::new(boundary(compiler, &e.0.arguments[0], false, pos)?),
            Box::new(boundary(compiler, &e.0.arguments[1], false, pos)?),
        ),
        _ => return None,
    })
}

impl Compiler<'_, '_> {
    pub(super) fn rust_call(
        &mut self,
        module: usize,
        index: usize,
        call: super::Call<'_>,
        ids: &[usize],
        names: &mut Locals,
        awaited: bool,
        expected: Option<&TypeName>,
    ) -> Result<usize, Diagnostic> {
        let project = self.project;
        let mut function = project.rust.function(index);
        let pos = call.pos;
        if function.constant {
            if let Err(why) = &function.signature {
                return Err(Diagnostic::new(
                    "AbiError",
                    pos,
                    format!("{} requires a Rust adapter: {why}", function.display),
                ));
            }
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("{} is a constant", function.display),
            ));
        }
        if function.path == "::std::sync::Mutex::lock" {
            call.check_read_arguments()?;
            if !call.types.is_empty() {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "lock infers the payload type",
                ));
            }
            let receiver =
                super::bind_arguments(call.name, &["self"], call.arguments, ids, pos)?[0];
            let item = match &self.steps[receiver].ty {
                Ty::Struct(s) => s.mutex_item().cloned(),
                _ => None,
            }
            .ok_or_else(|| Diagnostic::new("TypeError", pos, "lock requires a mutex"))?;
            return self.mutex_lock(
                module,
                receiver,
                call.places.first().and_then(Option::as_ref),
                item,
                names,
                pos,
            );
        }
        if let Some(op) = function.thread {
            return self.native_thread(module, call, ids, function, op);
        }
        if let Some(mapping) = function.mapping {
            return self.native_map(module, call, ids, function, mapping, names);
        }
        if let Some(cb) = function
            .signature
            .as_ref()
            .ok()
            .and_then(|s| s.callable.clone())
        {
            return self.native_callable(module, call, ids, function, cb, names);
        }
        let signature = function.signature.as_ref().map_err(|why| {
            Diagnostic::new(
                "AbiError",
                pos,
                format!("cannot call {} directly: {why}", function.display),
            )
        })?;
        if !signature.has_writebacks() {
            call.check_read_arguments()?;
        }
        let params: Vec<_> = signature
            .inputs
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        let mut ids = super::bind_arguments(call.name, &params, call.arguments, ids, pos)?;
        let mut borrowed_key = None;
        if let [receiver, key, ..] = &mut ids[..]
            && let Ty::Hash(table) = self.steps[*receiver].ty.clone()
            && let Some(query) = signature.hash_query()
        {
            project.check_hash_key(&table, pos)?;
            let temporary = self.argument_locations(call, &params)?[1].is_none();
            *key = self.hash_operand(module, *receiver, *key, query, temporary, pos)?;
            if query && self.borrowed_hash_query(&table, &self.steps[*key].ty, pos)? {
                borrowed_key = Some(table.key().clone());
            }
        }
        let mut actual = ids
            .iter()
            .map(|&id| self.steps[id].ty.clone())
            .collect::<Vec<_>>();
        if let Some(key) = &borrowed_key {
            actual[1] = key.clone();
        }
        if let Some(concrete) = signature.bind_text(&actual) {
            Rc::make_mut(&mut function).signature = Ok(concrete);
        }
        let signature = function.signature.as_ref().expect("checked Rust signature");
        if !signature.const_usizes.is_empty() {
            let count = signature.const_usizes.len();
            let mut inferred = vec![None; count];
            if call.types.is_empty() {
                for ((_, ty), actual) in signature.inputs.iter().zip(&actual) {
                    if let RustType::Array(_, crate::rust_crates::ArrayLength::Parameter(slot)) = ty
                        && let Some((_, n)) = actual.array_parts()
                        && let Some(old) = inferred[*slot].replace(n)
                        && old != n
                    {
                        return Err(Diagnostic::new(
                            "ShapeError",
                            pos,
                            format!(
                                "conflicting lengths for {}: {old} and {n}",
                                signature.const_usizes[*slot]
                            ),
                        ));
                    }
                }
            }
            if call.types.len() != count && inferred.iter().any(Option::is_none) {
                return Err(Diagnostic::new(
                    "TypeError", pos,
                    format!("{} requires {count} explicit usize const arguments", function.display),
                ));
            }
            let mut values = inferred.into_iter().flatten().collect::<Vec<_>>();
            for (arg, name) in call.types.iter().zip(&signature.const_usizes) {
                let value = match arg {
                    TypeName::Const(crate::parser::ConstLiteral::Integer(n)) => usize::try_from(*n).ok(),
                    TypeName::Named(n) => match names.const_args.get(n) {
                        Some(crate::value::Value::Usize(v)) => Some(*v),
                        _ => None,
                    },
                    _ => None,
                };
                values.push(value.ok_or_else(|| Diagnostic::new(
                        "TypeError", pos, format!("expected a usize const argument for {name}"),
                ))?);
            }
            let args = values.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
            let concrete = signature.bind_consts(&values);
            let f = Rc::make_mut(&mut function);
            f.path.push_str(&format!("::<{args}>"));
            f.signature = Ok(concrete);
        } else if signature.explicit_type {
            let [arg] = call.types else {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "{} requires one explicit Rust type argument",
                        function.display
                    ),
                ));
            };
            let ty = project.bound_type(module, arg, &self.type_arguments, self.imports(), pos)?;
            let rust = native_type_argument(&ty).ok_or_else(|| {
                Diagnostic::new(
                    "AbiError",
                    pos,
                    format!("no native Rust representation for {ty:?}"),
                )
            })?;
            let concrete = signature.bind(&ty);
            let f = Rc::make_mut(&mut function);
            f.path.push_str(&format!("::<{rust}>"));
            f.signature = Ok(concrete);
        } else if signature.slots != 0 {
            let explicit = call
                .types
                .iter()
                .map(|p| project.bound_type(module, p, &self.type_arguments, self.imports(), pos))
                .collect::<Result<Vec<_>, _>>()?;
            let expected = expected
                .map(|p| project.bound_type(module, p, &self.type_arguments, self.imports(), pos))
                .transpose()?;
            let collect = signature.collects_vec();
            let infer = if collect { &[][..] } else { &explicit };
            let concrete = signature
                .instantiate(&actual, infer, expected.as_ref())
                .map_err(|why| {
                    Diagnostic::new("AbiError", pos, format!("{}: {why}", function.display))
                })?;
            if collect {
                let output = concrete.output.airr(project, pos)?;
                if !matches!(&output,Ty::Vector(e) if !e.is_aggregate())
                    || !explicit.is_empty() && explicit != [output.clone()]
                {
                    return Err(Diagnostic::new(
                        "AbiError",
                        pos,
                        format!(
                            "native collection requires a compatible Vec target, inferred {output:?}"
                        ),
                    ));
                }
            }
            let f = Rc::make_mut(&mut function);
            if let Some(r) = concrete.receivers.as_ref().and_then(|v| v.first()) {
                let native = native_type_argument(&r.ty).ok_or_else(|| {
                    Diagnostic::new(
                        "AbiError",
                        pos,
                        format!("unsupported native trait receiver {:?}", r.ty),
                    )
                })?;
                let (trait_path, method) = f.path.rsplit_once("::").unwrap();
                f.path = format!("<{native} as {trait_path}>::{method}");
                if collect {
                    f.path.push_str("::<Vec<_>>");
                }
            }
            f.signature = Ok(concrete);
        } else if let Some((arg, option, ordered)) = signature.parameter() {
            let item = match call.types {
                [param] => {
                    project.bound_type(module, param, &self.type_arguments, self.imports(), pos)?
                }
                [] if !option => self.steps[ids[arg]].ty.clone(),
                [] => match &self.steps[ids[arg]].ty {
                    Ty::Enum(e) if e.0.arguments.len() == 1 => e.0.arguments[0].clone(),
                    ty => {
                        return Err(Diagnostic::new(
                            "TypeError",
                            pos,
                            format!("{} expects Option<T>, got {ty:?}", call.name),
                        ));
                    }
                },
                _ => {
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!("{} expects one type parameter", call.name),
                    ));
                }
            };
            if ordered
                && !matches!(
                    item,
                    Ty::I64 | Ty::Usize | Ty::U8 | Ty::Char | Ty::String | Ty::Bool
                )
                && !matches!(item, Ty::RustNumber(n) if n != crate::value::RustNumber::F32)
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    format!(
                        "{} requires a Rust Ord argument, got {item:?}",
                        function.display
                    ),
                ));
            }
            let slot = matches!(
                function.path.as_str(),
                "::std::mem::drop" | "::std::mem::swap" | "::std::mem::replace"
            )
            .then(|| RustType::owned_slot(&item))
            .flatten();
            if slot.is_none() && signature.has_writebacks() && !RustType::plain_native_data(&item) {
                return Err(Diagnostic::new(
                    "AbiError",
                    pos,
                    format!("unsupported writable Rust type {item:?}"),
                ));
            }
            if slot.is_none()
                && item.owns_resources()
                && !signature
                    .inputs
                    .iter()
                    .all(|(_, t)| matches!(t, RustType::Shared(_)))
            {
                return Err(Diagnostic::new(
                    "AbiError",
                    pos,
                    format!(
                        "{} requires a Rust adapter to transfer an owned resource",
                        function.display
                    ),
                ));
            }
            let concrete = match slot {
                Some(t) => signature.bind_native(&t),
                None => signature.bind(&item),
            };
            Rc::make_mut(&mut function).signature = Ok(concrete);
        } else if !call.types.is_empty() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("{} has no type parameters", call.name),
            ));
        }
        if !awaited
            && function.signature.as_ref().is_ok_and(|s| {
                s.is_async && s.inputs.iter().any(|(_, t)| matches!(t, RustType::Str))
            })
        {
            Rc::make_mut(&mut function).retain_str_inputs = true;
        }
        let signature = function.signature.as_ref().expect("checked Rust signature");
        let labels: Vec<_> = signature.inputs.iter().map(|(n, _)| n.as_str()).collect();
        for (index, ((param, ty), &input)) in signature.inputs.iter().zip(&ids).enumerate() {
            if index == 1 && borrowed_key.is_some() {
                continue;
            }
            if self.steps[input].borrowed_slice {
                let inner = match ty {
                    RustType::Mutable(inner) => inner.as_ref(),
                    ty => ty,
                };
                if !matches!(inner, RustType::Slice(_) | RustType::StringSlice) {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        format!(
                            "{param}: a slice cannot supply a Vec or &Vec. Use a &[T] interface or copy the range with .to_vec()"
                        ),
                    ));
                }
            }
            if matches!(ty, RustType::StaticStr) {
                if !self.steps[input].static_text {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        format!("{param} requires &'static str. Pass a string literal or a static borrow"),
                    ));
                }
                self.static_borrows.push((input, module, pos));
            }
            if matches!(ty, RustType::OsView(_)) && self.steps[input].ty == Ty::String {
                continue;
            }
            if let RustType::DynTrait(kind) | RustType::MutDynTrait(kind) = ty {
                let argument = &self.steps[input].ty;
                if !kind.accepts(argument) {
                    let access = if matches!(ty, RustType::MutDynTrait(_)) {
                        "&mut "
                    } else {
                        "&"
                    };
                    return Err(Diagnostic::new(
                        "TypeError",
                        pos,
                        format!(
                            "{param}: cannot coerce {argument:?} to {access}dyn {}",
                            kind.path()
                        ),
                    ));
                }
                continue;
            }
            if matches!(
                ty,
                RustType::Object(_)
                    | RustType::Opaque(_)
                    | RustType::Generic(..)
                    | RustType::Tuple(_)
                    | RustType::Option(_)
                    | RustType::Result(..)
                    | RustType::Collection(..)
            ) {
                self.require_owner(input, pos, module);
            }
            if let RustType::Array(item, length) = ty
                && let Some((_, n)) = self.steps[input].ty.array_parts()
            {
                let expected = length
                    .fixed()
                    .ok_or_else(|| Diagnostic::compiler("unresolved Rust array length"))?;
                if n != expected {
                    return Err(Diagnostic::new(
                        "ShapeError",
                        pos,
                        format!("{param} requires {expected} elements, received {n}"),
                    ));
                }
                let record = crate::value::RecordType::array(item.airr(project, pos)?, n)
                    .map_err(|why| Diagnostic::new("CompileError", pos, why))?;
                self.require_type(Some(Ty::Struct(record)), input, pos, param)?;
                continue;
            }
            if matches!(ty, RustType::Array(item,_) | RustType::Slice(item) if matches!(item.as_ref(), RustType::Scalar(Ty::U8)))
                && self.steps[input].ty == Ty::ByteView
            {
                continue;
            }
            if matches!(ty, RustType::Scalar(Ty::Usize))
                && matches!(self.steps[input].instruction, Instruction::Literal(crate::value::Value::I64(n)) if usize::try_from(n).is_ok())
            {
                continue;
            }
            if matches!(
                ty,
                RustType::Scalar(Ty::RustNumber(crate::value::RustNumber::F32))
            ) && matches!(self.steps[input].instruction, Instruction::Literal(crate::value::Value::F64(bits)) if (f64::from_bits(bits) as f32).is_finite())
            {
                continue;
            }
            if let RustType::Scalar(Ty::RustNumber(n)) = ty
                && let Instruction::Literal(crate::value::Value::I64(v)) =
                    self.steps[input].instruction
                && n.accepts_integer(v)
            {
                continue;
            }
            self.require_type(Some(ty.airr(project, pos)?), input, pos, param)?;
        }
        if function.borrows_receiver() {
            let locations = self.argument_locations(call, &labels)?;
            let source = ids[0];
            let input = locations[0].as_ref();
            if input.is_none() && !self.steps[source].static_text {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    "bind the borrowed receiver to a name or use an explicit Rust adapter",
                ));
            }
            let result = self.push(module, Instruction::RustCall(function, ids), pos)?;
            self.track_native_loans(module, result, &[(source, input, true)], names, pos)?;
            return Ok(result);
        }
        // Vec::as_slice is the full range of the input, with shared access.
        // Record its bounds once so later reads use the current storage.
        if function.path.ends_with("::Vec::as_slice")
            && function.path.starts_with("::std::")
            && let [vector] = ids[..]
            && matches!(self.steps[vector].ty, Ty::Vector(_))
        {
            let lo = self.push(
                module,
                Instruction::Literal(crate::value::Value::I64(0)),
                pos,
            )?;
            let hi = self.push(
                module,
                Instruction::Apply(Operator::Length, vec![vector]),
                pos,
            )?;
            let slice = self.push(
                module,
                Instruction::Apply(Operator::Slice, vec![vector, lo, hi]),
                pos,
            )?;
            if let Some(input) = call.places.first().and_then(Option::as_ref) {
                let mut place = input.place.clone();
                for path in &mut place.paths {
                    path.readonly = true;
                    self.project_region(module, path, lo, Some(hi), vector, pos)?;
                }
                self.returned_references.insert(slice, place);
            }
            return Ok(slice);
        }
        if signature.has_writebacks() {
            let parameters = signature
                .inputs
                .iter()
                .map(|(name, ty)| crate::parser::Parameter {
                    name: if name == "_" { "argument" } else { name },
                    ty: None,
                    mutable: ty.writable(),
                    reference: false,
                    default: None,
                })
                .collect::<Vec<_>>();
            let writes = self.mutable_arguments(module, call, &labels, &parameters, &ids, names)?;
            for (_, place, _) in &writes {
                self.scope_access(place, true, names, pos)?;
            }
            let reborrow = signature.returns_receiver.then(|| writes[0].1.clone());
            let value = self.push(module, Instruction::RustCall(function, ids), pos)?;
            let result =
                self.rust_writebacks(module, value, writes.iter().map(|(_, p, _)| p), names, pos)?;
            if let Some(place) = reborrow {
                let owner = self.read_reference(module, &place, names, pos)?;
                let root = place.paths[0].root.clone();
                let borrowed = self.reference_result(module, owner, place, pos)?;
                self.borrow_owner_input(borrowed, &root);
                return Ok(borrowed);
            }
            return Ok(result);
        }
        let mut sources = Vec::new();
        if let RustType::BorrowedStr(origins) = &signature.output {
            let mut locations = self.argument_locations(call, &labels)?;
            let mut temporary = false;
            for &index in origins {
                let Some(input) = locations[index].take() else {
                    temporary = true;
                    continue;
                };
                if !self.current_argument(&input, names) {
                    return Err(Diagnostic::new(
                        "BorrowError",
                        pos,
                        "borrowed string source changed during argument evaluation",
                    ));
                }
                self.validate_place(module, &input.place, names, pos)?;
                sources.push((input.place, ids[index]));
            }
            if temporary {
                sources.clear();
            }
        }
        let is_static = matches!(signature.output, RustType::StaticStr);
        let retained = match &signature.output {
            RustType::StrRecord(_, origins) => Some(origins.clone()),
            _ if function.retain_str_inputs => Some(
                signature
                    .inputs
                    .iter()
                    .enumerate()
                    .filter_map(|(i, (_, t))| matches!(t, RustType::Str).then_some(i))
                    .collect(),
            ),
            _ => None,
        };
        if let Some(origins) = retained {
            let locations = self.argument_locations(call, &labels)?;
            let sources = origins
                .iter()
                .map(|&i| {
                    (
                        ids[i],
                        locations[i].as_ref(),
                        signature.borrowed_carriers.contains(&i),
                    )
                })
                .collect::<Vec<_>>();
            let value = self.push(module, Instruction::RustCall(function.clone(), ids), pos)?;
            self.track_native_loans(module, value, &sources, names, pos)?;
            return Ok(value);
        }
        let value = self.push(module, Instruction::RustCall(function, ids), pos)?;
        if is_static {
            return Ok(self.static_reference(value, names));
        }
        let mut result: Option<super::LocalReference> = None;
        for (mut place, input) in sources {
            let single = place.paths.len() == 1;
            for path in &mut place.paths {
                let source = if single {
                    input
                } else {
                    self.storage_witness(module, names.values[&path.root], &path.path, pos)?
                };
                path.path
                    .push(super::references::Projection::BorrowedStr { source, value });
            }
            // All paths read the same native result. Other candidates guard its lifetime.
            if let Some(result) = &mut result {
                result.guards.extend(place.paths);
                result.guards.extend(place.guards);
            } else {
                result = Some(place);
            }
        }
        if let Some(place) = result {
            self.returned_references.insert(value, place);
        }
        Ok(value)
    }

    #[cfg(feature = "compiler")]
    pub(super) fn rust_block(
        &mut self,
        module: usize,
        body: &str,
        start: Position,
        inputs: Option<&[(&str, bool)]>,
        output: Option<&TypeName>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let mut operands = crate::parser::rust_operands(inputs, body);
        if inputs.is_none() {
            operands
                .retain(|(n, _)| names.values.contains_key(*n) || names.aliases.contains_key(*n));
        }
        let ty = match output {
            Some(ty) => {
                self.project
                    .bound_type(module, ty, &self.type_arguments, self.imports(), pos)?
            }
            None => Ty::Null,
        };
        let unsupported = |ty: &Ty| {
            Diagnostic::new(
                "TypeError",
                pos,
                format!("unsupported inline Rust boundary type {ty:?}"),
            )
        };
        let result = boundary(self, &ty, false, pos).ok_or_else(|| unsupported(&ty))?;
        let mut args = Vec::new();
        let mut params = Vec::new();
        let mut writes = Vec::new();
        let mut bind = String::new();
        let mut places = Vec::new();
        for (name, writable) in operands {
            let id = self
                .local_value(module, name, names, pos)?
                .ok_or_else(|| Diagnostic::new("NameError", pos, name))?;
            let ty = &self.steps[id].ty;
            let input = boundary(self, ty, true, pos).ok_or_else(|| unsupported(ty))?;
            let place = names.location(name).expect("local Rust operand");
            if places
                .iter()
                .any(|(other, write)| (writable || *write) && self.locations_overlap(&place, other))
            {
                return Err(Diagnostic::new(
                    "BorrowError",
                    pos,
                    format!("overlapping inline Rust operands at {name}"),
                ));
            }
            places.push((place.clone(), writable));
            if writable {
                if !matches!(input, RustType::Scalar(_)) {
                    return Err(unsupported(ty));
                }
                self.check_place_writable(&place, pos)?;
                writes.push((name, input.clone(), place.clone()));
                bind.push_str(&format!("let mut r#{name} = r#{name};\n"));
            }
            self.scope_access(&place, writable, names, pos)?;
            params.push((name.into(), input));
            args.push(id);
        }
        let mut imports = String::new();
        let mut libraries: Vec<_> = self.project.modules[module].libraries.iter().collect();
        libraries.sort_by_key(|(alias, _)| *alias);
        for (alias, item) in libraries {
            if let crate::modules::Item::RustCrate(id) = item {
                let path = if let Some(dep) = self.project.rust.dependency_alias(*id) {
                    if dep == alias {
                        continue;
                    }
                    format!("::{dep}")
                } else {
                    "crate".to_owned()
                };
                imports.push_str(&format!(
                    "#[allow(unused_imports)] use {path} as r#{alias};\n"
                ));
            }
        }
        for name in crate::parser::qualified_names(body) {
            if !self.project.modules[module].libraries.contains_key(name)
                && let Some(item) = self.project.rust.local_item(name)
                && self.project.rust.module(item).is_some()
            {
                imports.push_str(&format!("#[allow(unused_imports)] use crate::r#{name};\n"));
            }
        }
        let mut block = imports;
        if !writes.is_empty() {
            block.push_str(&bind);
            block.push_str("((|| {\n");
        }
        block.push_str("// SAFETY: the author marks this Rust block unsafe in the AirR source.\n#[allow(unused_unsafe)]\nunsafe {");
        let at = block.len();
        block.push_str(body);
        let body_span = Some((start, at..block.len()));
        block.push('}');
        let (output, body) = if writes.is_empty() {
            (result, block)
        } else {
            let fields = std::iter::once(result)
                .chain(writes.iter().map(|(_, t, _)| t.clone()))
                .collect();
            let changed = writes
                .iter()
                .map(|(n, _, _)| format!("r#{n}"))
                .collect::<Vec<_>>()
                .join(", ");
            (
                RustType::Tuple(fields),
                format!("{block}\n}})(), {changed})"),
            )
        };
        let mut hash = DefaultHasher::new();
        (module, pos.line, pos.column, &body).hash(&mut hash);
        for id in &args {
            self.steps[*id].ty.hash(&mut hash);
        }
        ty.hash(&mut hash);
        let name = format!("__airr_rust_{:016x}", hash.finish());
        let function = RustFunction {
            constant: false,
            mapping: None,
            thread: None,
            callback: None,
            constructor: false,
            retain_str_inputs: false,
            display: format!("unsafe rust at {}:{}", pos.line, pos.column),
            path: if self.project.rust.building_directory() {
                name.clone()
            } else {
                format!("crate::{name}")
            },
            name,
            body: Some(body),
            body_span,
            signature: Ok(Signature::concrete(params, output)),
            effects: Default::default(),
        };
        let value = self.push(module, Instruction::RustCall(Rc::new(function), args), pos)?;
        self.source_site(module, pos, value, None);
        if writes.is_empty() {
            return Ok(value);
        }
        self.rust_writebacks(module, value, writes.iter().map(|(_, _, p)| p), names, pos)
    }

    pub(super) fn rust_writebacks<'r>(
        &mut self,
        module: usize,
        value: usize,
        places: impl Iterator<Item = &'r super::LocalReference>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        for (i, place) in places.enumerate() {
            // Unique native objects were mutated through their existing owner
            // slot. Replacing that slot here would drop the live object.
            if let Instruction::RustCall(f, _) = &self.steps[value].instruction
                && let Ok(sig) = &f.signature
                && let Some((_, input)) = sig.inputs.iter().filter(|(_, t)| t.writable()).nth(i)
                && input.mutates_owner_slot()
            {
                continue;
            }
            let field = self.push(
                module,
                Instruction::Apply(Operator::Field((i + 1).to_string()), vec![value]),
                pos,
            )?;
            if self.steps[field].ty.owns_resources() {
                self.own_capture(field);
            }
            self.write_reference(module, place, field, names, pos)?;
        }
        let result = self.push(
            module,
            Instruction::Apply(Operator::Field("0".into()), vec![value]),
            pos,
        )?;
        if self.steps[result].ty.owns_resources() {
            self.own_capture(result);
        }
        Ok(result)
    }
}
