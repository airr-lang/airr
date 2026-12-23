use super::{Diagnostic, Item, Position, Project, parser};
use crate::parser::{Function, Trait, TraitRef, TypeName};
use crate::value::{TraitInstance, Ty};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, serde::Serialize)]
pub struct TraitId {
    pub owner: usize,
    pub index: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum FunctionId {
    Free(usize, usize),
    Inherent(usize, usize, usize),
    Default(TraitId, usize),
    Override(usize, usize, usize),
}

pub struct Implementation {
    pub trait_id: TraitId,
    pub source: Option<(usize, usize)>,
    pub receiver: Ty,
    pub arguments: Vec<Ty>,
    pub types: HashMap<String, Ty>,
    pub methods: Vec<FunctionId>,
    pub bounds: HashMap<String, Vec<usize>>,
}

type RefineCallable<'a> =
    dyn FnMut(&str, &mut [Ty], &mut HashMap<String, Ty>) -> Result<(), Diagnostic> + 'a;

pub fn error_set(
    names: &[String],
    bindings: &HashMap<String, Ty>,
    pos: Position,
) -> Result<crate::value::ErrorSet, Diagnostic> {
    let mut kinds = Vec::new();
    for name in names {
        match bindings.get(name) {
            Some(Ty::Errors(set)) => kinds.extend(set.0.iter().cloned()),
            Some(_) => return Err(error(pos, format!("{name} is not an error set"))),
            None if name == "Never" => {}
            None if name.contains("::") => {
                return Err(error(
                    pos,
                    format!("unknown or ambiguous associated error set {name}"),
                ));
            }
            None => kinds.push(name.clone()),
        }
    }
    kinds.sort();
    kinds.dedup();
    Ok(crate::value::ErrorSet(kinds))
}

fn error(pos: Position, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new("TypeError", pos, message)
}

impl<'a> Project<'a> {
    pub fn trait_decl(&self, id: TraitId) -> &Trait<'a> {
        &self.modules[id.owner].file.traits[id.index]
    }

    // Closure types store nominal identities for their trait bounds.
    pub fn trait_instance(&self, index: usize) -> TraitInstance {
        let item = self.instance(index);
        TraitInstance {
            module: self.modules[item.trait_id.owner].identity.clone(),
            name: self.trait_decl(item.trait_id).name.into(),
            receiver: item.receiver.clone(),
            arguments: item.arguments.clone(),
        }
    }

    pub fn find_instance(
        &self,
        instance: &TraitInstance,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let id = self
            .modules
            .iter()
            .enumerate()
            .find(|(_, m)| m.identity == instance.module)
            .and_then(|(owner, m)| {
                m.file
                    .traits
                    .iter()
                    .position(|t| t.name == instance.name)
                    .map(|index| TraitId { owner, index })
            });
        let result = if let Some(id) = id {
            let mut arguments = std::borrow::Cow::Borrowed(instance.arguments.as_slice());
            if self.callable == Some(id)
                && let [input, output] = arguments.as_ref()
                && input.tuple_fields().is_none()
            {
                // Older saved closures recorded the bare unary input type.
                arguments = std::borrow::Cow::Owned(vec![
                    Ty::Struct(crate::value::RecordType::tuple(vec![input.clone()])),
                    output.clone(),
                ]);
            }
            self.candidates(id, &instance.receiver, Some(&arguments), pos)?
                .first()
                .copied()
        } else {
            None
        };
        result.ok_or_else(|| {
            error(
                pos,
                format!(
                    "missing impl of {} for {:?}",
                    instance.name, instance.receiver
                ),
            )
        })
    }

    pub fn function(&self, id: FunctionId) -> (usize, &Function<'a>) {
        match id {
            FunctionId::Free(owner, n) => (owner, &self.modules[owner].file.functions[n]),
            FunctionId::Inherent(owner, i, n) => {
                (owner, &self.modules[owner].file.inherent[i].methods[n])
            }
            FunctionId::Default(id, n) => (id.owner, &self.trait_decl(id).methods[n].function),
            FunctionId::Override(owner, i, n) => (
                owner,
                &self.modules[owner].file.implementations[i].methods[n],
            ),
        }
    }

    // Store the full parameter list in the impl key, including a one-element
    // list for the original Callable<T,U> spelling. This preserves arity even
    // while T is still a type variable in a generic impl.
    pub(super) fn explicit_trait_arguments<'b>(
        &self,
        id: TraitId,
        reference: &'b TraitRef,
    ) -> std::borrow::Cow<'b, [TypeName]> {
        if self.callable == Some(id)
            && let [input, output] = reference.arguments.as_slice()
            && !reference.call_signature
        {
            return std::borrow::Cow::Owned(vec![
                TypeName::Tuple(vec![input.clone()]),
                output.clone(),
            ]);
        }
        std::borrow::Cow::Borrowed(&reference.arguments)
    }

    pub(super) fn trait_arguments<'b>(
        &self,
        id: TraitId,
        reference: &'b TraitRef,
        receiver: &TypeName,
    ) -> std::borrow::Cow<'b, [TypeName]> {
        let mut args = self.explicit_trait_arguments(id, reference);
        let count = self.trait_decl(id).parameters.len();
        if args.len() < count {
            args.to_mut().resize(count, receiver.clone());
        }
        args
    }

    pub fn trait_id(
        &self,
        owner: usize,
        reference: &TraitRef,
        pos: Position,
    ) -> Result<TraitId, Diagnostic> {
        let Some(Item::Trait(id)) = self.resolve_item(owner, &reference.name, pos, None)? else {
            return Err(error(pos, format!("expected trait {}", reference.name)));
        };
        let tr = self.trait_decl(id);
        let count = tr.parameters.len();
        if reference.call_signature && self.callable != Some(id) {
            return Err(error(
                pos,
                "only std::ops::Callable accepts a call signature",
            ));
        }
        if !(tr.required_parameters..=count).contains(&reference.arguments.len()) {
            return Err(error(
                pos,
                format!("trait {} expects {count} type arguments", reference.name),
            ));
        }
        for (name, _) in &reference.equalities {
            if !tr
                .associated
                .iter()
                .any(|a| a.name == name && !tr.is_effect(a))
            {
                return Err(error(
                    pos,
                    format!("{} has no associated value type {name}", tr.name),
                ));
            }
        }
        Ok(id)
    }

    pub fn trait_bindings(&self, implementation: &Implementation) -> HashMap<String, Ty> {
        let mut bindings: HashMap<_, _> = implementation
            .types
            .iter()
            .filter(|(k, _)| *k == "Self" || k.starts_with("Self::"))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let tr = self.trait_decl(implementation.trait_id);
        bindings.extend(
            tr.parameters
                .iter()
                .zip(&implementation.arguments)
                .map(|(name, ty)| (name.to_string(), ty.clone())),
        );
        if self.callable == Some(implementation.trait_id)
            && let Some([one]) = implementation.arguments[0].tuple_fields()
        {
            // Unary implementations still receive their original argument.
            bindings.insert(tr.parameters[0].into(), one.clone());
        }
        bindings
    }

    // The impl has already been selected and its associated bounds checked.
    // Resolve the projection again with the verifier's symbolic arguments,
    // using the same scope and override rules as an executable call.
    pub(crate) fn implementation_item(
        &self,
        owner: usize,
        index: usize,
        types: HashMap<String, Ty>,
    ) -> Result<Option<Ty>, Diagnostic> {
        let imp = &self.modules[owner].file.implementations[index];
        let id = self.trait_id(owner, &imp.trait_name, imp.pos)?;
        if !self.trait_decl(id).has_single_item() {
            return Ok(None);
        }
        let mut item = self.implementation(owner, index, types, HashMap::new())?;
        Ok(item.types.remove("Self::Item"))
    }

    pub(super) fn implementation(
        &self,
        owner: usize,
        index: usize,
        mut types: HashMap<String, Ty>,
        bounds: HashMap<String, Vec<usize>>,
    ) -> Result<Implementation, Diagnostic> {
        let item = &self.modules[owner].file.implementations[index];
        let pos = item.pos;
        let trait_id = self.trait_id(owner, &item.trait_name, pos)?;
        let declaration = self.trait_decl(trait_id);
        let receiver = self.bound_type(owner, &item.receiver, &types, None, pos)?;
        let arguments = self
            .trait_arguments(trait_id, &item.trait_name, &item.receiver)
            .iter()
            .map(|t| self.bound_type(owner, t, &types, None, pos))
            .collect::<Result<Vec<_>, _>>()?;
        let local = |ty: &Ty| {
            let definition = match ty {
                Ty::Struct(s) => &s.0.module,
                Ty::Enum(e) => &e.0.module,
                _ => return false,
            };
            self.modules
                .iter()
                .enumerate()
                .any(|(i, m)| m.identity == *definition && self.package(i) == self.package(owner))
        };
        if self.package(trait_id.owner) != self.package(owner)
            && !local(&receiver)
            && !arguments.iter().any(local)
            && !(self.callable == Some(trait_id)
                && matches!(arguments[0].tuple_fields(), Some([one]) if local(one)))
        {
            return Err(error(
                pos,
                format!(
                    "impl of {} requires a local trait or type",
                    declaration.name
                ),
            ));
        }
        types.insert("Self".into(), receiver.clone());
        for (name, _) in &item.associated {
            if !declaration.associated.iter().any(|a| a.name == *name) {
                return Err(error(
                    pos,
                    format!("unknown associated type {name} in {}", declaration.name),
                ));
            }
        }
        let mut pending = Vec::new();
        for a in &declaration.associated {
            let (module, values, from_trait) = item
                .associated
                .iter()
                .find(|(n, _)| *n == a.name)
                .map(|(_, v)| (owner, v, false))
                .or_else(|| a.default.as_ref().map(|v| (trait_id.owner, v, true)))
                .ok_or_else(|| {
                    error(
                        pos,
                        format!(
                            "missing associated type {} in impl of {}",
                            a.name, declaration.name
                        ),
                    )
                })?;
            pending.push((a, module, values, from_trait));
        }
        while !pending.is_empty() {
            let before = pending.len();
            let mut deferred = Vec::new();
            for (a, module, values, from_trait) in pending {
                if values
                    .iter()
                    .any(|ty| ty.any_name(&|n| n.starts_with("Self::") && !types.contains_key(n)))
                {
                    deferred.push((a, module, values, from_trait));
                    continue;
                }
                let trait_scope;
                let scope = if from_trait {
                    trait_scope = types
                        .iter()
                        .filter(|(k, _)| *k == "Self" || k.starts_with("Self::"))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .chain(
                            declaration
                                .parameters
                                .iter()
                                .map(|p| p.to_string())
                                .zip(arguments.iter().cloned()),
                        )
                        .collect();
                    &trait_scope
                } else {
                    &types
                };
                let ty = if declaration.is_effect(a) {
                    let names = values
                        .iter()
                        .map(|v| match v {
                            TypeName::Named(n) => Ok(n.clone()),
                            _ => Err(error(pos, "expected an error set")),
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    if let [name] = names.as_slice()
                        && name != "Never"
                        && let (Some((_, ty)), _) =
                            self.raise_contract(module, &names, scope, pos)?
                    {
                        ty
                    } else {
                        Ty::Errors(error_set(&names, scope, pos)?)
                    }
                } else {
                    let [ty] = values.as_slice() else {
                        return Err(error(pos, format!("{} requires one value type", a.name)));
                    };
                    self.bound_type(module, ty, scope, None, pos)?
                };
                types.insert(format!("Self::{}", a.name), ty);
            }
            if deferred.len() == before {
                return Err(error(pos, "unknown or cyclic associated type in impl"));
            }
            pending = deferred;
        }
        for method in &item.methods {
            if let Some(name) = method.generics.iter().find(|p| item.generics.contains(p)) {
                return Err(error(
                    method.pos,
                    format!("duplicate type parameter {name}"),
                ));
            }
            if !declaration
                .methods
                .iter()
                .any(|m| m.function.name == method.name)
            {
                return Err(error(
                    method.pos,
                    format!("trait {} has no method {}", declaration.name, method.name),
                ));
            }
        }
        let mut methods = Vec::new();
        for (n, method) in declaration.methods.iter().enumerate() {
            let name = method.function.name;
            if let Some(overridden) = item.methods.iter().position(|m| m.name == name) {
                methods.push(FunctionId::Override(owner, index, overridden));
            } else if method.provided {
                methods.push(FunctionId::Default(trait_id, n));
            } else {
                return Err(error(
                    pos,
                    format!("missing method {name} in impl of {}", declaration.name),
                ));
            }
        }
        Ok(Implementation {
            trait_id,
            source: Some((owner, index)),
            receiver,
            arguments,
            types,
            bounds,
            methods,
        })
    }

    fn module_traits(&self, owner: usize, public_only: bool) -> impl Iterator<Item = TraitId> + '_ {
        let module = &self.modules[owner];
        module
            .file
            .traits
            .iter()
            .enumerate()
            .filter(move |(_, t)| !public_only || t.public)
            .map(move |(index, _)| TraitId { owner, index })
            .chain(module.exports.values().filter_map(|item| match item {
                Item::Trait(id) => Some(*id),
                _ => None,
            }))
    }

    pub fn visible_traits(
        &self,
        owner: usize,
        imports: Option<&[parser::Import<'a>]>,
    ) -> Vec<TraitId> {
        let file = &self.modules[owner].file;
        let mut traits: Vec<_> = self.module_traits(owner, imports.is_some()).collect();
        if let Some(prelude) = self.prelude() {
            traits.extend(self.module_traits(prelude, true));
        }
        for import in imports.unwrap_or(&file.imports) {
            if import.public {
                continue;
            }
            if import.alias == "*" {
                if let Ok(Item::Module(m)) = self.path(
                    owner,
                    &import.path[..import.path.len() - 1],
                    imports.is_some(),
                ) {
                    traits.extend(self.module_traits(m, true));
                }
            } else if let Ok(Item::Trait(id)) = self.path(owner, &import.path, imports.is_some()) {
                traits.push(id);
            }
        }
        traits
    }
}

#[derive(PartialEq, Eq, Hash)]
enum SignatureType {
    Concrete(Ty),
    Parameter(usize, String),
    Vector(Box<SignatureType>),
    Nominal(String, String, Vec<SignatureType>),
}

impl Project<'_> {
    fn signature_type(
        &self,
        owner: usize,
        ty: &TypeName,
        parameters: &[&str],
        types: &HashMap<String, Ty>,
        pos: Position,
    ) -> Result<SignatureType, Diagnostic> {
        let name = match ty {
            TypeName::SourcedRef { .. } => return Err(error(pos, "nested ref sources require a PhantomData function signature")),
            TypeName::Dyn { .. } => return Err(error(pos, "expected a concrete trait method type")),
            TypeName::Const(_) | TypeName::NatLiteral(_) => return Err(Diagnostic::new("TypeError", pos, "expected a type, received a const argument")),
            TypeName::Named(name) => name,
            TypeName::Tuple(items) => {
                let parts = items
                    .iter()
                    .map(|t| self.signature_type(owner, t, parameters, types, pos))
                    .collect::<Result<Vec<_>, _>>()?;
                return Ok(SignatureType::Nominal(
                    "<builtin>".into(),
                    "()".into(),
                    parts,
                ));
            }
            TypeName::Applied {
                constructor,
                arguments,
            } => {
                let mut args = arguments
                    .iter()
                    .map(|t| self.signature_type(owner, t, parameters, types, pos))
                    .collect::<Result<Vec<_>, _>>()?;
                return match self.type_item(owner, constructor, pos, None)? {
                    Some(Item::Type(crate::value::NativeType::Tensor(kind))) if args.len() == 1 => Ok(
                        SignatureType::Nominal("<builtin>".into(), kind.name().into(), args),
                    ),
                    Some(Item::Type(crate::value::NativeType::Boxed)) if args.len() == 1 => Ok(
                        SignatureType::Nominal("<builtin>".into(), "Box".into(), args),
                    ),
                    Some(Item::Type(crate::value::NativeType::Ref)) if args.len() == 1 => Ok(
                        SignatureType::Nominal("<builtin>".into(), "Ref".into(), args),
                    ),
                    Some(Item::Type(crate::value::NativeType::HashMap)) if args.len() == 2 => Ok(
                        SignatureType::Nominal("<builtin>".into(), "HashMap".into(), args),
                    ),
                    Some(Item::Type(crate::value::NativeType::HashSet)) if args.len() == 1 => Ok(
                        SignatureType::Nominal("<builtin>".into(), "HashSet".into(), args),
                    ),
                    Some(Item::Type(crate::value::NativeType::Vector)) if args.len() == 1 => {
                        Ok(SignatureType::Vector(Box::new(args.pop().unwrap())))
                    }
                    Some(Item::Struct(m, i))
                        if args.len() == self.modules[m].file.structs[i].parameters.len() =>
                    {
                        Ok(SignatureType::Nominal(
                            self.modules[m].identity.clone(),
                            self.modules[m].file.structs[i].name.into(),
                            args,
                        ))
                    }
                    Some(Item::Enum(m, i))
                        if args.len() == self.modules[m].file.enums[i].parameters.len() =>
                    {
                        Ok(SignatureType::Nominal(
                            self.modules[m].identity.clone(),
                            self.modules[m].file.enums[i].name.into(),
                            args,
                        ))
                    }
                    _ => Err(error(
                        pos,
                        format!("invalid type arguments for {constructor}"),
                    )),
                };
            }
        };
        let (base, projection) = name.split_once("::").unwrap_or((name, ""));
        if let Some(i) = parameters.iter().position(|&n| n == base) {
            return Ok(SignatureType::Parameter(i, projection.into()));
        }
        fn concrete(ty: Ty) -> SignatureType {
            match ty {
                Ty::Hash(t) => SignatureType::Nominal(
                    "<builtin>".into(),
                    t.name().into(),
                    t.0.into_iter().map(concrete).collect(),
                ),
                Ty::Vector(el) => SignatureType::Vector(Box::new(concrete(el.ty()))),
                Ty::InferredVector(i) => SignatureType::Vector(Box::new(concrete(Ty::Infer(i)))),
                Ty::Struct(s) => SignatureType::Nominal(
                    s.0.module.clone(),
                    s.0.name.clone(),
                    s.0.arguments.iter().cloned().map(concrete).collect(),
                ),
                Ty::Enum(e) => SignatureType::Nominal(
                    e.0.module.clone(),
                    e.0.name.clone(),
                    e.0.arguments.iter().cloned().map(concrete).collect(),
                ),
                ty => SignatureType::Concrete(ty),
            }
        }
        Ok(concrete(self.bound_type(owner, ty, types, None, pos)?))
    }

    pub(super) fn check_impl_signatures(
        &self,
        item: &Implementation,
        projections: HashMap<String, Ty>,
    ) -> Result<(), Diagnostic> {
        let declaration = self.trait_decl(item.trait_id);
        let mut trait_types = self.trait_bindings(item);
        trait_types.extend(projections.clone());
        let mut impl_types = item.types.clone();
        impl_types.extend(projections);
        for (method, &definition) in declaration.methods.iter().zip(&item.methods) {
            let (owner, actual) = self.function(definition);
            let expected = &method.function;
            let normalized = |owner, f: &Function<'_>, types: &HashMap<String, Ty>, effect_override: bool| {
                let mut params = f
                    .parameters
                    .iter()
                    .map(|p| p.ty.as_ref())
                    .chain([f.returns.as_ref()])
                    .map(|ty| {
                        ty.map(|t| self.signature_type(owner, t, &f.generics, types, f.pos))
                            .transpose()
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let (raised, mut diagnostics) = if let Some(names) = &f.raises {
                    let mut symbolic = types.clone();
                    for &p in &f.generics {
                        symbolic.insert(p.into(), Ty::Infer(symbolic.len()));
                    }
                    self.symbolic_bounds(owner, &f.bounds, &mut symbolic, &f.generics, f.pos)?;
                    self.raise_contract(owner, names, &symbolic, f.pos)?
                } else {
                    (None, crate::value::ErrorSet(vec![]))
                };
                if let Some((name, ty)) = &raised && effect_override && self.runtime_effect(ty) {
                    diagnostics.0.push((*name).into());
                } else if let Some((error_type, _)) = raised {
                    let Item::Enum(m, i) = self.std_item(&["result", "Result"], f.pos)? else {
                        return Err(Diagnostic::compiler("missing std::result::Result"));
                    };
                    let result = params.last_mut().unwrap();
                    let ok = result.take().unwrap_or(SignatureType::Concrete(Ty::Null));
                    let err = self.signature_type(
                        owner,
                        &TypeName::Named(error_type.into()),
                        &f.generics,
                        types,
                        f.pos,
                    )?;
                    *result = Some(SignatureType::Nominal(
                        self.modules[m].identity.clone(),
                        self.modules[m].file.enums[i].name.into(),
                        vec![ok, err],
                    ));
                }
                let mut bounds = HashSet::new();
                for (parameter, reference) in &f.bounds {
                    let id = self.trait_id(owner, reference, f.pos)?;
                    let arguments = self
                        .trait_arguments(id, reference, &TypeName::Named((*parameter).into()))
                        .iter()
                        .map(|t| self.signature_type(owner, t, &f.generics, types, f.pos))
                        .collect::<Result<Vec<_>, _>>()?;
                    let mut equalities = reference
                        .equalities
                        .iter()
                        .map(|(n, t)| {
                            Ok((
                                n.clone(),
                                self.signature_type(owner, t, &f.generics, types, f.pos)?,
                            ))
                        })
                        .collect::<Result<Vec<_>, Diagnostic>>()?;
                    equalities.sort_by(|(a, _), (b, _)| a.cmp(b));
                    bounds.insert((
                        f.generics.iter().position(|n| n == parameter),
                        id,
                        arguments,
                        equalities,
                    ));
                }
                Ok::<_, Diagnostic>(((params, bounds), diagnostics))
            };
            let (signature, allowed) = normalized(item.trait_id.owner, expected, &trait_types, false)?;
            if matches!(definition, FunctionId::Default(..)) {
                continue;
            }
            let (implementation, raised) =
                normalized(owner, actual, &impl_types, !allowed.0.is_empty())?;
            if expected.generics.len() != actual.generics.len()
                || !expected
                    .parameters
                    .iter()
                    .map(|p| (p.mutable, p.reference))
                    .eq(actual.parameters.iter().map(|p| (p.mutable, p.reference)))
                || expected.return_origins != actual.return_origins
                || expected
                    .parameters
                    .first()
                    .is_some_and(|p| p.name == "self")
                    != actual.parameters.first().is_some_and(|p| p.name == "self")
                || expected.infer_raises != actual.infer_raises
                || signature != implementation
            {
                return Err(error(
                    actual.pos,
                    format!(
                        "signature of {} does not match trait {}",
                        actual.name, declaration.name
                    ),
                ));
            }
            if expected.raises.is_none() || actual.raises.is_none() {
                continue;
            }
            if let Some(kind) = raised.0.iter().find(|e| !allowed.0.contains(e)) {
                return Err(Diagnostic::new(
                    "EffectError",
                    actual.pos,
                    format!(
                        "{} allows undeclared {kind} in trait {}",
                        actual.name, declaration.name
                    ),
                ));
            }
        }
        Ok(())
    }

    pub fn apply_bounds(
        &self,
        owner: usize,
        generics: &[&str],
        bounds: &[(&str, TraitRef)],
        bindings: &mut HashMap<String, Ty>,
        pos: Position,
        refine: &mut RefineCallable<'_>,
    ) -> Result<HashMap<String, Vec<usize>>, Diagnostic> {
        self.select_bounds(owner, generics, bounds, bindings, pos, Some(refine))?
            .ok_or_else(|| error(pos, "missing trait implementation"))
    }

    pub(super) fn select_bounds(
        &self,
        owner: usize,
        generics: &[&str],
        bounds: &[(&str, TraitRef)],
        bindings: &mut HashMap<String, Ty>,
        pos: Position,
        mut refine: Option<&mut RefineCallable<'_>>,
    ) -> Result<Option<HashMap<String, Vec<usize>>>, Diagnostic> {
        let mut selected: HashMap<_, Vec<_>> = generics
            .iter()
            .map(|&name| (name.to_owned(), Vec::new()))
            .collect();
        let mut pending = bounds.iter().collect::<Vec<_>>();
        let mut projections = HashMap::new();
        while !pending.is_empty() {
            let count = pending.len();
            let mut deferred = Vec::new();
            for clause in pending {
                let (parameter, reference) = clause;
                // A bound may use an associated type supplied by a later bound.
                if reference.arguments.iter().any(|arg| {
                    arg.any_name(&|name| {
                        name.split_once("::")
                            .is_some_and(|(base, _)| bindings.contains_key(base))
                            && !bindings.contains_key(name)
                    })
                }) {
                    deferred.push(clause);
                    continue;
                }
                let id = self.trait_id(owner, reference, pos)?;
                let mut arguments = self
                    .trait_arguments(id, reference, &TypeName::Named((*parameter).into()))
                    .iter()
                    .map(|t| self.bound_type(owner, t, bindings, None, pos))
                    .collect::<Result<Vec<_>, _>>()?;
                if self.callable == Some(id)
                    && let Some(refine) = &mut refine
                {
                    refine(parameter, &mut arguments, bindings)?;
                }
                let receiver = &bindings[*parameter];
                let Some(index) = self
                    .candidates(id, receiver, Some(&arguments), pos)?
                    .first()
                    .copied()
                else {
                    if refine.is_none() {
                        return Ok(None);
                    }
                    return Err(error(
                        pos,
                        format!("{receiver:?} does not implement {}", reference.name),
                    ));
                };
                let matches = selected
                    .get_mut(*parameter)
                    .expect("declared type parameter");
                if matches.contains(&index) {
                    continue;
                }
                matches.push(index);
                let facts = self.associated_types(&self.instance(index), parameter, pos)?;
                for (key, ty) in facts.types {
                    if projections.insert(key.clone(), index).is_none() {
                        bindings.insert(key, ty);
                    } else {
                        bindings.remove(&key);
                    }
                }
                selected.extend(facts.bounds);
            }
            if deferred.len() == count {
                return Err(error(
                    pos,
                    "ambiguous or cyclic associated type in trait bounds",
                ));
            }
            pending = deferred;
        }
        // A right-hand side can depend on a different parameter's projection.
        // Check the equalities once every bound has contributed its evidence.
        for (parameter, reference) in bounds.iter().filter(|(_, r)| !r.equalities.is_empty()) {
            let id = self.trait_id(owner, reference, pos)?;
            let arguments = self
                .trait_arguments(id, reference, &TypeName::Named((*parameter).into()))
                .iter()
                .map(|t| self.bound_type(owner, t, bindings, None, pos))
                .collect::<Result<Vec<_>, _>>()?;
            let item = selected[*parameter]
                .iter()
                .map(|&i| self.instance(i))
                .find(|i| i.trait_id == id && i.arguments == arguments)
                .expect("selected bound");
            for (name, ty) in &reference.equalities {
                let expected = self.bound_type(owner, ty, bindings, None, pos)?;
                let actual = &item.types[&format!("Self::{name}")];
                if *actual != expected {
                    if refine.is_none() {
                        return Ok(None);
                    }
                    return Err(error(
                        pos,
                        format!("{parameter}::{name} expects {expected:?}, received {actual:?}"),
                    ));
                }
            }
        }
        Ok(Some(selected))
    }
}
