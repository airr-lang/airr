use super::{
    Function, Grammar, Kind, ParseError, Trait, TraitImpl, TraitMethod, TraitRef,
    items::SignatureKind,
};
use std::collections::HashSet;

impl<'a> Grammar<'_, 'a> {
    // proof impl<A: BEq> BEq for List<A> { beq = List::beq(A::beq) }
    pub(super) fn proof_impl(&mut self) -> Result<super::ProofImpl<'a>, ParseError> {
        let pos = self.current().pos;
        let mut parameters = Vec::new();
        let mut extra = None;
        if self.eat("<") {
            loop {
                self.newlines();
                let name = self.identifier()?.text;
                if parameters.iter().any(|(param, _)| *param == name) {
                    return Err(self.error("duplicate proof impl parameter"));
                }
                self.require(":", "expected a prerequisite trait")?;
                let class = self.path(false)?.join("::");
                parameters.push((name, class));
                if self.eat("+") {
                    if parameters.len() != 1 {
                        return Err(self.error("two bounds require a single type parameter"));
                    }
                    extra = Some(self.path(false)?.join("::"));
                    break;
                }
                if !self.eat(",") {
                    break;
                }
                if parameters.len() == 2 {
                    return Err(self.error("expected at most two proof impl parameters"));
                }
            }
            self.require(">", "expected '>' after prerequisite")?;
        }
        let class = self.path(false)?.join("::");
        self.require("for", "expected 'for' before the instance type")?;
        let carrier = if extra.is_some() {
            let name = parameters[0].0;
            self.require(name, "expected the shared type parameter")?;
            name
        } else if let [(left, _), (right, _)] = &parameters[..] {
            self.require("(", "expected a pair of the declared type parameters")?;
            self.require(left, "expected the first type parameter")?;
            self.require(",", "expected ',' in the pair type")?;
            self.require(right, "expected the second type parameter")?;
            self.require(")", "expected ')' after the pair type")?;
            "Prod"
        } else {
            let carrier = self.identifier()?.text;
            if let [(name, _)] = &parameters[..]
                && carrier != *name
            {
                self.require("<", "expected a container applied to the type parameter")?;
                self.require(name, "expected the declared type parameter")?;
                self.require(">", "expected '>' after element type")?;
            }
            carrier
        };
        self.newlines();
        self.require("{", "expected a method assignment")?;
        self.newlines();
        let method = self.identifier()?.text;
        self.require("=", "expected '=' before the operation")?;
        let operation = self.path(false)?.join("::");
        let mut inputs = Vec::new();
        if self.eat("(") {
            if parameters.is_empty() {
                return Err(self.error("expected an operation without prerequisites"));
            }
            for (i, (name, _)) in parameters.iter().enumerate() {
                if i > 0 {
                    self.require(",", "expected another prerequisite method")?;
                }
                self.require(name, "expected the prerequisite type parameter")?;
                self.require("::", "expected a prerequisite method")?;
                inputs.push(self.identifier()?.text);
            }
            self.require(")", "expected ')' after the prerequisite method")?;
        }
        let mut fields = Vec::new();
        while self.eat(",") {
            self.newlines();
            if self.current().text == "}" {
                break;
            }
            let field = self.identifier()?.text;
            self.require("=", "expected '=' before a method or law proof")?;
            fields.push((field, self.path(false)?.join("::")));
        }
        self.newlines();
        let companion = extra.map(|bound| super::ProofCompanion {
            bound,
            assignment: (!fields.is_empty()).then(|| fields.remove(0)),
        });
        self.require("}", "expected '}' after proof impl assignments")?;
        Ok(super::ProofImpl {
            pos,
            class,
            parameters,
            carrier,
            method,
            operation,
            inputs,
            companion,
            laws: fields,
        })
    }

    fn associated_value(&mut self) -> Result<Vec<super::TypeName>, ParseError> {
        let mut types = vec![self.type_name()?];
        while self.eat("|") {
            types.push(self.type_name()?);
        }
        Ok(types)
    }

    pub(super) fn trait_ref(&mut self) -> Result<TraitRef, ParseError> {
        let name = self.path(false)?.join("::");
        let mut arguments = Vec::new();
        let mut equalities = Vec::new();
        let call_signature = self.current().text == "(";
        if call_signature {
            let (inputs, _) = self.type_list(0, true)?;
            self.require("->", "expected '->' before the callback result")?;
            arguments.push(super::TypeName::Tuple(inputs));
            arguments.push(self.type_name()?);
        } else if self.eat("<") {
            loop {
                if self.rest.get(1).is_some_and(|t| t.text == "=") {
                    let name = self.identifier()?.text;
                    self.require("=", "expected '=' after associated type name")?;
                    if equalities.iter().any(|(n, _)| n == name) {
                        return Err(self.error("duplicate associated type constraint"));
                    }
                    equalities.push((name.to_owned(), self.type_name()?));
                } else {
                    if !equalities.is_empty() {
                        return Err(
                            self.error("type arguments must precede associated type constraints")
                        );
                    }
                    arguments.push(self.type_name()?);
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.require(">", "expected '>' after trait arguments")?;
        }
        Ok(TraitRef {
            name,
            arguments,
            equalities,
            call_signature,
        })
    }

    fn method_signature(&mut self, kind: SignatureKind) -> Result<Function<'a>, ParseError> {
        if !self.eat_fn()? {
            return Err(self.error("expected a method or associated type"));
        }
        let name = self.identifier()?;
        let mut function = self.signature(name, kind)?;
        for (index, parameter) in function.parameters.iter_mut().enumerate() {
            if parameter.name == "self" {
                if index != 0
                    || parameter.ty.as_ref().is_some_and(
                        |t| !matches!(t, super::TypeName::Named(name) if name == "Self"),
                    )
                {
                    return Err(self.error("expected self: Self as the first method parameter"));
                }
                parameter.ty = Some(super::TypeName::Named("Self".into()));
            }
        }
        Ok(function)
    }

    fn end_trait_item(&mut self) -> Result<(), ParseError> {
        if !self.eat(";") && self.current().text != "}" && self.current().kind != Kind::Newline {
            return Err(self.error("expected a newline, ';' or '}' after associated item"));
        }
        self.newlines();
        Ok(())
    }

    pub(super) fn trait_item(&mut self, public: bool) -> Result<Trait<'a>, ParseError> {
        let name = self.identifier()?;
        let mut parameters = Vec::new();
        let mut required_parameters = 0;
        if self.eat("<") {
            loop {
                let param = self.identifier()?.text;
                if parameters.contains(&param) || param == "Self" {
                    return Err(self.error("invalid or duplicate trait parameter"));
                }
                if self.eat("=") {
                    self.require("Self", "expected Self as the default trait argument")?;
                } else if required_parameters == parameters.len() {
                    required_parameters += 1;
                } else {
                    return Err(self.error("required trait parameters must precede defaults"));
                }
                parameters.push(param);
                if !self.eat(",") {
                    break;
                }
            }
            self.require(">", "expected '>' after trait parameters")?;
        }
        let mut parents = Vec::new();
        if self.eat(":") {
            loop {
                parents.push(self.path(false)?.join("::"));
                if !self.eat("+") {
                    break;
                }
            }
        }
        self.newlines();
        self.require("{", "expected '{' before trait items")?;
        self.newlines();
        let mut associated = Vec::new();
        let mut methods = Vec::new();
        let mut laws = Vec::new();
        let mut names = HashSet::new();
        while !self.eat("}") {
            if self.eat("type") {
                let item = self.identifier()?.text;
                if !names.insert(item) {
                    return Err(self.error("duplicate associated item"));
                }
                let mut bounds = Vec::new();
                if self.eat(":") {
                    loop {
                        bounds.push(self.trait_ref()?);
                        if !self.eat("+") {
                            break;
                        }
                    }
                }
                let default = if self.eat("=") {
                    Some(self.associated_value()?)
                } else {
                    None
                };
                associated.push(super::Associated {
                    name: item,
                    bounds,
                    default,
                });
            } else if self.eat("proof") {
                let mut law = self.method_signature(SignatureKind::Trait)?;
                if !names.insert(law.name) {
                    return Err(self.error("duplicate associated item"));
                }
                self.law_specification(&mut law)?;
                laws.push(law);
            } else {
                let mut function = self.method_signature(SignatureKind::Trait)?;
                if !names.insert(function.name) {
                    return Err(self.error("duplicate associated item"));
                }
                self.contract_clauses(&mut function.contract)?;
                let after_signature = self.rest;
                self.newlines();
                let provided = self.current().text == "{";
                if provided {
                    let contract = std::mem::take(&mut function.contract);
                    self.body_with_contract(&mut function, contract)?;
                } else {
                    self.rest = after_signature;
                }
                methods.push(TraitMethod { function, provided });
            }
            self.end_trait_item()?;
        }
        Ok(Trait {
            name: name.text,
            public,
            pos: name.pos,
            parents,
            parameters,
            required_parameters,
            associated,
            methods,
            laws,
        })
    }

    pub(super) fn impl_block(
        &mut self,
        file: &mut super::SourceFile<'a>,
    ) -> Result<(), ParseError> {
        let pos = self.current().pos;
        let (generics, bounds) = self.generic_parameters(None)?;
        let trait_name = self.trait_ref()?;
        if !trait_name.equalities.is_empty() {
            return Err(self.error("define associated types inside the impl body"));
        }
        self.newlines();
        let (receiver, trait_name) = if self.eat("for") {
            (self.type_name()?, Some(trait_name))
        } else {
            if trait_name.call_signature {
                return Err(self.error("expected 'for' before the implementing type"));
            }
            let receiver = if trait_name.arguments.is_empty() {
                super::TypeName::Named(trait_name.name)
            } else {
                super::TypeName::Applied {
                    constructor: trait_name.name,
                    arguments: trait_name.arguments,
                }
            };
            (receiver, None)
        };
        self.newlines();
        self.require("{", "expected '{' before impl items")?;
        self.newlines();
        let mut associated = Vec::new();
        let mut methods = Vec::new();
        let mut laws = Vec::new();
        let mut names = HashSet::new();
        while !self.eat("}") {
            if trait_name.is_some() && self.eat("type") {
                let name = self.identifier()?.text;
                if !names.insert(name) {
                    return Err(self.error("duplicate associated item in impl"));
                }
                self.require("=", "expected '=' before associated type definition")?;
                associated.push((name, self.associated_value()?));
            } else if trait_name.is_some() && self.eat("proof") {
                let mut law = self.method_signature(SignatureKind::Trait)?;
                if !names.insert(law.name) {
                    return Err(self.error("duplicate associated item in impl"));
                }
                self.newlines();
                self.impl_proof(&mut law)?;
                laws.push(law);
            } else {
                let start = self.current();
                let attrs = self.attributes()?;
                if attrs.disabled_by.is_some() {
                    self.skip_cfg_item(start, false)?;
                    self.newlines();
                    continue;
                }
                if !attrs.search_rules.is_empty()
                    || attrs.to_dual.is_some()
                    || attrs.derive_clone
                    || attrs.derive_copy
                    || attrs.structural.any()
                    || attrs.test
                    || attrs.ignore
                    || attrs.expected_error.is_some()
                    || attrs.tile
                    || attrs.no_alloc
                    || attrs.pure
                {
                    return Err(self.error("expected a conditional or panic attribute on a method"));
                }
                let public = trait_name.is_none() && self.eat("pub");
                let kind = if trait_name.is_some() {
                    SignatureKind::Trait
                } else {
                    SignatureKind::Inherent
                };
                let mut method = self.method_signature(kind)?;
                method.public = public;
                method.allow_panic = attrs.panic == Some(true);
                if !names.insert(method.name) {
                    return Err(self.error("duplicate associated item in impl"));
                }
                self.contracted_body(&mut method)?;
                if method.contract.decreases.is_some() {
                    return Err(self.error("method contracts do not support recursive decreases"));
                }
                if let Some(last) = method.body.last_mut() {
                    super::hint_expression(&mut last.expression, method.returns.as_ref());
                }
                methods.push(method);
            }
            self.end_trait_item()?;
        }
        if let Some(trait_name) = trait_name {
            let implementation = TraitImpl {
                generics,
                bounds,
                pos,
                trait_name,
                receiver,
                associated,
                methods,
                laws,
            };
            if implementation
                .laws
                .iter()
                .any(|law| law.contract.exact.is_some())
            {
                file.theorem_impls.push(implementation);
            } else {
                file.implementations.push(implementation);
            }
        } else {
            file.inherent.push(super::InherentImpl {
                generics,
                bounds,
                pos,
                receiver,
                methods,
            });
        }
        Ok(())
    }
}
