use super::{ConstLiteral, Enum, Grammar, Kind, MatchArm, ParseError, Statement, TypeName};

impl<'a> Grammar<'_, 'a> {
    pub(super) fn type_parameters(&mut self) -> Result<Vec<&'a str>, ParseError> {
        self.parameters_with_bound(None)
    }

    pub(super) fn parameters_with_bound(
        &mut self,
        mut bound: Option<&mut Option<String>>,
    ) -> Result<Vec<&'a str>, ParseError> {
        let mut parameters = vec![];
        if self.eat("<") {
            loop {
                let p = self.identifier()?.text;
                if parameters.contains(&p) {
                    return Err(self.error("duplicate type parameter"));
                }
                if self.eat(":") && !self.eat("Type") {
                    let Some(slot) = bound.take() else {
                        return Err(self.error("expected Type as type parameter kind"));
                    };
                    *slot = Some(self.path(false)?.join("::"));
                }
                parameters.push(p);
                if !self.eat(",") {
                    break;
                }
            }
            self.require(">", "expected '>' after type parameters")?;
        }
        Ok(parameters)
    }

    pub(super) fn enum_item(
        &mut self,
        name: super::Token<'a>,
        public: bool,
        derive_clone: bool,
        derive_copy: bool,
        structural: super::StructuralDerives,
    ) -> Result<Enum<'a>, ParseError> {
        let parameters = self.type_parameters()?;
        self.newlines();
        if self.eat("(") {
            if parameters.len() != 1 || parameters[0] == "Nat" || derive_clone || derive_copy || structural.any() {
                return Err(
                    self.error("expected a single fixed type parameter for an indexed enum")
                );
            }
            return self.indexed_enum(name, public, parameters[0]);
        }
        // Type is the default sort of a data enum. Spelling it explicitly
        // leaves both the stored fields and their ownership unchanged.
        if self.eat("->") {
            self.require("Type", "expected Type after '->' in data enum")?;
            self.newlines();
        }
        self.require("{", "expected '{' before enum variants")?;
        self.newlines();
        let mut variants = vec![];
        while !self.eat("}") {
            let v = self.identifier()?.text;
            if variants.iter().any(|(name, _)| *name == v) {
                return Err(self.error("duplicate enum variant"));
            }
            let mut fields = vec![];
            if self.eat("(") {
                fields.push(self.type_name()?);
                while self.eat(",") {
                    fields.push(self.type_name()?);
                }
                self.require(")", "expected ')' after variant field types")?;
            }
            variants.push((v, fields));
            self.arm_separator()?;
        }
        Ok(Enum {
            successor: None,
            derive_clone,
            derive_copy,
            structural,
            name: name.text,
            public,
            pos: name.pos,
            parameters,
            variants,
        })
    }

    fn indexed_enum(
        &mut self,
        name: super::Token<'a>,
        public: bool,
        param: &'a str,
    ) -> Result<Enum<'a>, ParseError> {
        let n = self.identifier()?.text;
        if n == param {
            return Err(self.error("duplicate index parameter"));
        }
        self.require(":", "expected ':' before length type")?;
        self.require("Nat", "expected a Nat index")?;
        self.require(")", "expected ')' after index")?;
        self.newlines();
        self.require("->", "expected '-> Type' after index")?;
        self.require("Type", "expected a data family returning Type")?;
        self.newlines();
        self.require("{", "expected constructors")?;
        self.newlines();
        let mut variants = vec![];
        let mut successor = None;
        let element = TypeName::Named(param.into());
        let index = |ty: &TypeName| {
            ty.indexed_parts()
                .filter(|(family, item, _)| *family == name.text && **item == element)
                .map(|(_, _, index)| index.clone())
        };
        while !self.eat("}") {
            let label = self.identifier()?.text;
            if label == "rec" || variants.iter().any(|(s, _)| *s == label) {
                return Err(self.error("duplicate indexed constructor or recursor"));
            }
            let mut fields = vec![];
            let mut names = vec![];
            if self.eat("(") {
                loop {
                    self.newlines();
                    let field = self.identifier()?.text;
                    if names.contains(&field) || field == param {
                        return Err(self.error("duplicate constructor parameter"));
                    }
                    names.push(field);
                    self.require(":", "expected ':' before field type")?;
                    fields.push(self.type_name()?);
                    if !self.eat(",") {
                        break;
                    }
                }
                self.newlines();
                self.require(")", "expected ')' after constructor fields")?;
            }
            self.require("->", "expected constructor result")?;
            let result = index(&self.type_name()?);
            match fields.as_slice() {
                [] if result == Some(TypeName::Const(ConstLiteral::Integer(0))) => {}
                [k, head, tail] if k.is_nat() && *head == element && successor.is_none() => {
                    let pred = TypeName::Named(names[0].into());
                    let next = TypeName::Applied { constructor:"#sum".into(),
                        arguments: vec![pred.clone(),TypeName::Const(ConstLiteral::Integer(1))] };
                    if index(tail) != Some(pred) || result != Some(next) {
                        return Err(self.error("expected a tail at k and the same element type at k + 1"));
                    }
                    successor = Some(variants.len());
                }
                _ => return Err(self.error("expected an empty constructor at 0 or a Nat, head and tail with a fixed element type")),
            }
            variants.push((label, fields));
            self.arm_separator()?;
        }
        if variants.len() != 2 || successor.is_none() {
            return Err(self.error("expected one empty and one successor constructor"));
        }
        Ok(Enum {
            successor,
            derive_clone: false,
            derive_copy: false,
            structural: Default::default(),
            name: name.text,
            public,
            pos: name.pos,
            parameters: vec![param],
            variants,
        })
    }

    // Keep erased proof fields out of the runtime enum layout.
    pub(super) fn predicate_item(
        &mut self,
        name: super::Token<'a>,
        public: bool,
    ) -> Result<super::Predicate<'a>, ParseError> {
        use airr_proof_ir::{NatPredicate, PredicateConstructor::*};
        self.require("(", "expected a predicate index")?;
        let index = self.identifier()?.text;
        self.require(":", "expected ':' before index type")?;
        self.require("Nat", "expected a Nat index")?;
        self.require(")", "expected ')' after index")?;
        self.newlines();
        self.require("->", "expected '-> Prop' after index")?;
        self.require("Prop", "expected '-> Prop' after index")?;
        self.newlines();
        self.require("{", "expected '{' before proof constructors")?;
        self.newlines();
        let mut constructors = Vec::new();
        while !self.eat("}") {
            let label = self.identifier()?.text;
            let fields = if self.eat("(") {
                self.newlines();
                let k = self.identifier()?.text;
                self.require(":", "expected ':' before field type")?;
                self.require("Nat", "expected a Nat parameter")?;
                self.require(",", "expected a recursive proof field")?;
                self.newlines();
                let h = self.identifier()?.text;
                if h == k {
                    return Err(self.error("duplicate proof constructor parameter"));
                }
                self.require(":", "expected ':' before proof field type")?;
                self.require(
                    name.text,
                    "expected a strictly positive proof of this family",
                )?;
                self.require("(", "expected '(' before proof index")?;
                self.require(k, "proof index must be the preceding Nat parameter")?;
                self.require(")", "expected ')' after proof index")?;
                self.newlines();
                self.require(")", "expected ')' after proof fields")?;
                Some((k, h))
            } else {
                None
            };
            self.require("->", "expected '->' before constructor result")?;
            self.require(name.text, "constructor must return the declared family")?;
            self.require("(", "expected '(' before result index")?;
            if let Some((k, _)) = fields {
                self.require(k, "result index must start with the Nat parameter")?;
                self.require("+", "expected '+' before the index offset")?;
            }
            let value = self
                .current()
                .text
                .parse::<usize>()
                .map_err(|_| self.error("expected a bounded Nat literal for the index"))?;
            self.advance();
            self.require(")", "expected ')' after result index")?;
            constructors.push(match fields {
                None => Base(label, value),
                Some((parameter, hypothesis)) => Step {
                    name: label,
                    parameter,
                    hypothesis,
                    offset: value,
                },
            });
            self.arm_separator()?;
        }
        let constructors = constructors
            .try_into()
            .map_err(|_| self.error("expected two proof constructors"))?;
        Ok(super::Predicate {
            name: name.text,
            pos: name.pos,
            public,
            family: super::PredicateFamily::Nat(NatPredicate {
                index,
                constructors,
            }),
        })
    }

    pub(super) fn arm_separator(&mut self) -> Result<(), ParseError> {
        if !self.eat(",")
            && !self.eat(";")
            && self.current().text != "}"
            && self.current().kind != Kind::Newline
        {
            return Err(self.error("expected a comma, newline or '}'"));
        }
        self.newlines();
        Ok(())
    }

    pub(super) fn null_pattern(&mut self) -> Result<bool, ParseError> {
        if self.eat("(") {
            self.newlines();
            self.require(")", "expected ')' in unit pattern")?;
        } else if !self.eat("NULL") {
            return Ok(false);
        }
        if self.current().text == "(" {
            return Err(self.error("NULL and () have no pattern fields"));
        }
        Ok(true)
    }

    pub(super) fn match_pattern(&mut self) -> Result<MatchArm<'a>, ParseError> {
        let pos = self.current().pos;
        let variant = if self.null_pattern()? {
            "NULL".into()
        } else {
            self.path(false)?.join("::")
        };
        let pattern = self.tuple_pattern(None, pos)?;
        let references = pattern
            .fields
            .iter()
            .enumerate()
            .filter_map(|(i, field)| field.2.then_some(i))
            .collect();
        Ok(MatchArm {
            implicit_fallback: false,
            variant,
            bindings: pattern.fields.iter().map(|field| field.0).collect(),
            null_fields: pattern.null_fields,
            references,
            pos,
            body: vec![],
        })
    }

    pub(super) fn match_arms(&mut self, depth: usize) -> Result<Vec<MatchArm<'a>>, ParseError> {
        self.newlines();
        self.require("{", "expected '{' after match value")?;
        self.newlines();
        let mut arms = vec![];
        while !self.eat("}") {
            let mut arm = self.match_pattern()?;
            self.require("=>", "expected '=>' after match pattern")?;
            self.newlines();
            let body = if self.current().text == "{" {
                self.body()?
            } else {
                let mut expression = Vec::new();
                self.expression(&mut expression, 0, depth + 1)?;
                vec![Statement::from_expression(expression)]
            };
            arm.body = body;
            arms.push(arm);
            self.arm_separator()?;
        }
        Ok(arms)
    }
}
