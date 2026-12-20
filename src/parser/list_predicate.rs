//! Element and list indices in an inductive proposition. Recursive
//! fields refer only to earlier variables of the declared index types.
use super::{Grammar, ParseError, Predicate, PredicateFamily, Token};
use airr_proof_ir::{ListBranch, ListField, ListIndex, ListIndexKind, ListPredicate};

impl<'a> Grammar<'_, 'a> {
    pub(super) fn list_predicate_item(
        &mut self,
        name: Token<'a>,
        public: bool,
    ) -> Result<Predicate<'a>, ParseError> {
        let parameters = self.type_parameters()?;
        let &[parameter] = parameters.as_slice() else {
            return Err(self.error("expected one fixed element type"));
        };
        if matches!(parameter, "List" | "Nat" | "Prop")
            || parameter == name.text
            || name.text == "List"
        {
            return Err(self.error("expected distinct element type, List and predicate names"));
        }
        self.newlines();
        self.require("(", "expected list indices")?;
        let mut relation = None;
        let mut indices = Vec::new();
        loop {
            self.newlines();
            let label = self.identifier()?.text.to_owned();
            self.require(":", "expected ':' before list index type")?;
            if self.eat("fn") {
                if relation.is_some() || !indices.is_empty() || label == name.text {
                    return Err(self.error("expected a single fixed relation before the indices"));
                }
                self.require("(", "expected '(' before relation arguments")?;
                self.require(parameter, "expected the fixed element type")?;
                self.require(",", "expected a binary relation")?;
                self.require(parameter, "expected the fixed element type")?;
                self.require(")", "expected ')' after relation arguments")?;
                self.require("->", "expected '-> Prop' for a fixed relation")?;
                self.require("Prop", "expected a relation returning Prop")?;
                self.require(",", "expected indices after the fixed relation")?;
                relation = Some(label);
                continue;
            }
            let kind = if self.eat(parameter) {
                ListIndexKind::Element
            } else {
                self.require(
                    "List",
                    "expected a List index or an element of the fixed type",
                )?;
                self.fixed_element_type(parameter)?;
                ListIndexKind::List
            };
            indices.push((label, kind));
            self.newlines();
            if !self.eat(",") {
                break;
            }
        }
        self.require(")", "expected ')' after list indices")?;
        self.newlines();
        self.require("->", "expected '-> Prop' after indices")?;
        self.require("Prop", "expected '-> Prop' after indices")?;
        self.newlines();
        self.require("{", "expected proof constructors")?;
        self.newlines();
        let mut constructors = Vec::new();
        while !self.eat("}") {
            let label = self.identifier()?.text.to_owned();
            let mut fields = Vec::new();
            if self.eat("(") {
                self.newlines();
                while !self.eat(")") {
                    let implicit = self.eat("implicit");
                    let field = self.identifier()?.text.to_owned();
                    self.require(":", "expected ':' before proof field type")?;
                    let kind = if self.eat("List") {
                        self.fixed_element_type(parameter)?;
                        if implicit {
                            ListField::Index
                        } else {
                            ListField::Tail
                        }
                    } else if implicit {
                        return Err(self.error("expected a list for an implicit field"));
                    } else if self.eat(parameter) {
                        ListField::Element
                    } else if self.eat("!") {
                        let (family, args) = self.list_premise(&fields, None)?;
                        ListField::Not { family, args }
                    } else if self.eat("forall") {
                        let Some(r) = relation.as_deref() else {
                            return Err(
                                self.error("expected a fixed relation for the quantified premise")
                            );
                        };
                        self.require("|", "expected a quantified element")?;
                        let binder = self.identifier()?.text;
                        self.require(":", "expected ':' before quantified element type")?;
                        self.require(parameter, "expected the fixed element type")?;
                        self.require("|", "expected '|' after quantified element")?;
                        let (family, args) = self.list_premise(&fields, Some(binder))?;
                        self.require("->", "expected an implication into the fixed relation")?;
                        self.require(r, "expected the fixed relation")?;
                        self.require("(", "expected two relation arguments")?;
                        let left = self.premise_slot(&fields, Some(binder))?;
                        self.require(",", "expected a second relation argument")?;
                        let right = self.premise_slot(&fields, Some(binder))?;
                        self.require(")", "expected ')' after the fixed relation")?;
                        ListField::Forall {
                            binder: binder.into(),
                            family,
                            args,
                            result: [left, right],
                        }
                    } else {
                        self.require(
                            name.text,
                            "expected a strictly positive proof of this family",
                        )?;
                        self.relation_arguments(parameter, relation.as_deref())?;
                        let mut slots = Vec::new();
                        loop {
                            let Some((_, kind)) = indices.get(slots.len()) else {
                                return Err(self.error("wrong number of recursive indices"));
                            };
                            slots.push(
                                self.list_field_slot(&fields, *kind == ListIndexKind::Element)?,
                            );
                            if !self.eat(",") {
                                break;
                            }
                        }
                        self.require(")", "expected ')' after recursive indices")?;
                        if slots.len() != indices.len() {
                            return Err(self.error("wrong number of recursive indices"));
                        }
                        ListField::Proof(slots)
                    };
                    fields.push((field, kind));
                    self.newlines();
                    if !self.eat(",") {
                        self.require(")", "expected ')' after proof fields")?;
                        break;
                    }
                    self.newlines();
                }
            }
            self.newlines();
            self.require("->", "expected '->' before constructor result")?;
            self.require(name.text, "constructor must return the declared family")?;
            self.relation_arguments(parameter, relation.as_deref())?;
            let mut result = Vec::new();
            loop {
                self.newlines();
                let Some((_, kind)) = indices.get(result.len()) else {
                    return Err(self.error("wrong number of result indices"));
                };
                result.push(match kind {
                    ListIndexKind::Element => {
                        ListIndex::Element(self.list_field_slot(&fields, true)?)
                    }
                    ListIndexKind::List => self.list_result_index(&fields)?,
                });
                self.newlines();
                if !self.eat(",") {
                    break;
                }
            }
            self.require(")", "expected ')' after result indices")?;
            constructors.push(ListBranch {
                name: label,
                fields,
                result,
            });
            self.arm_separator()?;
        }
        Ok(Predicate {
            name: name.text,
            public,
            pos: name.pos,
            family: PredicateFamily::Lists(ListPredicate {
                parameter: parameter.into(),
                relation,
                indices,
                constructors,
            }),
        })
    }

    fn fixed_element_type(&mut self, parameter: &str) -> Result<(), ParseError> {
        self.require("<", "expected '<' before element type")?;
        self.require(parameter, "cannot change the fixed element type")?;
        self.require(">", "expected '>' after element type")
    }

    fn relation_arguments(
        &mut self,
        parameter: &str,
        relation: Option<&str>,
    ) -> Result<(), ParseError> {
        if self.current().text == "<" {
            self.fixed_element_type(parameter)?;
        }
        self.require("(", "expected '(' before list indices")?;
        if let Some(name) = relation {
            self.require(name, "cannot change the fixed relation")?;
            self.require(",", "expected indices after the relation")?;
        }
        Ok(())
    }

    fn list_premise(
        &mut self,
        fields: &[(String, ListField)],
        binder: Option<&str>,
    ) -> Result<(String, Vec<usize>), ParseError> {
        let path = self.path(false)?.join("::");
        self.require("(", "expected a list predicate application")?;
        let mut args = Vec::new();
        loop {
            args.push(self.premise_slot(fields, binder)?);
            if !self.eat(",") {
                break;
            }
        }
        self.require(")", "expected ')' after premise arguments")?;
        Ok((path, args))
    }

    fn premise_slot(
        &mut self,
        fields: &[(String, ListField)],
        binder: Option<&str>,
    ) -> Result<usize, ParseError> {
        let name = self.identifier()?.text;
        if Some(name) == binder {
            return Ok(fields.len());
        }
        fields
            .iter()
            .position(|(label, kind)| {
                label == name
                    && matches!(
                        kind,
                        ListField::Element | ListField::Index | ListField::Tail
                    )
            })
            .ok_or_else(|| self.error("expected an earlier list or element field"))
    }

    fn list_field_slot(
        &mut self,
        fields: &[(String, ListField)],
        element: bool,
    ) -> Result<usize, ParseError> {
        let slot = fields
            .iter()
            .position(|(n, field)| {
                n == self.current().text
                    && if element {
                        matches!(field, ListField::Element)
                    } else {
                        matches!(field, ListField::Tail | ListField::Index)
                    }
            })
            .ok_or_else(|| {
                self.error(if element {
                    "expected an earlier element field"
                } else {
                    "expected an earlier list field"
                })
            })?;
        self.advance();
        Ok(slot)
    }

    fn list_result_index(
        &mut self,
        fields: &[(String, ListField)],
    ) -> Result<ListIndex, ParseError> {
        let mut heads = Vec::new();
        let tail = loop {
            if !self.eat("List") {
                break Some(self.list_field_slot(fields, false)?);
            }
            self.require("::", "expected List::nil or List::cons")?;
            if self.eat("nil") {
                break None;
            }
            self.require("cons", "expected List::nil or List::cons")?;
            self.require("(", "expected '(' after List::cons")?;
            heads.push(self.list_field_slot(fields, true)?);
            self.require(",", "expected a list tail")?;
            self.newlines();
        };
        for _ in &heads {
            self.require(")", "expected ')' after List::cons arguments")?;
        }
        Ok(ListIndex::List { heads, tail })
    }
}
