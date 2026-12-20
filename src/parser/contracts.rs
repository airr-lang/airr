//! Proof expressions use the normal expression grammar but never become
//! executable operands. Positions associate loop clauses and local claims
//! with their exact point in the program.
use super::*;
use std::collections::HashMap;

pub(crate) type Nodes<'a> = Vec<(Expr<'a>, Position)>;

pub(crate) struct Clause<'a> {
    pub pos: Position,
    pub quantifier: Option<(&'a str, Nodes<'a>)>,
    pub goal: Nodes<'a>,
    pub apply: Option<Application<'a>>,
}

pub(crate) struct Application<'a> {
    pub name: String,
    pub pos: Position,
    pub arguments: Vec<(&'a str, Nodes<'a>)>,
}

#[derive(Default)]
pub(crate) struct Contract<'a> {
    // Byte range between the parsed braces, excluding both delimiters.
    pub body_span: Option<std::ops::Range<usize>>,
    pub resources: Option<Box<resources::Resources<'a>>>,
    pub decreases: Option<(&'a str, Position)>,
    pub requires: Vec<Clause<'a>>,
    pub ensures: Vec<Clause<'a>>,
    pub loops: HashMap<Position, (Vec<Clause<'a>>, Nodes<'a>)>,
    pub proofs: HashMap<Position, Vec<Clause<'a>>>,
    pub slices: HashMap<&'a str, TypeName>,
    pub implicit: Option<(&'a str, &'a str)>,
}

impl Contract<'_> {
    pub fn active(&self) -> bool {
        self.decreases.is_some() || self.has_conditions()
    }

    pub fn has_conditions(&self) -> bool {
        self.resources.is_some()
            || !self.requires.is_empty()
            || !self.ensures.is_empty()
            || !self.loops.is_empty()
            || !self.proofs.is_empty()
            || !self.slices.is_empty()
    }
}

impl<'a> Grammar<'_, 'a> {
    pub(super) fn at_iff(&self) -> bool {
        let token = self.current();
        token.text == "<"
            && self
                .rest
                .get(1)
                .is_some_and(|t| t.text == "->" && t.start == token.start + 1)
    }

    // Both operators bind more loosely than ||. The regular expression
    // parser re-enters this grammar inside parentheses and call arguments.
    pub(super) fn proposition(
        &mut self,
        out: &mut Nodes<'a>,
        depth: usize,
    ) -> Result<(), ParseError> {
        self.implication(out, depth)?;
        while self.at_iff() {
            let pos = self.current().pos;
            self.rest = &self.rest[2..];
            self.implication(out, depth)?;
            out.push((Expr::Iff, pos));
        }
        Ok(())
    }

    fn implication(&mut self, out: &mut Nodes<'a>, depth: usize) -> Result<(), ParseError> {
        // Keep the full expression grammar, including ranges and pipes, on each side.
        self.program_expression(out, 0, depth)?;
        let pos = self.current().pos;
        if self.eat("->") || self.eat("implies") {
            let mut rhs = vec![];
            self.implication(&mut rhs, depth + 1)?;
            out.push((Expr::Implies(rhs), pos));
        }
        Ok(())
    }

    fn clause(&mut self) -> Result<Clause<'a>, ParseError> {
        self.newlines();
        let pos = self.current().pos;
        let quantifier = if self.eat("forall") {
            if self.current().text != "(" {
                return Err(self.error("expected '(' after forall"));
            }
            self.open();
            let var = self.identifier()?.text;
            self.require("in", "expected 'in' after index")?;
            let mut domain = vec![];
            self.expression(&mut domain, 0, 0)?;
            self.require(":", "expected ':' after index domain")?;
            Some((var, domain))
        } else {
            None
        };
        let mut goal = vec![];
        self.in_clause = true;
        self.proposition(&mut goal, 0)?;
        self.in_clause = false;
        if quantifier.is_some() {
            self.close()?;
        }
        Ok(Clause {
            pos,
            quantifier,
            goal,
            apply: None,
        })
    }

    fn contract_parameters(&mut self, f: &mut Function<'a>) -> Result<Contract<'a>, ParseError> {
        let mut c = Contract::default();
        for p in &mut f.parameters {
            if let Some(("Slice", item, bound)) = p.ty.as_ref().and_then(TypeName::indexed_parts) {
                if !(p.reference || p.mutable) {
                    return Err(self.error("Slice requires a ref or mut parameter"));
                }
                c.slices.insert(p.name, bound.clone());
                // Reuse vector places and loans. A slice cannot change its length.
                p.ty = Some(TypeName::Applied {
                    constructor: "Vec".into(),
                    arguments: vec![item.clone()],
                });
            }
        }
        if let Some(DefaultArgument::VectorLength {
            vector: i,
            offset: 0,
        }) = f.parameters.first().and_then(|p| p.default.as_deref())
            && c.slices.contains_key(f.parameters[*i].name)
        {
            c.implicit = Some((f.parameters[0].name, f.parameters[*i].name));
            f.parameters.remove(0);
            if let ReturnOrigins::Parameters(origins) = &mut f.return_origins {
                for i in origins {
                    *i -= 1;
                }
            }
        }
        Ok(c)
    }

    pub(super) fn predicate_body(
        &mut self,
        f: &mut Function<'a>,
    ) -> Result<Clause<'a>, ParseError> {
        f.contract = self.contract_parameters(f)?;
        self.newlines();
        self.require("{", "expected a predicate body")?;
        self.newlines();
        let body = self.clause()?;
        self.newlines();
        self.require("}", "expected one pure proposition in a predicate")?;
        Ok(body)
    }

    fn specification(&mut self, f: &mut Function<'a>) -> Result<Contract<'a>, ParseError> {
        let mut c = self.contract_parameters(f)?;
        self.newlines();
        while matches!(self.current().text, "requires" | "ensures") {
            let pre = self.current().text == "requires";
            self.advance();
            let condition = self.clause()?;
            if pre {
                c.requires.push(condition);
            } else {
                c.ensures.push(condition);
            }
            self.newlines();
        }
        Ok(c)
    }

    pub(super) fn lemma_body(&mut self, f: &mut Function<'a>) -> Result<(), ParseError> {
        f.contract = self.specification(f)?;
        if f.returns.is_some()
            || f.raises.is_some()
            || f.infer_raises
            || f.contract.ensures.len() != 1
        {
            return Err(self.error("expected a pure lemma with one ensures clause"));
        }
        self.auto_proof()
    }

    pub(super) fn law_specification(&mut self, f: &mut Function<'a>) -> Result<(), ParseError> {
        self.newlines();
        let mut labels = std::collections::HashSet::new();
        while self.eat("requires") {
            if self.rest.get(1).is_some_and(|t| t.text == ":") {
                if !labels.insert(self.identifier()?.text) {
                    return Err(self.error("duplicate law premise"));
                }
                self.advance();
            }
            f.contract.requires.push(self.clause()?);
            self.newlines();
        }
        self.require("ensures", "expected a conclusion for the trait law")?;
        f.contract.ensures.push(self.clause()?);
        Ok(())
    }

    pub(super) fn auto_proof(&mut self) -> Result<(), ParseError> {
        self.require("by", "expected by after lemma specification")?;
        self.require("{", "expected '{' after by")?;
        self.newlines();
        self.require("auto", "expected auto() to prove the lemma")?;
        self.require("(", "expected '('")?;
        self.require(")", "expected ')'")?;
        self.newlines();
        self.require("}", "expected '}' after lemma proof")
    }

    pub(super) fn contracted_body(&mut self, f: &mut Function<'a>) -> Result<(), ParseError> {
        let mut contract = self.specification(f)?;
        if self.eat("decreases") {
            let param = self.identifier()?;
            contract.decreases = Some((param.text, param.pos));
            self.newlines();
        }
        if self.eat("resources") {
            if f.tile || f.is_async || f.const_only {
                return Err(self.error("resources requires an ordinary host function"));
            }
            contract.resources = self.resources(&mut f.no_alloc)?.map(Box::new);
        }
        self.newlines();
        let tokens = self.rest;
        self.contract = Some(contract);
        f.body = self.body()?;
        f.contract = self.contract.take().unwrap();
        let close = tokens[tokens.len() - self.rest.len() - 1];
        f.contract.body_span = Some(tokens[0].start + 1..close.start);
        Ok(())
    }

    pub(super) fn loop_contract(&mut self, pos: Position) -> Result<(), ParseError> {
        self.newlines();
        if !matches!(self.current().text, "invariant" | "decreases") {
            return Ok(());
        }
        let mut invariants = vec![];
        while self.eat("invariant") {
            invariants.push(self.clause()?);
            self.newlines();
        }
        self.require("decreases", "a verified loop requires decreases")?;
        let mut variant = vec![];
        self.expression(&mut variant, 0, 0)?;
        if self.contract.is_none() {
            return Err(self.error("loop contract requires a function"));
        }
        self.contract
            .as_mut()
            .unwrap()
            .loops
            .insert(pos, (invariants, variant));
        Ok(())
    }

    pub(super) fn local_proof(&mut self) -> Result<Statement<'a>, ParseError> {
        let pos = self.current().pos;
        self.advance();
        self.require("{", "expected proof block")?;
        self.newlines();
        let mut goals = vec![];
        let mut names = HashSet::new();
        while !self.eat("}") {
            let name = self.identifier()?.text;
            if !names.insert(name) {
                return Err(self.error("duplicate local proof"));
            }
            self.require(":", "expected a local proposition")?;
            let mut clause = self.clause()?;
            self.require(":=", "expected ':= by { ... }'")?;
            self.require("by", "expected by")?;
            self.require("{", "expected '{' after by")?;
            self.newlines();
            let tactic = self.identifier()?;
            if !matches!(tactic.text, "omega" | "auto" | "apply") {
                return Err(self.error("unsupported local proof tactic"));
            }
            self.require("(", "expected '('")?;
            if tactic.text == "apply" {
                let name = self.path(false)?.join("::");
                let mut arguments = vec![];
                while self.eat(",") {
                    let param = self.identifier()?.text;
                    self.require("=", "expected a named lemma argument")?;
                    let mut value = vec![];
                    self.expression(&mut value, 0, 0)?;
                    arguments.push((param, value));
                }
                clause.apply = Some(Application {
                    name,
                    pos: tactic.pos,
                    arguments,
                });
            }
            self.require(")", "expected ')'")?;
            goals.push(clause);
            self.newlines();
            self.require("}", "expected '}' after tactic")?;
            self.eat(";");
            self.newlines();
        }
        if self.contract.is_none() {
            return Err(self.error("local proof requires a function"));
        }
        self.contract.as_mut().unwrap().proofs.insert(pos, goals);
        // Keep the statement's position and unit result, erase the proof.
        Ok(Statement::from_expression(vec![(
            Expr::Name("NULL".into()),
            pos,
        )]))
    }
}
