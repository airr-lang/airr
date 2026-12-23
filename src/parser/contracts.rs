//! Proof expressions use the normal expression grammar but never become
//! executable operands. Positions associate loop clauses and local claims
//! with their exact point in the program.
use super::*;
use std::collections::HashMap;

pub(crate) type Nodes<'a> = Vec<(Expr<'a>, Position)>;

pub(crate) enum ContractStep<'a> {
    Unfold(String, Position),
    Intro(&'a str, Position),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ContractTactic {
    Default,
    Native,
    Arithmetic(&'static str, Position),
    FloatDecide,
    Interval,
    Roundoff,
}

impl ContractTactic {
    pub(crate) fn is_float(&self) -> bool {
        matches!(self, Self::FloatDecide | Self::Interval | Self::Roundoff)
    }

    fn from_name(name: &str) -> Self {
        match name {
            "omega" | "grind" => Self::Native,
            "float_decide" => Self::FloatDecide,
            "interval" => Self::Interval,
            "roundoff" => Self::Roundoff,
            _ => Self::Default,
        }
    }
}

pub(crate) struct Clause<'a> {
    pub steps: Vec<ContractStep<'a>>,
    pub tactic: ContractTactic,
    pub pos: Position,
    pub quantifier: Option<(&'a str, Nodes<'a>)>,
    pub goal: Nodes<'a>,
    pub apply: Option<Application<'a>>,
    pub search: Option<Box<ContractSearch<'a>>>,
}

pub(crate) struct ContractSearch<'a> {
    pub pos: Position,
    pub automatic: bool,
    pub max_attempts: usize,
    pub sets: Vec<&'a str>,
    pub rules: Vec<Application<'a>>,
}

pub(crate) struct Application<'a> {
    pub name: String,
    pub pos: Position,
    pub arguments: Vec<(&'a str, Nodes<'a>)>,
}

pub(crate) enum ExactArg<'a> {
    Value(Nodes<'a>),
    Premise(usize),
}

pub(crate) struct Exact<'a> {
    pub name: String,
    pub pos: Position,
    pub arguments: Vec<ExactArg<'a>>,
}

#[derive(Default)]
pub(crate) struct Contract<'a> {
    pub work: Option<u32>,
    pub samples: Vec<super::samples::Row>,
    pub progress: Vec<super::samples::Progress>,
    pub exact: Option<Box<Exact<'a>>>,
    pub search_rules: Vec<SearchRule<'a>>,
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
    // A model is an expression over the snapshot's fields, never a call
    // back into the model, a user predicate, or an executable method.
    pub(super) fn sequence_model(&mut self) -> Result<Nodes<'a>, ParseError> {
        let mut nodes = vec![];
        self.expression(&mut nodes, 0, 0)?;
        for (expr, _) in &nodes {
            match expr {
                Expr::Name(n) if n == "self" => (),
                Expr::Field(_)
                | Expr::Number { .. }
                | Expr::IndexBase(_)
                | Expr::Index { range: true }
                | Expr::ArgumentValue(_)
                | Expr::Binary(Operator::Add | Operator::Sub)
                | Expr::Unary(Operator::Neg) => (),
                Expr::Method {
                    name: "len",
                    arguments,
                    types,
                    field_first: false,
                    ..
                } if arguments.is_empty() && types.is_empty() => (),
                Expr::Callee {
                    name,
                    dotted: false,
                }
                | Expr::Call {
                    name,
                    dotted: false,
                    ..
                } if name.as_ref() == "concat" => (),
                _ => {
                    return Err(
                        self.error("expected a sequence model over fields, slices or concat")
                    );
                }
            }
        }
        Ok(nodes)
    }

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

    pub(super) fn index_domain(
        &mut self,
        depth: usize,
    ) -> Result<(&'a str, Nodes<'a>), ParseError> {
        self.open();
        let var = self.identifier()?.text;
        self.require("in", "expected 'in' after index")?;
        let mut domain = vec![];
        self.expression(&mut domain, 0, depth)?;
        self.require(":", "expected ':' after index domain")?;
        Ok((var, domain))
    }

    pub(super) fn clause(&mut self) -> Result<Clause<'a>, ParseError> {
        self.newlines();
        let pos = self.current().pos;
        let quantifier = if self.eat("forall") {
            if self.current().text != "(" {
                return Err(self.error("expected '(' after forall"));
            }
            Some(self.index_domain(0)?)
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
            steps: vec![],
            tactic: ContractTactic::Default,
            pos,
            quantifier,
            goal,
            apply: None,
            search: None,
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

    // A trait signature may end at the newline before its next member.
    pub(super) fn contract_clauses(&mut self, c: &mut Contract<'a>) -> Result<(), ParseError> {
        self.clauses(c, None)
    }

    fn clauses(
        &mut self,
        c: &mut Contract<'a>,
        mut labels: Option<&mut HashMap<&'a str, usize>>,
    ) -> Result<(), ParseError> {
        loop {
            let end = self.rest;
            self.newlines();
            if !matches!(self.current().text, "requires" | "ensures") {
                self.rest = end;
                return Ok(());
            }
            let pre = self.current().text == "requires";
            self.advance();
            if pre
                && let Some(names) = labels.as_mut()
                && self.rest.get(1).is_some_and(|t| t.text == ":")
            {
                let name = self.identifier()?;
                if names.insert(name.text, c.requires.len()).is_some() {
                    return Err(self.error("duplicate lemma premise"));
                }
                self.advance();
            }
            let condition = self.clause()?;
            if pre {
                c.requires.push(condition);
            } else {
                c.ensures.push(condition);
            }
        }
    }

    fn specification(&mut self, f: &mut Function<'a>) -> Result<Contract<'a>, ParseError> {
        let mut c = self.contract_parameters(f)?;
        self.contract_clauses(&mut c)?;
        self.newlines();
        Ok(c)
    }

    pub(super) fn lemma_body(&mut self, f: &mut Function<'a>) -> Result<(), ParseError> {
        f.contract = self.contract_parameters(f)?;
        let mut labels = HashMap::new();
        self.clauses(&mut f.contract, Some(&mut labels))?;
        self.newlines();
        if f.parameters.iter().any(|p| labels.contains_key(p.name))
            || f.contract
                .implicit
                .is_some_and(|(n, _)| labels.contains_key(n))
        {
            return Err(self.error("lemma premise shadows a parameter"));
        }
        if f.returns.is_some()
            || f.raises.is_some()
            || f.infer_raises
            || f.contract.ensures.len() != 1
        {
            return Err(self.error("expected a pure lemma with one ensures clause"));
        }
        self.require("by", "expected by after lemma specification")?;
        let open = self.current().start;
        self.require("{", "expected '{' after by")?;
        self.newlines();
        f.contract.progress = self.leading_progress()?;
        let clause = &mut f.contract.ensures[0];
        self.contract_steps(clause)?;
        let tactic = self.current();
        if !matches!(tactic.text, "auto" | "omega" | "grind")
            && !(matches!(
                tactic.text,
                "apply" | "exact" | "float_decide" | "interval" | "roundoff"
            ) && clause.steps.is_empty())
        {
            return Err(self.error(
                "expected auto(), omega(), grind(), float_decide(), interval(), roundoff(), apply(...) or exact(...)",
            ));
        }
        clause.tactic = ContractTactic::from_name(tactic.text);
        self.advance();
        self.require("(", "expected '('")?;
        if tactic.text == "apply" {
            clause.apply = Some(self.lemma_application(tactic.pos)?);
        } else if tactic.text == "exact" {
            f.contract.exact = Some(self.exact_application(tactic.pos, &labels)?);
        }
        self.require(")", "expected ')'")?;
        self.newlines();
        f.contract.body_span = Some(open + 1..self.current().start);
        self.require("}", "expected '}' after lemma proof")
    }

    fn exact_application(
        &mut self,
        pos: Position,
        labels: &HashMap<&str, usize>,
    ) -> Result<Box<Exact<'a>>, ParseError> {
        let name = self.path(false)?.join("::");
        self.require("(", "expected a theorem application in exact")?;
        let mut arguments = vec![];
        self.newlines();
        while self.current().text != ")" {
            let mut value = vec![];
            self.expression(&mut value, 0, 0)?;
            arguments.push(match value.as_slice() {
                [(Expr::Name(n), _)] if labels.contains_key(n.as_str()) => {
                    ExactArg::Premise(labels[n.as_str()])
                }
                _ => ExactArg::Value(value),
            });
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require(")", "expected a value or named premise in exact")?;
        Ok(Box::new(Exact {
            name,
            pos,
            arguments,
        }))
    }

    fn contract_steps(&mut self, clause: &mut Clause<'a>) -> Result<(), ParseError> {
        while matches!(self.current().text, "unfold" | "intro") {
            let action = self.current();
            self.advance();
            self.require("(", "expected '('")?;
            loop {
                let pos = self.current().pos;
                clause.steps.push(if action.text == "unfold" {
                    ContractStep::Unfold(self.path(false)?.join("::"), pos)
                } else {
                    ContractStep::Intro(self.identifier()?.text, pos)
                });
                if !self.eat(",") {
                    break;
                }
            }
            self.require(")", "expected ')'")?;
            self.eat(";");
            self.newlines();
        }
        Ok(())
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

    pub(super) fn impl_proof(&mut self, law: &mut Function<'a>) -> Result<(), ParseError> {
        self.require("by", "expected by after lemma specification")?;
        self.require("{", "expected '{' after by")?;
        self.newlines();
        let pos = self.current().pos;
        let exact = self.eat("exact");
        if !exact {
            self.require("auto", "expected auto() or exact(...) to prove the law")?;
        }
        self.require("(", "expected '('")?;
        if exact {
            law.contract.exact = Some(self.exact_application(pos, &HashMap::new())?);
        }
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
        self.body_with_contract(f, contract)
    }

    pub(super) fn body_with_contract(
        &mut self,
        f: &mut Function<'a>,
        contract: Contract<'a>,
    ) -> Result<(), ParseError> {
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
            self.contract_steps(&mut clause)?;
            if self.current().text == "apply"
                && clause
                    .steps
                    .iter()
                    .any(|step| matches!(step, ContractStep::Intro(..)))
            {
                return Err(self.error(
                    "local apply(...) cannot follow intro(h). Apply the integer theorem directly to the implication, or use if condition { proof { ... } } for an executable condition",
                ));
            }
            let tactic = self.identifier()?;
            clause.tactic = match tactic.text {
                "ring" => ContractTactic::Arithmetic("ring", tactic.pos),
                "linarith" => ContractTactic::Arithmetic("linarith", tactic.pos),
                "nlinarith" => ContractTactic::Arithmetic("nlinarith", tactic.pos),
                _ => ContractTactic::from_name(tactic.text),
            };
            if !clause.steps.is_empty() && !matches!(tactic.text, "omega" | "grind" | "auto") {
                return Err(
                    self.error("finish contract introductions with omega(), grind() or auto()")
                );
            }
            if clause.tactic == ContractTactic::Default
                && !matches!(tactic.text, "auto" | "apply" | "aesop")
            {
                return Err(ParseError {
                    diagnostic: Diagnostic::new(
                        "ParseError",
                        tactic.pos,
                        format!("unsupported local proof tactic {}", tactic.text),
                    ),
                    incomplete: false,
                });
            }
            self.require("(", "expected '('")?;
            if clause.steps.is_empty() && matches!(tactic.text, "auto" | "aesop" | "grind") {
                let search = self.contract_search(tactic.pos, tactic.text == "auto")?;
                if !search.automatic || search.max_attempts != 0 {
                    clause.search = Some(Box::new(search));
                }
            }
            if tactic.text == "apply" {
                clause.apply = Some(self.lemma_application(tactic.pos)?);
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

    fn contract_search(
        &mut self,
        pos: Position,
        automatic: bool,
    ) -> Result<ContractSearch<'a>, ParseError> {
        const AUTO_LIMIT: usize = 8;
        const EXPLICIT_LIMIT: usize = 4096;
        let mut sets = Vec::new();
        let mut rules = Vec::new();
        let mut attempts = None;
        self.newlines();
        while self.current().text != ")" {
            let at = self.current().pos;
            let name = self.path(false)?.join("::");
            if name == "config" && self.eat("(") {
                if attempts.is_some() {
                    return Err(self.error("duplicate contract search config"));
                }
                self.newlines();
                self.require("max_attempts", "expected config(max_attempts = number)")?;
                self.require("=", "expected max_attempts = number")?;
                let limit = if automatic {
                    AUTO_LIMIT
                } else {
                    EXPLICIT_LIMIT
                };
                let value = self
                    .current()
                    .text
                    .parse::<usize>()
                    .ok()
                    .filter(|n| *n <= limit)
                    .ok_or_else(|| self.error(&format!("expected max_attempts in 0..={limit}")))?;
                attempts = Some(value);
                self.advance();
                self.newlines();
                self.require(")", "expected ')' after contract search config")?;
            } else if automatic {
                return Err(self.error("use aesop(...) to select contract rules"));
            } else if name == "rules" && self.eat("(") {
                loop {
                    sets.push(self.identifier()?.text);
                    if !self.eat(",") {
                        break;
                    }
                }
                self.require(")", "expected ')' after rule sets")?;
            } else {
                let mut arguments = vec![];
                if self.eat("(") {
                    while self.current().text != ")" {
                        arguments.push(self.lemma_argument()?);
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.require(")", "expected ')' after lemma arguments")?;
                }
                rules.push(Application {
                    name,
                    pos: at,
                    arguments,
                });
            }
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        Ok(ContractSearch {
            pos,
            automatic,
            sets,
            rules,
            max_attempts: attempts.unwrap_or(if automatic { AUTO_LIMIT } else { 64 }),
        })
    }

    fn lemma_application(&mut self, pos: Position) -> Result<Application<'a>, ParseError> {
        self.newlines();
        let name = self.path(false)?.join("::");
        let mut arguments = vec![];
        self.newlines();
        while self.eat(",") {
            self.newlines();
            arguments.push(self.lemma_argument()?);
            self.newlines();
        }
        Ok(Application {
            name,
            pos,
            arguments,
        })
    }

    fn lemma_argument(&mut self) -> Result<(&'a str, Nodes<'a>), ParseError> {
        if self.current().kind != Kind::Name {
            return Err(self.error("expected a named lemma argument such as n = x"));
        }
        let param = self.identifier()?.text;
        self.require("=", "expected a named lemma argument")?;
        let mut value = vec![];
        self.expression(&mut value, 0, 0)?;
        Ok((param, value))
    }
}
