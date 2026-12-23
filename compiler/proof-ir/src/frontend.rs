//! The host compiler and standalone exporter parse the same proof grammar.
use crate::{
    Binder, BinderInfo, Declaration, Expr, ExprId, Level, LevelId, Metadata, Name, NameId, Pending,
};
use airr_lexer::{Kind, next_kind};
use anyhow::{Context, Result, ensure};
use indexmap::{IndexMap, IndexSet};
use std::collections::HashMap;

mod dependent;
mod dual;
pub(crate) mod ranges;
mod steps;
pub use dependent::DependentEquation;
pub(crate) use dependent::Parameter;
pub use steps::{ProofBranch, ProofCall, ProofSplit, SearchOptions, StepKind};

/// Ordered by the smallest library prefix that can resolve a path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum LibraryLayer {
    Bare,
    Logic,
    Order,
    Classical,
    Integers,
    Distributivity,
    Naturals,
    Counting,
    Inequalities,
    IntegerOrder,
    Real,
}

enum ExpressionKind {
    Term,
    Proposition,
    Index,
}

// Keep source parsing and proof-state rendering in agreement. Binders
// consume the rest of the current argument, including any connectives.
pub(crate) mod precedence {
    pub const BINDER: u8 = 0;
    pub const IFF: u8 = 1;
    pub const IMPLIES: u8 = 2;
    pub const OR: u8 = 3;
    pub const AND: u8 = 4;
    pub const NOT: u8 = 5;
    pub const COMPARE: u8 = 6;
    pub const ADD: u8 = 7;
    pub const MUL: u8 = 8;
}

struct Tokens<'t, 'a> {
    iter: std::iter::Peekable<&'t mut dyn Iterator<Item = (Kind, &'a str)>>,
    text: &'a str,
    kind: Kind,
    next: usize,
    previous: usize,
    bound: IndexSet<&'a str>,
    // Closing delimiter of each top-level proof alternative.
    script_ends: Vec<usize>,
    // Keep the position of a name even when resolution fails after consuming it.
    marked: usize,
}

impl<'a> Tokens<'_, 'a> {
    fn advance(&mut self) {
        self.previous = self.next;
        loop {
            (self.kind, self.text) = self.iter.next().unwrap_or((Kind::End, ""));
            self.next += 1;
            if !matches!(self.kind, Kind::Skip | Kind::Newline) {
                return;
            }
        }
    }

    fn take(&mut self, text: &str) -> bool {
        if self.text != text {
            return false;
        }
        self.advance();
        true
    }

    fn expect(&mut self, text: &str) -> Result<()> {
        self.marked = self.next - 1;
        ensure!(self.take(text), "expected {text:?}, got {:?}", self.text);
        Ok(())
    }

    fn name(&mut self) -> Result<&'a str> {
        self.marked = self.next - 1;
        let name = self.text;
        ensure!(
            self.kind == Kind::Name
                && !matches!(
                    name,
                    "_" | "pub"
                        | "fn"
                        | "Prop"
                        | "requires"
                        | "ensures"
                        | "true"
                        | "false"
                        | "await"
                        | "TRUE"
                        | "FALSE"
                ),
            "expected identifier, got {name:?}"
        );
        self.advance();
        Ok(name)
    }

    fn path(&mut self) -> Result<ProofPath> {
        let text = self.name()?.to_owned();
        let token = self.marked;
        self.path_rest(text, token)
    }

    fn path_rest(&mut self, mut text: String, token: usize) -> Result<ProofPath> {
        while self.take("::") {
            if text == "Bool" && matches!(self.text, "true" | "false") {
                text.push_str("::");
                text.push_str(self.text);
                self.advance();
                break;
            }
            text.push_str("::");
            text.push_str(self.name()?);
        }
        Ok(ProofPath {
            text,
            token,
            arity: 0,
        })
    }

    // Encode fn(A, B, C) -> D as successive arrows, just like
    // fn(A) -> fn(B) -> fn(C) -> D. Predicates have their own marker.
    fn function_type(
        &mut self,
        first: Vec<ProofPath>,
        depth: usize,
        token: usize,
    ) -> Result<Vec<ProofPath>> {
        let mut inputs = vec![first];
        while self.take(",") {
            inputs.push(self.domain(depth)?);
        }
        self.expect(")")?;
        self.expect("->")?;
        let mut parts = Vec::new();
        if self.take("Prop") {
            ensure!(inputs.len() <= 64, "too many predicate inputs");
            parts.push(ProofPath::predicate(token, inputs.len()));
            parts.extend(inputs.into_iter().flatten());
        } else {
            for input in inputs {
                parts.push(ProofPath::arrow(token));
                parts.extend(input);
            }
            parts.extend(self.domain(depth)?);
        }
        Ok(parts)
    }

    // Types and expressions use the same prefix encoding. Bound recursion
    // here independently of expression length.
    fn domain(&mut self, depth: usize) -> Result<Vec<ProofPath>> {
        ensure!(depth <= 16, "set type nesting limit exceeded");
        let token = self.next - 1;
        if self.take("fn") {
            self.expect("(")?;
            let first = self.domain(depth + 1)?;
            return self.function_type(first, depth + 1, token);
        }
        if self.take("(") {
            let mut parts = vec![ProofPath {
                text: ProofPath::PRODUCT.into(),
                token,
                arity: 2,
            }];
            parts.extend(self.domain(depth + 1)?);
            self.expect(",")?;
            parts.extend(self.domain(depth + 1)?);
            self.expect(")")?;
            return Ok(parts);
        }
        let path = self.path()?;
        if path.text == "Range" && !self.bound.contains("Range") {
            return Ok(vec![ProofPath {
                text: ProofPath::RANGE.into(),
                ..path
            }]);
        }
        if path.text == "Fin" && self.take("(") {
            return self.indexed_domain(ProofPath::FIN, token);
        }
        if path.text == "Sigma" && self.take("<") {
            return self.sigma_domain(token, depth);
        }
        if self.bound.contains(path.text.as_str()) && self.take("(") {
            return self.indexed_domain(&path.text, token);
        }
        if path.text == "Subtype" && self.take("<") {
            return self.subtype_domain(token);
        }
        if let Some(head) = ProofPath::container(&path.text, path.token)
            && self.take("<")
        {
            self.container_domain(head, depth)
        } else {
            Ok(vec![path])
        }
    }

    fn subtype_domain(&mut self, token: usize) -> Result<Vec<ProofPath>> {
        let set = self.name()?;
        let domain = if set == "initial" && self.take("(") {
            self.indexed_domain(ProofPath::INITIAL, token)?
        } else {
            vec![ProofPath {
                text: format!("#subtype:{set}"),
                token,
                arity: 0,
            }]
        };
        self.expect(">")?;
        Ok(domain)
    }

    fn container_domain(&mut self, path: ProofPath, depth: usize) -> Result<Vec<ProofPath>> {
        let mut parts = vec![path];
        parts.extend(self.domain(depth + 1)?);
        if parts[0].has_value_index() {
            self.expect(">")?;
            self.expect("(")?;
            parts.extend(self.parse_expression(None, ExpressionKind::Index)?);
            self.expect(")")?;
            return Ok(parts);
        }
        if parts[0].arity == 2 {
            self.expect(",")?;
            parts.extend(self.domain(depth + 1)?);
        }
        self.expect(">")?;
        Ok(parts)
    }

    fn indexed_domain(&mut self, head: &str, token: usize) -> Result<Vec<ProofPath>> {
        let mut domain = vec![ProofPath {
            text: head.into(),
            token,
            arity: 1,
        }];
        domain.extend(self.parse_expression(None, ExpressionKind::Index)?);
        self.expect(")")?;
        Ok(domain)
    }

    // A named proof binder may depend on an earlier data binder, e.g.
    // forall |k: Nat, hk: k < n| p(k, hk).
    fn binder_domain(&mut self) -> Result<Vec<ProofPath>> {
        let domain = self.domain(0)?;
        if domain.len() == 1 && matches!(self.text, "<" | "<=" | "==") {
            let op = ProofPath {
                text: self.text.into(),
                token: self.next - 1,
                arity: 2,
            };
            self.advance();
            let mut ty = vec![op];
            ty.extend(domain);
            ty.extend(self.parse_expression(None, ExpressionKind::Index)?);
            return Ok(ty);
        }
        Ok(domain)
    }

    // Named inputs scope over later inputs and the result, including
    // the length of a returned vector. Prop gives a dependent predicate.
    fn named_function(&mut self, first: ProofPath) -> Result<Vec<ProofPath>> {
        let mut parts = vec![];
        let mut name = first;
        let mut seen = std::collections::HashSet::new();
        loop {
            ensure!(
                name.arity == 0 && !name.text.contains("::") && !name.is_domain_marker(),
                "expected a function binder"
            );
            ensure!(
                !self.bound.contains(name.text.as_str()) && seen.insert(name.text.clone()),
                "duplicate function binding {}",
                name.text
            );
            parts.push(ProofPath {
                text: ProofPath::FORALL.into(),
                token: name.token,
                arity: 3,
            });
            parts.push(name);
            self.expect(":")?;
            parts.extend(self.binder_domain()?);
            if !self.take(",") {
                break;
            }
            ensure!(seen.len() < 64, "too many function binders");
            name = self.path()?;
        }
        self.expect(")")?;
        self.expect("->")?;
        if self.take("Prop") {
            parts.push(ProofPath {
                text: "Prop".into(),
                token: self.marked,
                arity: 0,
            });
        } else {
            parts.extend(self.domain(0)?);
        }
        Ok(parts)
    }

    fn expression(&mut self) -> Result<Vec<ProofPath>> {
        self.expression_from(None)
    }

    fn expression_from(&mut self, first: Option<ProofPath>) -> Result<Vec<ProofPath>> {
        self.parse_expression(first, ExpressionKind::Term)
    }

    fn parse_expression(
        &mut self,
        mut first: Option<ProofPath>,
        kind: ExpressionKind,
    ) -> Result<Vec<ProofPath>> {
        use precedence as prec;
        let logic = matches!(kind, ExpressionKind::Proposition);
        // Reduce operators within each argument, then emit the usual flat
        // prefix form. Neither nesting nor a long sum uses the Rust stack.
        enum Pending {
            Open(Option<ProofPath>, usize),
            Operator(ProofPath, u8),
        }
        type Node = Option<(ProofPath, Vec<usize>)>;
        fn push_domain(domain: Vec<ProofPath>, roots: &mut Vec<usize>, nodes: &mut Vec<Node>) {
            for part in domain.into_iter().rev() {
                let mut children = roots.split_off(roots.len() - part.arity);
                children.reverse();
                roots.push(nodes.len());
                nodes.push(Some((part, children)));
            }
        }
        let mut nodes = Vec::new();
        let mut roots = Vec::new();
        let mut pending = Vec::new();
        // Names from earlier subgoals can still be in self.bound. Track
        // expression binders separately and check proof locals at refinement.
        let mut scoped = IndexSet::new();
        'operand: loop {
            ensure!(
                nodes.len() + pending.len() < crate::kernel::TERM_LIMIT,
                "proof term limit exceeded"
            );
            let mut item = if let Some(head) = first.take() {
                head
            } else if matches!(kind, ExpressionKind::Index) && matches!(self.text, "-" | "|") {
                // In particular a closure could re-enter quantifier parsing.
                anyhow::bail!("expected a Nat bound");
            } else if self.text == "|" {
                // A closure binds the rest of this argument, including sums.
                let token = self.next - 1;
                self.advance();
                // As with fn(A, B) -> C, bind a multi-argument closure
                // as nested functions. Each parameter scopes over the body.
                loop {
                    ensure!(
                        pending.len() < crate::kernel::TERM_LIMIT,
                        "proof term limit exceeded"
                    );
                    let name = self.name()?;
                    ensure!(scoped.insert(name), "duplicate proof binding {name}");
                    pending.push(Pending::Operator(
                        ProofPath::closure(name, token),
                        prec::BINDER,
                    ));
                    if !self.take(",") {
                        break;
                    }
                }
                self.expect("|")?;
                continue;
            } else if self.text == "-" {
                pending.push(Pending::Operator(
                    ProofPath {
                        text: "#neg".into(),
                        token: self.next - 1,
                        arity: 1,
                    },
                    prec::MUL + 1,
                ));
                self.advance();
                continue;
            } else if (logic || !scoped.is_empty()) && self.text == "!" {
                pending.push(Pending::Operator(
                    ProofPath {
                        text: "!".into(),
                        token: self.next - 1,
                        arity: 1,
                    },
                    prec::NOT,
                ));
                self.advance();
                continue;
            } else if self.take("(") {
                pending.push(Pending::Open(None, roots.len()));
                continue;
            } else if matches!(self.text, "true" | "false")
                && matches!(pending.last(), Some(Pending::Operator(p, _)) if p.argument_name().is_some())
            {
                let literal = ProofPath {
                    text: format!("Bool::{}", self.text),
                    token: self.next - 1,
                    arity: 0,
                };
                self.advance();
                literal
            } else if matches!(self.text, "⊤" | "⊥") {
                let end = ProofPath {
                    text: self.text.into(),
                    token: self.next - 1,
                    arity: 0,
                };
                self.advance();
                end
            } else if self.kind == Kind::Number {
                self.marked = self.next - 1;
                ensure!(
                    self.text.bytes().all(|c| c.is_ascii_digit()),
                    "expected a Nat literal"
                );
                let literal = ProofPath {
                    text: self.text.to_owned(),
                    token: self.marked,
                    arity: 0,
                };
                self.advance();
                literal
            } else {
                self.path()?
            };
            let bound =
                self.bound.contains(item.text.as_str()) || scoped.contains(item.text.as_str());
            if self.text == "=" && matches!(pending.last(), Some(Pending::Open(Some(_), _))) {
                ensure!(
                    item.arity == 0 && !item.text.contains("::"),
                    "expected a parameter name"
                );
                self.advance();
                item.text = format!("#named:{}", item.text);
                item.arity = 1;
                pending.push(Pending::Operator(item, prec::BINDER));
                continue;
            }
            if (!scoped.is_empty() || (logic && matches!(item.text.as_str(), "member" | "subset")))
                && !bound
            {
                item.normalize_formula_head();
            }
            if (logic || !scoped.is_empty())
                && matches!(item.text.as_str(), "forall" | "exists")
                && !bound
                && matches!(self.text, "(" | "|")
            {
                let legacy = self.take("(");
                if !legacy {
                    self.expect("|")?;
                }
                let forall = item.text == "forall";
                // Each binder is a separate three-argument node. Reduce
                // from the inside out, just like nested quantifier calls.
                loop {
                    ensure!(
                        nodes.len() + pending.len() < crate::kernel::TERM_LIMIT,
                        "proof term limit exceeded"
                    );
                    let base = roots.len();
                    let mut name = self.name()?;
                    item.text = if name == "implicit" && self.text != ":" {
                        ensure!(forall, "only forall accepts implicit parameters");
                        name = self.name()?;
                        ProofPath::STRICT_FORALL
                    } else if forall {
                        ProofPath::FORALL
                    } else {
                        ProofPath::EXISTS
                    }
                    .into();
                    let variable = ProofPath {
                        text: name.into(),
                        token: self.marked,
                        arity: 0,
                    };
                    self.expect(":")?;
                    let domain = self.binder_domain()?;
                    ensure!(
                        (!logic || !self.bound.contains(name)) && scoped.insert(name),
                        "duplicate quantifier binding {name}"
                    );
                    roots.push(nodes.len());
                    nodes.push(Some((variable, Vec::new())));
                    push_domain(domain, &mut roots, &mut nodes);
                    if legacy {
                        self.expect(",")?;
                        pending.push(Pending::Open(Some(item), base));
                        break;
                    }
                    item.arity = 3;
                    pending.push(Pending::Operator(item.clone(), prec::BINDER));
                    if !self.take(",") {
                        self.expect("|")?;
                        break;
                    }
                }
                continue;
            }
            // Constructors can also take an explicit container type in
            // a proposition, e.g. List::nil(Option<Nat>).
            if !bound
                && self.text == "<"
                && let Some(head) = ProofPath::container(&item.text, item.token)
            {
                self.expect("<")?;
                push_domain(self.container_domain(head, 0)?, &mut roots, &mut nodes);
            } else {
                if self.take("(") {
                    if !self.take(")") {
                        pending.push(Pending::Open(Some(item), roots.len()));
                        continue;
                    }
                    ensure!(
                        !bound && !item.text.as_bytes()[0].is_ascii_digit(),
                        "unexpected empty argument list on {}",
                        item.text
                    );
                }
                roots.push(nodes.len());
                nodes.push(Some((item, Vec::new())));
            }
            loop {
                // The seed lexer returns .0 and .1 as single number tokens.
                let field = match self.text {
                    ".0" | ".1" => Some(self.text),
                    "." => match self.iter.peek() {
                        Some((_, "fst")) if logic => Some(".fst"),
                        Some((_, "snd")) if logic => Some(".snd"),
                        Some((_, "val")) => Some(".val"),
                        Some((_, "property")) => Some(".property"),
                        Some((_, "isLt" | "is_lt")) => Some(".is_lt"),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(field) = field {
                    if self.text == "." {
                        self.advance();
                    }
                    let projection = ProofPath {
                        text: field.into(),
                        token: self.next - 1,
                        arity: 1,
                    };
                    self.advance();
                    let value = roots.pop().context("missing pair before projection")?;
                    roots.push(nodes.len());
                    nodes.push(Some((projection, vec![value])));
                    continue;
                }
                // In proof terms, x.rule(y) calls the rule in scope with x
                // as its first argument. Rewriting handles .symm separately.
                if !logic && self.text == "." && !matches!(self.iter.peek(), Some((_, "symm"))) {
                    self.advance();
                    let mut method = self.path()?;
                    // A local rule called fst or snd still accepts x.fst().
                    if matches!(method.text.as_str(), "fst" | "snd") && self.text != "(" {
                        method.text.insert(0, '.');
                    } else {
                        self.expect("(")?;
                        if !self.take(")") {
                            pending.push(Pending::Open(Some(method), roots.len() - 1));
                            continue 'operand;
                        }
                    }
                    let receiver = roots.pop().context("missing proof receiver")?;
                    roots.push(nodes.len());
                    nodes.push(Some((ProofPath { arity: 1, ..method }, vec![receiver])));
                    continue;
                }
                // Calling a returned proof is ordinary curried application.
                if !logic && self.take("(") {
                    let i = roots.pop().context("missing proof application")?;
                    let (head, args) = nodes[i].take().context("invalid proof application")?;
                    pending.push(Pending::Open(Some(head), roots.len()));
                    roots.extend(args);
                    continue 'operand;
                }
                let logic = logic || !scoped.is_empty();
                let (op, level) = match self.text {
                    "<" if logic && matches!(self.iter.peek(), Some((_, "->"))) => {
                        (ProofPath::IFF, prec::IFF)
                    }
                    "->" if logic => (ProofPath::IMPLIES, prec::IMPLIES),
                    "|" if logic => (ProofPath::OR, prec::OR),
                    "&" if logic => (ProofPath::AND, prec::AND),
                    "==" | "<" | "<=" if logic => (self.text, prec::COMPARE),
                    "≤" if logic => ("<=", prec::COMPARE),
                    "+" | "-" | "⊔" => (self.text, prec::ADD),
                    "*" | "/" | "%" | "⊓" => (self.text, prec::MUL),
                    _ => ("", 0),
                };
                // Only implication associates to the right.
                if level > 0
                    && !matches!(pending.last(), Some(Pending::Operator(_, top))
                        if *top > level || (*top == level && op != ProofPath::IMPLIES))
                {
                    pending.push(Pending::Operator(
                        ProofPath {
                            text: op.into(),
                            token: self.next - 1,
                            arity: 2,
                        },
                        level,
                    ));
                    let symbol = self.text;
                    self.advance();
                    if matches!(symbol, "&" | "|") {
                        self.expect(symbol)?;
                    } else if op == ProofPath::IFF {
                        self.expect("->")?;
                    }
                    if matches!(op, ProofPath::IMPLIES | ProofPath::IFF) {
                        self.marked = self.next - 1;
                        ensure!(
                            !matches!(
                                self.text,
                                "" | "{" | "}" | ")" | "," | ":=" | "requires" | "ensures"
                            ) && (self.text != "by"
                                || self.bound.contains("by")
                                || scoped.contains("by")),
                            "expected a proposition after {}",
                            if op == ProofPath::IFF { "<->" } else { "->" }
                        );
                    }
                    continue 'operand;
                }
                if self.text == ","
                    && let Some(Pending::Open(head, _)) = pending.last_mut()
                {
                    if head.is_none() {
                        *head = Some(ProofPath {
                            text: ProofPath::PAIR.into(),
                            token: self.next - 1,
                            arity: 2,
                        });
                    }
                    self.advance();
                    continue 'operand;
                }
                let op = match pending.pop() {
                    Some(Pending::Operator(mut op, _)) => {
                        if op.closure_parameter().is_some() || op.is_quantifier() {
                            scoped.pop();
                        }
                        if op.text == "!" {
                            roots.push(nodes.len());
                            nodes.push(Some((
                                ProofPath {
                                    text: ProofPath::FALSE.into(),
                                    token: op.token,
                                    arity: 0,
                                },
                                Vec::new(),
                            )));
                            op.text = ProofPath::IMPLIES.into();
                            op.arity = 2;
                        }
                        op
                    }
                    Some(Pending::Open(head, base)) => {
                        self.expect(")")?;
                        let Some(mut call) = head else { continue };
                        if call.is_quantifier() {
                            scoped.pop();
                        }
                        call.arity = roots.len() - base;
                        ensure!(
                            call.text != ProofPath::PAIR || call.arity == 2,
                            "expected two components of a pair"
                        );
                        call
                    }
                    None => break 'operand,
                };
                let children = roots.split_off(roots.len() - op.arity);
                roots.push(nodes.len());
                nodes.push(Some((op, children)));
            }
        }
        let mut terms = Vec::with_capacity(nodes.len());
        while let Some(i) = roots.pop() {
            let (head, children) = nodes[i].take().expect("unique expression node");
            terms.push(head);
            roots.extend(children.into_iter().rev());
        }
        Ok(terms)
    }

    // Keep each clause grouped. The prefix tree of (P && Q) && R starts
    // with the last conjunction, then the first, followed by P, Q and R.
    fn conclusion(&mut self, multiple: bool) -> Result<Vec<ProofPath>> {
        let mut terms = self.parse_expression(None, ExpressionKind::Proposition)?;
        let mut conjunctions = Vec::new();
        while multiple && self.text == "ensures" {
            conjunctions.push(ProofPath {
                text: ProofPath::AND.into(),
                token: self.next - 1,
                arity: 2,
            });
            self.advance();
            terms.extend(self.parse_expression(None, ExpressionKind::Proposition)?);
            ensure!(
                terms.len() + conjunctions.len() <= crate::kernel::TERM_LIMIT,
                "proof term limit exceeded"
            );
        }
        if conjunctions.is_empty() {
            return Ok(terms);
        }
        conjunctions.reverse();
        conjunctions.append(&mut terms);
        Ok(conjunctions)
    }

    fn proposition(&mut self, locals: Option<&IndexMap<&str, Domain>>) -> Result<Vec<ProofPath>> {
        let mut terms = self.parse_expression(None, ExpressionKind::Proposition)?;
        self.check_proposition(&mut terms, locals)?;
        Ok(terms)
    }

    // Comparisons and predicate arguments contain data. Check proposition leaves
    // against the available propositions before handing it to the kernel.
    fn check_proposition(
        &mut self,
        terms: &mut [ProofPath],
        locals: Option<&IndexMap<&str, Domain>>,
    ) -> Result<()> {
        #[derive(Clone, Copy)]
        enum Position {
            Formula(usize),
            EqualityOperand(usize),
            Data,
        }
        use Position::*;
        let mut pending = vec![Formula(0)];
        let mut quantified = Vec::new();
        let mut terms = terms.iter_mut().peekable();
        while let Some(part) = terms.next() {
            while quantified
                .last()
                .is_some_and(|(end, _)| *end == pending.len())
            {
                quantified.pop();
            }
            self.marked = part.token;
            let position = pending.pop().context("unexpected proposition argument")?;
            let depth = match position {
                Formula(depth) => Some(depth),
                EqualityOperand(depth) if part.is_prop_operand() => Some(depth),
                _ => None,
            };
            let Some(depth) = depth else {
                // Membership can itself be an operand of equality in Prop.
                if part.text == ProofPath::MEMBER {
                    ensure!(part.arity == 2, "member expects an element and a set");
                } else {
                    ensure!(!part.is_formula(), "expected a data term");
                }
                // A higher-order argument can return Prop. Check logical
                // syntax in the body and let the expected domain decide
                // whether the predicate fits this application.
                if part.closure_parameter().is_some()
                    && terms.peek().is_some_and(|p| p.is_formula())
                {
                    pending.push(Formula(0));
                } else {
                    pending.extend(std::iter::repeat_n(Data, part.arity));
                }
                continue;
            };
            ensure!(depth <= 64, "too many nested implications or connectives");
            let bound = self.bound.contains(part.text.as_str())
                || quantified.iter().any(|(_, name)| *name == part.text);
            if !bound {
                part.normalize_formula_head();
            }
            if part.is_quantifier() {
                ensure!(part.arity == 3, "expected one quantifier body");
                let variable = terms.next().context("missing quantifier binder")?;
                quantified.push((pending.len(), variable.text.clone()));
                let domain = terms.peek().context("missing quantifier domain")?;
                pending.extend([
                    Formula(depth + 1),
                    if domain.is_proof_domain() {
                        Formula(depth + 1)
                    } else {
                        Data
                    },
                ]);
            } else if part.is_binary_logic() {
                ensure!(part.arity == 2, "expected two propositions");
                pending.extend([Formula(depth + 1); 2]);
            } else if part.text == "==" {
                ensure!(part.arity == 2, "expected two equality operands");
                pending.extend([EqualityOperand(depth + 1); 2]);
            } else if part.text == ProofPath::PERM {
                ensure!(part.arity == 2, "List::Perm expects two lists");
                pending.extend([Data; 2]);
            } else if part.text == "Set::Nonempty" {
                ensure!(part.arity == 1, "Set::Nonempty expects one set");
                pending.push(Data);
            } else if part.is_set_relation() || matches!(part.text.as_str(), "<" | "<=") {
                ensure!(part.arity == 2, "expected two arguments to set relation");
                pending.extend([Data; 2]);
            } else if part.arity > 0 {
                // Check the arity against the local or imported predicate type.
                pending.extend(std::iter::repeat_n(Data, part.arity));
            } else {
                if matches!(part.text.as_str(), ProofPath::TRUE | ProofPath::FALSE) {
                    continue;
                }
                if let Some(locals) = locals {
                    proposition_index(locals, &part.text)?;
                } else if depth > 0 {
                    ensure!(
                        self.bound.contains(part.text.as_str()),
                        "unknown proposition {}",
                        part.text
                    );
                }
            }
        }
        ensure!(pending.is_empty(), "missing proposition");
        Ok(())
    }
}

// Locals use declaration order until the entire statement has been read.
// A hypothesis's domain sees only earlier binders, unlike the final goal.
#[derive(Clone, Copy)]
enum Domain {
    Prop,
    Proposition(usize),
}

fn proposition_index(locals: &IndexMap<&str, Domain>, symbol: &str) -> Result<usize> {
    let (index, _, domain) = locals
        .get_full(symbol)
        .with_context(|| format!("unknown proposition {symbol}"))?;
    ensure!(
        matches!(domain, Domain::Prop),
        "{symbol} is not a proposition"
    );
    Ok(index)
}

#[derive(Clone)]
enum Evidence {
    Local(usize),
    Strategy(String),
}

/// A local can be submitted only to the exact declaration that lent it.
#[derive(Clone, Copy)]
pub struct Local<'g> {
    scope: &'g IndexMap<&'g str, Domain>,
    index: usize,
}

impl Local<'_> {
    /// Only meaningful within the current goal.
    pub fn index(self) -> usize {
        self.index
    }
}

#[derive(Clone)]
pub struct Proof<'a> {
    name: &'a str,
    locals: IndexMap<&'a str, Domain>,
    goal: usize,
    evidence: Evidence,
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct ProofPath {
    pub text: String,
    pub token: usize,
    pub arity: usize,
}

impl ProofPath {
    /// All decimal literals from two upwards share a single Nat → R operation.
    /// Zero and one can be supplied independently of this operation.
    pub const CAST_LITERAL: &'static str = "2+";

    pub fn operator_key(text: &str) -> &str {
        if text.as_bytes().first().is_some_and(u8::is_ascii_digit)
            && !matches!(text.trim_start_matches('0'), "" | "1")
            && text.bytes().all(|b| b.is_ascii_digit())
        {
            Self::CAST_LITERAL
        } else {
            text
        }
    }

    pub const IMPLIES: &'static str = "=>";
    pub(crate) const TRUE: &'static str = "#True";
    pub(crate) const FALSE: &'static str = "#False";
    const AND: &'static str = "&&";
    const OR: &'static str = "||";
    const IFF: &'static str = "<=>";
    pub(crate) const FUNCTION: &'static str = "#function";
    pub fn arrow(token: usize) -> Self {
        Self {
            text: Self::FUNCTION.into(),
            token,
            arity: 2,
        }
    }

    fn predicate(token: usize, arity: usize) -> Self {
        Self {
            text: Self::PREDICATE.into(),
            token,
            arity,
        }
    }

    fn normalize_formula_head(&mut self) {
        match self.text.as_str() {
            "implies" => self.text = ProofPath::IMPLIES.into(),
            "numElts" => self.text = ProofPath::COUNT.into(),
            "equinum" => self.text = ProofPath::EQUINUM.into(),
            "member" => self.text = ProofPath::MEMBER.into(),
            "subset" => self.text = ProofPath::SUBSET.into(),
            "iff" => self.text = ProofPath::IFF.into(),
            "True" => self.text = ProofPath::TRUE.into(),
            "False" => self.text = ProofPath::FALSE.into(),
            _ => (),
        }
    }

    pub fn bind_nat_fold(&mut self, path: &str) {
        self.text = format!("#natFold:{path}");
    }

    pub fn bind_nat_tail(&mut self, path: &str) {
        self.text = format!("#natTail:{path}");
    }

    pub(crate) fn nat_definition(&self) -> Option<(&str, usize)> {
        self.text
            .strip_prefix("#natFold:")
            .map(|name| (name, 1))
            .or_else(|| self.text.strip_prefix("#natTail:").map(|name| (name, 2)))
    }

    pub fn closure(name: &str, token: usize) -> Self {
        Self {
            text: format!("#lambda:{name}"),
            token,
            arity: 1,
        }
    }

    pub fn closure_parameter(&self) -> Option<&str> {
        self.text.strip_prefix("#lambda:")
    }
    pub(crate) const PREDICATE: &'static str = "#predicate";
    pub(crate) const FORALL: &'static str = "#forall";
    pub(crate) const STRICT_FORALL: &'static str = "#strictForall";
    pub(crate) const EXISTS: &'static str = "#exists";

    pub const PRODUCT: &'static str = "#Prod";
    pub const PAIR: &'static str = "#pair";
    /// Resolution requests the carrier of a comparison from the live goal.
    /// Only data arguments may be omitted in the resulting application.
    pub const COMPARISON_DOMAIN: &'static str = "#comparisonDomain";
    pub const EQUALITY_DOMAIN: &'static str = "#equalityDomain";
    pub const HASH_DOMAIN: &'static str = "#hashDomain";
    pub const COMPARISON_OPERAND: &'static str = "#comparisonOperand";
    pub const MISSING_COMPARISON: &'static str = "#missingComparison:";
    pub fn is_instance_request(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::COMPARISON_DOMAIN | Self::EQUALITY_DOMAIN | Self::HASH_DOMAIN
        )
    }
    pub(crate) const SIGMA: &'static str = "#Sigma";
    pub const OPTION: &'static str = "#Option";
    pub const SUM: &'static str = "#Sum";
    pub const EXCEPT: &'static str = "#Except";
    pub const HASH_MAP: &'static str = "#HashMap";
    pub const HASH_SET: &'static str = "#HashSet";

    pub(crate) fn table_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "HashMap::empty" => "AirR.HashMap.empty",
            "HashMap::insert" => "AirR.HashMap.insert",
            "HashMap::erase" => "AirR.HashMap.erase",
            "HashMap::get" => "AirR.HashMap.get",
            "HashSet::empty" => "AirR.HashSet.empty",
            "HashSet::insert" => "AirR.HashSet.insert",
            "HashSet::erase" => "AirR.HashSet.erase",
            "HashSet::contains" => "AirR.HashSet.contains",
            "HashTable::matches" => "AirR.HashTable.matches",
            "HashTable::pick" => "AirR.HashTable.pick",
            _ => return None,
        })
    }

    pub(crate) fn uses_table(&self) -> bool {
        matches!(self.text.as_str(), Self::HASH_MAP | Self::HASH_SET)
            || self.table_operation().is_some()
    }

    pub(crate) fn mixed_hash(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "mixHash" => "mixHash",
            "List::hash" => "AirR.List.hash",
            "Option::hash" => "AirR.Option.hash",
            "Prod::hash" => "AirR.Prod.hash",
            _ => return None,
        })
    }

    pub(crate) fn word_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "UInt64::ofNat" => "AirR.UInt64.ofNat",
            "UInt64::toNat" => "AirR.UInt64.toNat",
            "UInt64::hash" => "AirR.UInt64.hash",
            "UInt64::beq" => "AirR.UInt64.beq",
            "UInt64::eq_of_toNat_eq" => "AirR.UInt64.eq_of_toNat_eq",
            "Bool::hash" => "AirR.Bool.hash",
            _ => return self.mixed_hash(),
        })
    }

    fn container(name: &str, token: usize) -> Option<Self> {
        let (marker, arity) = match name {
            "Set" => (Self::SET, 1),
            "List" => (Self::LIST, 1),
            "Array" => (Self::ARRAY, 1),
            "Vector" => (Self::VECTOR, 2),
            "Queue" => (Self::QUEUE, 1),
            "Cursor" => (Self::CURSOR, 2),
            "Slice" => (Self::SLICE, 1),
            s if s.starts_with('R') => (ranges::INTERVALS.iter().find(|r| r.name == s)?.marker, 1),
            "Option" => (Self::OPTION, 1),
            "Sum" => (Self::SUM, 2),
            "Except" => (Self::EXCEPT, 2),
            "HashMap" => (Self::HASH_MAP, 2),
            "HashSet" => (Self::HASH_SET, 1),
            _ => return None,
        };
        Some(Self {
            text: marker.into(),
            token,
            arity,
        })
    }

    pub(crate) fn is_container_type(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::LIST
                | Self::ARRAY
                | Self::VECTOR
                | Self::QUEUE
                | Self::CURSOR
                | Self::OPTION
                | Self::SUM
                | Self::EXCEPT
                | Self::SIGMA
                | Self::HASH_MAP
                | Self::HASH_SET
        ) || self.slice_family().is_some()
    }

    // Family and the type parameter supplied by the payload.
    pub(crate) fn branch_constructor(text: &str) -> Option<(&'static str, usize)> {
        Some(match text {
            "Sum::inl" => ("Sum", 0),
            "Sum::inr" => ("Sum", 1),
            "Except::error" => ("Except", 0),
            "Except::ok" => ("Except", 1),
            _ => return None,
        })
    }

    pub(crate) fn is_variant_term(&self) -> bool {
        matches!(self.text.as_str(), "Option::some" | "Option::none")
            || Self::branch_constructor(&self.text).is_some()
            || self.branch_operation().is_some()
            || self.option_operation().is_some()
    }

    pub(crate) fn branch_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "Sum::is_left" => "AirR.Sum.isLeft",
            "Sum::elim" => "AirR.Sum.elim",
            "Sum::map" => "AirR.Sum.map",
            "Except::map" => "AirR.Except.map",
            "Except::map_error" => "AirR.Except.mapError",
            "Except::bind" => "AirR.Except.bind",
            "Except::to_bool" => "AirR.Except.toBool",
            "Except::to_option" => "AirR.Except.toOption",
            _ => return None,
        })
    }

    pub(crate) fn option_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "Option::beq" => "AirR.Option.beq",
            "Option::getD" => "Option.getD",
            "Option::elim" => "Option.elim",
            "Option::map" => "Option.map",
            "Option::bind" => "Option.bind",
            _ => return None,
        })
    }

    // Even some(some(none)) has no information about its innermost type.
    pub(crate) fn needs_element_type(mut terms: &[Self]) -> bool {
        while let Some((head, rest)) = terms.split_first() {
            match (head.text.as_str(), head.arity) {
                ("Option::some", 1) => terms = rest,
                (name, 1) if Self::branch_constructor(name).is_some() => return true,
                (
                    "Option::none" | "List::nil" | "List::Perm::nil" | "Queue::empty"
                    | "HashMap::empty" | "HashSet::empty" | "Set::empty",
                    0,
                ) => return true,
                _ => break,
            }
        }
        false
    }

    pub(crate) fn is_sigma_term(&self) -> bool {
        matches!(
            self.text.as_str(),
            "Sigma::mk" | "Sigma::fst" | "Sigma::snd" | ".fst" | ".snd"
        )
    }

    pub const LIST: &'static str = "#List";
    pub const ARRAY: &'static str = "#Array";
    pub const VECTOR: &'static str = "#Vector";
    pub(crate) const PERM: &'static str = "List::Perm";

    pub const QUEUE: &'static str = "#Queue";
    pub const CURSOR: &'static str = "#Cursor";

    pub(crate) fn has_value_index(&self) -> bool {
        self.arity == 2 && matches!(self.text.as_str(), Self::VECTOR | Self::CURSOR)
    }

    pub(crate) fn queue_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "Queue::mk" => "Std.Queue.mk",
            "Queue::e_list" => "Std.Queue.eList",
            "Queue::d_list" => "Std.Queue.dList",
            "Queue::empty" => "AirR.Queue.empty",
            "Queue::is_empty" => "AirR.Queue.isEmpty",
            "Queue::enqueue" => "AirR.Queue.enqueue",
            "Queue::enqueue_all" => "AirR.Queue.enqueueAll",
            "Queue::dequeue_opt" => "AirR.Queue.dequeueOpt",
            "Queue::to_list" => "AirR.Queue.toList",
            "Queue::to_array" => "AirR.Queue.toArray",
            _ => return None,
        })
    }

    pub(crate) fn cursor_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "Cursor::mk" => "List.Cursor.mk",
            "Cursor::prefix" => "List.Cursor.prefix",
            "Cursor::suffix" => "List.Cursor.suffix",
            "Cursor::property" => "List.Cursor.property",
            "Cursor::at" => "AirR.Cursor.at",
            "Cursor::pos" => "AirR.Cursor.pos",
            "Cursor::current" => "AirR.Cursor.current",
            "Cursor::tail" => "AirR.Cursor.tail",
            _ => return None,
        })
    }

    pub(crate) fn vector_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "Vector::mk" => "Vector.mk",
            "Vector::to_array" => "Vector.toArray",
            "Vector::size_eq" => "Vector.size_toArray",
            "Vector::size" => "AirR.Vector.size",
            "Array::to_vector" => "AirR.Array.toVector",
            "Vector::get" => "AirR.Vector.get",
            "Vector::get_elem" => "AirR.Vector.getElem",
            "Vector::get_elem_opt" => "AirR.Vector.getElemOpt",
            "Vector::cast" => "AirR.Vector.cast",
            "Vector::pack" => "AirR.Vector.pack",
            "Vector::filter" => "AirR.Vector.filter",
            _ => return None,
        })
    }

    pub(crate) fn index_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "List::to_array" => "Array.mk",
            "Array::to_list" => "Array.toList",
            "Array::size" => "AirR.Array.size",
            "Array::push" => "AirR.Array.push",
            "Array::filter" => "AirR.Array.filter",
            "Array::extract" => "AirR.Array.extract",
            "Array::set" => "AirR.Array.set",
            "List::set" => "AirR.List.set",
            "Array::get_elem_opt" => "AirR.Array.getElemOpt",
            "Array::get_elem" => "AirR.Array.getElem",
            "List::get_elem_opt" => "AirR.List.getElemOpt",
            "List::get_elem" => "AirR.List.getElem",
            _ => return None,
        })
    }

    pub(crate) fn overloaded_index(&self) -> bool {
        matches!(
            self.text.as_str(),
            "GetElem::get_elem_opt" | "GetElem::get_elem"
        )
    }

    pub(crate) fn checked_read(&self) -> bool {
        matches!(
            self.text.as_str(),
            "GetElem::get_elem"
                | "List::get_elem"
                | "Cursor::current"
                | "Array::get_elem"
                | "Vector::get"
                | "Vector::get_elem"
        )
    }

    // The receiver is unknown until refinement. An Array read brings in
    // the corresponding List definition, so both candidates are available.
    pub(crate) fn index_dependency(&self) -> Option<&'static str> {
        match self.text.as_str() {
            "GetElem::get_elem" => Some("AirR.Array.getElem"),
            "GetElem::get_elem_opt" => Some("AirR.Array.getElemOpt"),
            _ => self.index_operation(),
        }
    }

    // These folds have their own checked definitions. Keep them distinct
    // from Lean's implementations, which can use different recursors.
    pub(crate) fn list_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "List::beq" => "AirR.List.beq",
            "List::reverse" => "AirR.List.reverse",
            "List::tail" => "AirR.List.tail",
            "List::take" => "AirR.List.take",
            "List::drop" => "AirR.List.drop",
            "List::foldl" => "AirR.List.foldl",
            "List::filter" => "AirR.List.filter",
            "List::keepIf" => "AirR.List.keepIf",
            "List::zip" => "AirR.List.zip",
            "List::sum" => "AirR.List.sum",
            "ToStream::to_stream" => "AirR.ToStream.toStream",
            "Stream::next_opt" => "AirR.Stream.nextOpt",
            "Iter::step" => "AirR.Iter.step",
            "Iter::select" => "AirR.Iter.select",
            "Iter::filter" => "AirR.Iter.filter",
            "Iter::map" => "AirR.Iter.map",
            "Iter::fold" => "AirR.Iter.fold",
            "Iter::fold_while" => "AirR.Iter.foldWhile",
            _ => return None,
        })
    }

    pub(crate) fn is_list_term(&self) -> bool {
        self.list_operation().is_some()
            || self.index_operation().is_some()
            || self.vector_operation().is_some()
            || self.queue_operation().is_some()
            || self.cursor_operation().is_some()
            || self.is_range_operation()
            || self.overloaded_index()
            || matches!(
                self.text.as_str(),
                "List::nil"
                    | "List::cons"
                    | "List::length"
                    | "List::append"
                    | "List::map"
                    | "List::Perm::nil"
                    | "List::Perm::cons"
                    | "List::Perm::swap"
                    | "List::Perm::trans"
            )
    }

    pub(crate) const FIN: &'static str = "#Fin";
    pub(crate) const INITIAL: &'static str = "#initial";

    pub(crate) fn is_refined(&self) -> bool {
        matches!(self.text.as_str(), Self::FIN | Self::INITIAL) || self.subtype_name().is_some()
    }

    /// Check the type constructors only. A bound is a term whose variables
    /// must be checked in the telescope of the binder that contains it.
    pub(crate) fn unknown_domain<'p>(
        mut domain: &'p [Self],
        generics: &[&str],
    ) -> Result<Option<&'p Self>> {
        while let Some((head, rest)) = domain.split_first() {
            if head.has_value_index() {
                let (element, size) = rest.split_at(Self::term_len(rest)?);
                if let Some(unknown) = Self::unknown_domain(element, generics)? {
                    return Ok(Some(unknown));
                }
                domain = &size[Self::term_len(size)?..];
                continue;
            }
            if matches!(head.text.as_str(), Self::FIN | Self::INITIAL) {
                ensure!(head.arity == 1, "expected a Nat bound");
                domain = &rest[Self::term_len(rest)?..];
                continue;
            }
            if head.instance_carrier().is_none()
                && !head.is_domain_marker()
                && !generics.contains(&head.text.as_str())
            {
                return Ok(Some(head));
            }
            domain = rest;
        }
        Ok(None)
    }

    pub(crate) fn is_proof_domain(&self) -> bool {
        matches!(self.text.as_str(), "==" | "<" | "<=")
    }

    pub(crate) fn subtype_name(&self) -> Option<&str> {
        self.text.strip_prefix("#subtype:")
    }

    pub fn is_pair_term(&self) -> bool {
        matches!(self.text.as_str(), Self::PAIR | ".0" | ".1")
    }

    pub(crate) fn is_partial_set_map(&self) -> bool {
        self.arity == 1 && matches!(self.text.as_str(), "image" | "inverse_image")
    }

    pub fn is_set_operation(&self) -> bool {
        matches!(
            self.text.as_str(),
            ".val"
                | ".property"
                | ".is_lt"
                | "Fin::mk"
                | "Subtype::mk"
                | "initial"
                | "union"
                | "singleton"
                | "insert"
                | "Set::range"
                | "Set::prod"
                | "inter"
                | "diff"
                | "symmDiff"
                | "Set::ite"
                | "compl"
                | "powerset"
                | "s_union"
                | "s_inter"
                | "inv"
                | "dom"
                | "ran"
                | "comp"
                | "extension"
                | "equiv_class"
                | "classes"
                | "graph"
                | "Function::id"
                | "Set::univ"
                | "Set::ofPred"
                | "Set::Mem"
                | "image"
                | "inverse_image"
                | "closed_supersets"
        )
    }

    pub(crate) const FAMILY: &'static str = "#family";
    pub(crate) const TYPE_PARAMETER: &'static str = "#type-parameter";
    pub(crate) const SET: &'static str = "#Set";
    pub(crate) const COUNT: &'static str = "#numElts";
    pub(crate) const EQUINUM: &'static str = "#equinum";
    pub(crate) const MEMBER: &'static str = "#member";
    pub(crate) const SUBSET: &'static str = "#subset";

    pub(crate) fn is_set_relation(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::MEMBER | Self::SUBSET | Self::COUNT | Self::EQUINUM | "Set::Nonempty"
        )
    }

    pub fn is_quantifier(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::FORALL | Self::STRICT_FORALL | Self::EXISTS
        )
    }

    pub fn argument_name(&self) -> Option<&str> {
        self.text.strip_prefix("#named:")
    }

    pub fn bind_source_function(&mut self, path: &str) {
        self.text = format!("#source:{path}");
    }

    pub(crate) fn source_function(&self) -> Option<&str> {
        self.text.strip_prefix("#source:")
    }

    /// Only the host can resolve a public definition from a proof package.
    pub fn bind_imported_definition(&mut self, path: &str) {
        self.text = format!("#definition:{path}");
    }

    pub(crate) fn imported_definition(&self) -> Option<&str> {
        self.text.strip_prefix("#definition:")
    }

    /// An imported class stays a single instance binder, preserving the
    /// identity of the witness passed to each imported projection.
    pub fn imported_class(&self) -> Option<&str> {
        self.text.strip_prefix("#class:")
    }

    pub fn bind_imported_class(&mut self, path: &str) {
        self.text = format!("#class:{path}");
    }

    /// Resolve an unqualified instance class only after checking imports.
    pub fn bind_native_class(&mut self) -> bool {
        let Some(path) = self.imported_class() else {
            return false;
        };
        let name = path.strip_prefix("std::proof::").unwrap_or(path);
        if !matches!(
            name,
            "LE" | "LT"
                | "Preorder"
                | "PartialOrder"
                | "SemilatticeSup"
                | "SemilatticeInf"
                | "Lattice"
                | "OrderTop"
                | "OrderBot"
                | "Mul"
                | "Add"
                | "One"
                | "Zero"
                | "Semigroup"
                | "AddSemigroup"
                | "CommMagma"
                | "AddCommMagma"
                | "CommSemigroup"
                | "AddCommSemigroup"
                | "MulOneClass"
                | "Sub"
                | "Neg"
                | "Div"
                | "Inv"
                | "ZPow"
                | "DivInvMonoid"
                | "InvolutiveInv"
                | "InvOneClass"
                | "DivInvOneMonoid"
                | "DivisionMonoid"
                | "CommMonoid"
                | "DivisionCommMonoid"
                | "Group"
                | "CommGroup"
                | "NSMul"
                | "ZSMul"
                | "AddMonoid"
                | "SubNegMonoid"
                | "InvolutiveNeg"
                | "NegZeroClass"
                | "SubNegZeroMonoid"
                | "SubtractionMonoid"
                | "AddGroup"
                | "AddCommGroup"
                | "AddCommMonoid"
                | "SubtractionCommMonoid"
                | "Monoid"
                | "NPow"
                | "SMul"
                | "SemigroupAction"
                | "MulAction"
                | "AddZeroClass"
                | "IsLeftCancelMul"
                | "IsRightCancelMul"
                | "IsLeftCancelAdd"
                | "IsRightCancelAdd"
                | "LeftDistribClass"
                | "RightDistribClass"
        ) {
            return false;
        }
        self.text = format!("#native-class:{name}");
        true
    }

    pub(crate) fn instance_class(&self) -> Option<&str> {
        self.imported_class()
            .or_else(|| self.text.strip_prefix("#native-class:"))
    }

    // The short forms infer the carrier, witness and endpoints from the
    // premises and result. Explicit field applications keep their arity.
    pub fn bind_order_law(&mut self) -> bool {
        if Self::order_projection(&self.text).is_none()
            && !matches!(self.text.as_str(), "lt_of_lt_of_le" | "lt_of_le_of_lt")
        {
            return false;
        }
        self.text.insert_str(0, "#order:");
        true
    }

    pub(crate) fn order_projection(name: &str) -> Option<(&'static str, usize)> {
        Some(match name {
            "le_rfl" => ("Preorder.le_refl", 3),
            "le_trans" => ("Preorder.le_trans", 5),
            "lt_iff_le_not_ge" => ("Preorder.lt_iff_le_not_ge", 4),
            "le_antisymm" => ("PartialOrder.le_antisymm", 4),
            "le_sup_left" => ("SemilatticeSup.le_sup_left", 4),
            "le_sup_right" => ("SemilatticeSup.le_sup_right", 4),
            "inf_le_left" => ("SemilatticeInf.inf_le_left", 4),
            "inf_le_right" => ("SemilatticeInf.inf_le_right", 4),
            "sup_le" => ("SemilatticeSup.sup_le", 5),
            "le_inf" => ("SemilatticeInf.le_inf", 5),
            _ => return None,
        })
    }

    pub fn native_projection(&self) -> Option<&'static str> {
        let path = self.text.strip_prefix("std::proof::").unwrap_or(&self.text);
        Some(match path {
            "LE::le" => "LE.le",
            "LT::lt" => "LT.lt",
            "GE::ge" => "GE.ge",
            "GT::gt" => "GT.gt",
            "Preorder::toLE" => "Preorder.toLE",
            "Preorder::toLT" => "Preorder.toLT",
            "Preorder::le_refl" => "Preorder.le_refl",
            "Preorder::le_trans" => "Preorder.le_trans",
            "Preorder::lt_iff_le_not_ge" => "Preorder.lt_iff_le_not_ge",
            "PartialOrder::toPreorder" => "PartialOrder.toPreorder",
            "PartialOrder::le_antisymm" => "PartialOrder.le_antisymm",
            "SemilatticeSup::toPartialOrder" => "SemilatticeSup.toPartialOrder",
            "SemilatticeSup::sup" => "SemilatticeSup.sup",
            "SemilatticeSup::le_sup_left" => "SemilatticeSup.le_sup_left",
            "SemilatticeSup::le_sup_right" => "SemilatticeSup.le_sup_right",
            "SemilatticeSup::sup_le" => "SemilatticeSup.sup_le",
            "SemilatticeInf::toPartialOrder" => "SemilatticeInf.toPartialOrder",
            "SemilatticeInf::inf" => "SemilatticeInf.inf",
            "SemilatticeInf::inf_le_left" => "SemilatticeInf.inf_le_left",
            "SemilatticeInf::inf_le_right" => "SemilatticeInf.inf_le_right",
            "SemilatticeInf::le_inf" => "SemilatticeInf.le_inf",
            "Lattice::toSemilatticeSup" => "Lattice.toSemilatticeSup",
            "Lattice::toSemilatticeInf" => "Lattice.toSemilatticeInf",
            "Lattice::inf" => "Lattice.inf",
            "Lattice::inf_le_left" => "Lattice.inf_le_left",
            "Lattice::inf_le_right" => "Lattice.inf_le_right",
            "Lattice::le_inf" => "Lattice.le_inf",
            "Top::top" => "Top.top",
            "Bot::bot" => "Bot.bot",
            "OrderTop::toTop" => "OrderTop.toTop",
            "OrderBot::toBot" => "OrderBot.toBot",
            "OrderTop::le_top" => "OrderTop.le_top",
            "OrderBot::bot_le" => "OrderBot.bot_le",
            "Mul::mul" => "Mul.mul",
            "Add::add" => "Add.add",
            "One::one" => "One.one",
            "Zero::zero" => "Zero.zero",
            "Semigroup::toMul" => "Semigroup.toMul",
            "Semigroup::mul_assoc" => "Semigroup.mul_assoc",
            "AddSemigroup::toAdd" => "AddSemigroup.toAdd",
            "AddSemigroup::add_assoc" => "AddSemigroup.add_assoc",
            "CommMagma::toMul" => "CommMagma.toMul",
            "CommMagma::mul_comm" => "CommMagma.mul_comm",
            "AddCommMagma::toAdd" => "AddCommMagma.toAdd",
            "AddCommMagma::add_comm" => "AddCommMagma.add_comm",
            "CommSemigroup::toSemigroup" => "CommSemigroup.toSemigroup",
            "CommSemigroup::mul_comm" => "CommSemigroup.mul_comm",
            "AddCommSemigroup::toAddSemigroup" => "AddCommSemigroup.toAddSemigroup",
            "AddCommSemigroup::add_comm" => "AddCommSemigroup.add_comm",
            "MulOneClass::toOne" => "MulOneClass.toOne",
            "MulOneClass::toMul" => "MulOneClass.toMul",
            "MulOneClass::one_mul" => "MulOneClass.one_mul",
            "MulOneClass::mul_one" => "MulOneClass.mul_one",
            "Sub::sub" => "Sub.sub",
            "Neg::neg" => "Neg.neg",
            "Div::div" => "Div.div",
            "Inv::inv" => "Inv.inv",
            "ZPow::zpow" => "ZPow.zpow",
            "DivInvMonoid::toMonoid" => "DivInvMonoid.toMonoid",
            "DivInvMonoid::toInv" => "DivInvMonoid.toInv",
            "DivInvMonoid::toDiv" => "DivInvMonoid.toDiv",
            "DivInvMonoid::toZPow" => "DivInvMonoid.toZPow",
            "DivInvMonoid::div_eq_mul_inv" => "DivInvMonoid.div_eq_mul_inv",
            "InvolutiveInv::toInv" => "InvolutiveInv.toInv",
            "InvolutiveInv::inv_inv" => "InvolutiveInv.inv_inv",
            "InvOneClass::toOne" => "InvOneClass.toOne",
            "InvOneClass::toInv" => "InvOneClass.toInv",
            "InvOneClass::inv_one" => "InvOneClass.inv_one",
            "DivInvOneMonoid::toDivInvMonoid" => "DivInvOneMonoid.toDivInvMonoid",
            "DivInvOneMonoid::toInvOneClass" => "DivInvOneMonoid.toInvOneClass",
            "DivInvOneMonoid::inv_one" => "DivInvOneMonoid.inv_one",
            "DivisionMonoid::toDivInvMonoid" => "DivisionMonoid.toDivInvMonoid",
            "DivisionMonoid::toInvolutiveInv" => "DivisionMonoid.toInvolutiveInv",
            "DivisionMonoid::inv_inv" => "DivisionMonoid.inv_inv",
            "DivisionMonoid::mul_inv_rev" => "DivisionMonoid.mul_inv_rev",
            "DivisionMonoid::inv_eq_of_mul" => "DivisionMonoid.inv_eq_of_mul",
            "CommMonoid::toMonoid" => "CommMonoid.toMonoid",
            "CommMonoid::toCommSemigroup" => "CommMonoid.toCommSemigroup",
            "CommMonoid::mul_comm" => "CommMonoid.mul_comm",
            "DivisionCommMonoid::toDivisionMonoid" => "DivisionCommMonoid.toDivisionMonoid",
            "DivisionCommMonoid::toCommMonoid" => "DivisionCommMonoid.toCommMonoid",
            "DivisionCommMonoid::mul_comm" => "DivisionCommMonoid.mul_comm",
            "Group::toDivInvMonoid" => "Group.toDivInvMonoid",
            "Group::toDivisionMonoid" => "Group.toDivisionMonoid",
            "Group::inv_mul_cancel" => "Group.inv_mul_cancel",
            "CommGroup::toGroup" => "CommGroup.toGroup",
            "CommGroup::toCommMonoid" => "CommGroup.toCommMonoid",
            "CommGroup::toDivisionCommMonoid" => "CommGroup.toDivisionCommMonoid",
            "CommGroup::mul_comm" => "CommGroup.mul_comm",
            "NSMul::nsmul" => "NSMul.nsmul",
            "ZSMul::zsmul" => "ZSMul.zsmul",
            "AddMonoid::toZero" => "AddMonoid.toZero",
            "AddMonoid::toAdd" => "AddMonoid.toAdd",
            "AddMonoid::toNSMul" => "AddMonoid.toNSMul",
            "AddMonoid::toAddSemigroup" => "AddMonoid.toAddSemigroup",
            "AddMonoid::toAddZeroClass" => "AddMonoid.toAddZeroClass",
            "AddMonoid::add_assoc" => "AddMonoid.add_assoc",
            "AddMonoid::add_zero" => "AddMonoid.add_zero",
            "AddMonoid::zero_add" => "AddMonoid.zero_add",
            "AddMonoid::nsmul_succ" => "AddMonoid.nsmul_succ",
            "AddMonoid::nsmul_zero" => "AddMonoid.nsmul_zero",
            "SubNegMonoid::toAddMonoid" => "SubNegMonoid.toAddMonoid",
            "SubNegMonoid::toNeg" => "SubNegMonoid.toNeg",
            "SubNegMonoid::toSub" => "SubNegMonoid.toSub",
            "SubNegMonoid::toZSMul" => "SubNegMonoid.toZSMul",
            "SubNegMonoid::sub_eq_add_neg" => "SubNegMonoid.sub_eq_add_neg",
            "InvolutiveNeg::toNeg" => "InvolutiveNeg.toNeg",
            "InvolutiveNeg::neg_neg" => "InvolutiveNeg.neg_neg",
            "NegZeroClass::toZero" => "NegZeroClass.toZero",
            "NegZeroClass::toNeg" => "NegZeroClass.toNeg",
            "NegZeroClass::neg_zero" => "NegZeroClass.neg_zero",
            "SubNegZeroMonoid::toSubNegMonoid" => "SubNegZeroMonoid.toSubNegMonoid",
            "SubNegZeroMonoid::toNegZeroClass" => "SubNegZeroMonoid.toNegZeroClass",
            "SubNegZeroMonoid::neg_zero" => "SubNegZeroMonoid.neg_zero",
            "SubtractionMonoid::toSubNegMonoid" => "SubtractionMonoid.toSubNegMonoid",
            "SubtractionMonoid::toInvolutiveNeg" => "SubtractionMonoid.toInvolutiveNeg",
            "SubtractionMonoid::neg_neg" => "SubtractionMonoid.neg_neg",
            "SubtractionMonoid::neg_eq_of_add" => "SubtractionMonoid.neg_eq_of_add",
            "SubtractionMonoid::neg_add_rev" => "SubtractionMonoid.neg_add_rev",
            "AddCommSemigroup::toAddCommMagma" => "AddCommSemigroup.toAddCommMagma",
            "AddCommMonoid::toAddMonoid" => "AddCommMonoid.toAddMonoid",
            "AddCommMonoid::toAddCommSemigroup" => "AddCommMonoid.toAddCommSemigroup",
            "AddCommMonoid::add_comm" => "AddCommMonoid.add_comm",
            "SubtractionCommMonoid::toSubtractionMonoid" => {
                "SubtractionCommMonoid.toSubtractionMonoid"
            }
            "SubtractionCommMonoid::toAddCommMonoid" => "SubtractionCommMonoid.toAddCommMonoid",
            "SubtractionCommMonoid::add_comm" => "SubtractionCommMonoid.add_comm",
            "AddCommGroup::toAddGroup" => "AddCommGroup.toAddGroup",
            "AddCommGroup::toAddCommMonoid" => "AddCommGroup.toAddCommMonoid",
            "AddCommGroup::toDivisionAddCommMonoid" => "AddCommGroup.toDivisionAddCommMonoid",
            "AddCommGroup::add_comm" => "AddCommGroup.add_comm",
            "AddGroup::toSubtractionMonoid" => "AddGroup.toSubtractionMonoid",
            "AddGroup::toSubNegMonoid" => "AddGroup.toSubNegMonoid",
            "AddGroup::neg_add_cancel" => "AddGroup.neg_add_cancel",
            "NPow::npow" => "NPow.npow",
            "SMul::smul" => "SMul.smul",
            "SemigroupAction::toSMul" => "SemigroupAction.toSMul",
            "SemigroupAction::mul_smul" => "SemigroupAction.mul_smul",
            "MulAction::toSemigroupAction" => "MulAction.toSemigroupAction",
            "MulAction::one_smul" => "MulAction.one_smul",
            "Monoid::toNPow" => "Monoid.toNPow",
            "Monoid::toOne" => "Monoid.toOne",
            "Monoid::toMul" => "Monoid.toMul",
            "Monoid::toSemigroup" => "Monoid.toSemigroup",
            "Monoid::toMulOneClass" => "Monoid.toMulOneClass",
            "Monoid::npow_zero" => "Monoid.npow_zero",
            "Monoid::npow_succ" => "Monoid.npow_succ",
            "Monoid::mul_assoc" => "Monoid.mul_assoc",
            "Monoid::one_mul" => "Monoid.one_mul",
            "Monoid::mul_one" => "Monoid.mul_one",
            "AddZeroClass::toZero" => "AddZeroClass.toZero",
            "AddZeroClass::toAdd" => "AddZeroClass.toAdd",
            "AddZeroClass::zero_add" => "AddZeroClass.zero_add",
            "AddZeroClass::add_zero" => "AddZeroClass.add_zero",
            "IsLeftCancelMul::mul_left_cancel" => "IsLeftCancelMul.mul_left_cancel",
            "IsRightCancelMul::mul_right_cancel" => "IsRightCancelMul.mul_right_cancel",
            "IsLeftCancelAdd::add_left_cancel" => "IsLeftCancelAdd.add_left_cancel",
            "IsRightCancelAdd::add_right_cancel" => "IsRightCancelAdd.add_right_cancel",
            "LeftDistribClass::left_distrib" => "LeftDistribClass.left_distrib",
            "RightDistribClass::right_distrib" => "RightDistribClass.right_distrib",
            _ => return None,
        })
    }

    pub(crate) fn builtin_application(&self) -> Option<&'static str> {
        match self.text.as_str() {
            "#pow" => Some("NPow.npow"),
            "#smul" => Some("SMul.smul"),
            "Set::ofPred" => Some("Set.ofPred"),
            "Set::Mem" => Some("Set.Mem"),
            _ => self.native_projection(),
        }
    }

    pub(crate) fn is_equality_rule(&self) -> bool {
        matches!(self.text.as_str(), "Eq::symm" | "Eq::trans")
    }

    /// The host resolves the trait in the declaring module before building
    /// the proof environment. The kernel only receives ordinary binders.
    pub fn instance_trait(&self) -> Option<&str> {
        self.text.strip_prefix("#instance:")
    }

    /// Proof domains accepted alongside declared type parameters in instances.
    pub fn instance_carrier(&self) -> Option<&'static str> {
        match self.text.as_str() {
            "Bool" => Some("Bool"),
            "UInt64" => Some("UInt64"),
            "Nat" => Some("Nat"),
            "Int" => Some("Int"),
            "Real" => Some("Real"),
            _ => None,
        }
    }

    fn instance(mut self, carrier: impl IntoIterator<Item = Self>) -> Vec<Self> {
        self.text = format!("#instance:{}", self.text);
        self.arity = 1;
        std::iter::once(self).chain(carrier).collect()
    }

    pub fn forall(token: usize) -> Self {
        Self {
            text: Self::FORALL.into(),
            arity: 3,
            token,
        }
    }

    pub fn exists(token: usize) -> Self {
        Self {
            text: Self::EXISTS.into(),
            arity: 3,
            token,
        }
    }

    pub fn is_rewrite_relation(&self) -> bool {
        matches!(self.text.as_str(), "==" | Self::IFF)
    }

    pub(crate) fn connective(&self) -> Option<&'static str> {
        match self.text.as_str() {
            Self::AND => Some("And"),
            Self::OR => Some("Or"),
            Self::IFF => Some("Iff"),
            _ => None,
        }
    }

    fn is_binary_logic(&self) -> bool {
        self.text == Self::IMPLIES || self.connective().is_some()
    }

    // Equality in Prop can compare membership with its defining formula.
    pub(crate) fn is_prop_operand(&self) -> bool {
        matches!(self.text.as_str(), Self::MEMBER | Self::SUBSET)
            || self.is_quantifier()
            || self.is_binary_logic()
    }

    pub fn is_domain_marker(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::FAMILY
                | Self::TYPE_PARAMETER
                | Self::PRODUCT
                | Self::SET
                | Self::FUNCTION
                | Self::PREDICATE
        ) || self.is_container_type()
            || self.is_refined()
    }

    pub fn is_formula(&self) -> bool {
        self.is_binary_logic()
            || self.is_quantifier()
            || self.is_set_relation()
            || matches!(
                self.text.as_str(),
                Self::TRUE | Self::FALSE | Self::PERM | "==" | "<" | "<="
            )
    }

    /// The arity and result of a fully applied local function. A higher-order
    /// parameter occupies just one input, regardless of its own arity.
    pub fn result_type(domain: &[Self]) -> Option<(usize, &Self)> {
        let (arity, result) = Self::result_domain(domain)?;
        let [head] = result else { return None };
        (head.arity == 0).then_some((arity, head))
    }

    /// Keep a structured result (such as Option<List<A>>) intact.
    pub fn result_domain(mut domain: &[Self]) -> Option<(usize, &[Self])> {
        let mut arity = 0;
        while let Some((head, rest)) = domain.split_first() {
            if head.text != Self::FUNCTION {
                return Some((arity, domain));
            }
            domain = &rest[Self::term_len(rest).ok()?..];
            arity += 1;
        }
        None
    }

    /// Length of the first complete prefix term, including all its arguments.
    pub fn term_len(input: &[Self]) -> Result<usize> {
        let mut remaining = 1usize;
        for (i, part) in input.iter().enumerate() {
            remaining = (remaining - 1)
                .checked_add(part.arity)
                .context("proof arity overflow")?;
            if remaining == 0 {
                return Ok(i + 1);
            }
        }
        anyhow::bail!("missing argument")
    }

    pub fn uses_real_library(&self) -> bool {
        self.text == "Real" || self.text.starts_with("Real::")
    }

    pub(crate) fn is_integer_term(&self) -> bool {
        matches!(
            self.text.as_str(),
            "#neg"
                | "Int::ofNat"
                | "Int::negSucc"
                | "Int::negOfNat"
                | "Int::neg"
                | "Int::sub"
                | "Int::abs"
                | "Int::subNatNat"
                | "Int::add"
                | "Int::mul"
        )
    }

    pub(crate) fn nat_binary_operation(&self) -> Option<&'static str> {
        match self.text.as_str() {
            "/" | "Nat::div" => Some("Nat.div"),
            "%" | "Nat::mod" => Some("Nat.mod"),
            "Nat::modCore" => Some("Nat.modCore"),
            "-" | "Nat::sub" => Some("Nat.sub"),
            _ => None,
        }
    }

    pub(crate) fn is_arithmetic_term(&self) -> bool {
        matches!(
            self.text.as_str(),
            "+" | "*" | "Nat::succ" | "Nat::Succ" | "Nat::zero" | "Nat::Zero"
        ) || self.nat_binary_operation().is_some()
    }

    fn arithmetic_layer(&self) -> Option<LibraryLayer> {
        use LibraryLayer::*;
        if self.is_range_operation() || self.slice_family().is_some() {
            return Some(match self.text.as_str() {
                "Range::size" | "Range::mem" => IntegerOrder,
                "Slice::slice" => Distributivity,
                _ => Logic,
            });
        }
        if self.queue_operation().is_some() || self.cursor_operation().is_some() {
            return Some(match self.text.as_str() {
                "Cursor::current" | "Cursor::tail" => Counting,
                "Cursor::at" => Order,
                _ => Logic,
            });
        }
        if self.index_dependency().is_some() || self.vector_operation().is_some() {
            return Some(match self.text.as_str() {
                "Array::filter" | "Vector::filter" => Distributivity,
                _ if self.checked_read() => Counting,
                _ => Logic,
            });
        }
        if self.uses_table() {
            return Some(Naturals);
        }
        if self.uses_real_library() {
            return Some(Real);
        }
        if self.nat_binary_operation().is_some()
            || self.text == "Int::sub"
            || self.mixed_hash().is_some()
        {
            return Some(IntegerOrder);
        }
        if self.is_integer_term() {
            return Some(Integers);
        }
        Some(match self.text.as_str() {
            "Int::natAbs" | "Int::toNat" => Integers,
            "UInt64"
            | "UInt64::hash"
            | "UInt64::toNat"
            | "UInt64::beq"
            | "UInt64::eq_of_toNat_eq" => Naturals,
            "UInt64::ofNat" | "Bool::hash" => IntegerOrder,
            "Bool::beq" | "Bool::false_ne_true" => Distributivity,
            "List::beq" | "Option::beq" | "Prod::beq" | "List::filter" | "List::keepIf"
            | "Bool::dichotomy" | "Sum::is_left" | "Except::to_bool" => Classical,
            "List::sum" => Integers,
            "Iter::select" | "Iter::filter" => Classical,
            "List::zip"
            | "ToStream::to_stream"
            | "Stream::next_opt"
            | "Iter::step"
            | "Iter::map"
            | "Iter::fold"
            | "Iter::fold_while" => Logic,
            "Nat::decEq" => Distributivity,
            "Nat::succ_mod_succ_eq_zero_iff"
            | "Nat::mod_two_eq_zero_or_one"
            | "Nat::mod_two_not_eq_zero"
            | "Int::le::dest"
            | "Int::lt::dest"
            | "Int::le::intro"
            | "Int::nonneg_or_nonneg_neg"
            | "Int::neg_add"
            | "Int::neg_neg"
            | "Int::add_left_cancel"
            | "Int::ofNat::inj"
            | "Int::mul_le_mul_of_nonneg_left"
            | "Int::negSucc_ne_zero"
            | "Int::subNatNat_add"
            | "Int::subNatNat_add_negSucc"
            | "Int::negOfNat_mul_ofNat"
            | "Int::negOfNat_mul_negSucc"
            | "Int::negSucc_mul_negOfNat"
            | "Int::ofNat_mul_negOfNat"
            | "Int::negOfNat_add"
            | "Int::ofNat_mul_subNatNat"
            | "Int::negSucc_mul_subNatNat"
            | "Int::negOfNat_eq_subNatNat_zero"
            | "Nat::modCore_lt"
            | "Nat::div_add_mod"
            | "Nat::mod_lt"
            | "Nat::mod_zero"
            | "Nat::div_zero"
            | "Int::pow"
            | "Int::add_zero"
            | "Int::add_comm"
            | "Int::add_assoc"
            | "Int::zero_mul"
            | "Int::one_mul"
            | "Int::mul_one"
            | "Int::pow_zero"
            | "Int::pow_succ"
            | "Int::natCast_succ"
            | "Int::sq_nonneg"
            | "Int::le_trans"
            | "Int::le_refl"
            | "Int::le_add_of_nonneg_right"
            | "Int::mul_le_mul_of_nonneg_right"
            | "Int::add_le_add_left"
            | "Int::le_of_lt"
            | "Int::le_of_mul_le_mul_right"
            | "Int::le_antisymm"
            | "Int::le_total"
            | "Int::mul_eq_zero" => IntegerOrder,
            // A bare rw(Nat::add_succ) reduces by definition.
            "Nat::add_succ" if self.arity != 0 => Inequalities,
            "Nat::le_trans"
            | "Nat::lt_or_eq_of_le"
            | "Nat::mul_lt_mul_of_pos_left"
            | "Nat::mul_le_mul_right"
            | "Nat::lt_of_le_of_lt"
            | "Nat::le_add_right"
            | "Nat::lt_add_of_pos_right"
            | "Nat::le_mul_of_pos_left"
            | "Nat::le_refl"
            | "Nat::le_succ_of_le"
            | "Nat::mul_le_mul"
            | "Nat::add_zero"
            | "Nat::le_mul_self"
            | "Nat::exists_eq_add_of_le"
            | "Nat::pow_one"
            | "Nat::zero_add" => Inequalities,
            "Nat::skipAt"
            | "Nat::zero_lt_succ"
            | "Nat::not_succ_le_zero"
            | "Nat::not_lt_zero"
            | "Nat::le_of_lt_succ"
            | "Nat::eq_zero_of_le_zero"
            | "Nat::skipAt_lt"
            | "Nat::skipAt_ne"
            | "Nat::skipAt_inj"
            | "Nat::skipAt_preimage" => Counting,
            "Nat::pow_succ"
            | "Nat::eq_or_lt_of_le"
            | "Nat::pos_of_ne_zero"
            | "Nat::pow_zero"
            | "Nat::mul_two"
            | "Nat::add_right_comm"
            | "Nat::succ_eq_add_one"
            | "Nat::mul_succ"
            | "Nat::succ_mul"
            | "Nat::add_mul"
            | "Nat::two_mul"
            | "Nat::add_comm"
            | "Nat::add_left_comm"
            | "Nat::mul_zero"
            | "Nat::one_mul"
            | "Nat::mul_one"
            | "Nat::sum_from_zero_base"
            | "Nat::sum_from_zero_step"
            | "Nat::succ::inj"
            | "Nat::succ_ne_zero"
            | "Nat::add_right_cancel"
            | "Nat::pow_two"
            | "Nat::add_one"
            | "Nat::succ_add"
            | "Nat::add_add_add_comm"
            | "Nat::pow"
            | "Nat::sum_from_zero" => Naturals,
            "Int::mul_add"
            | "Nat::beq"
            | "Nat::eq_of_beq_eq_true"
            | "Nat::ne_of_beq_eq_false"
            | "Nat::pred_succ" => Distributivity,
            "Nat::lt_of_succ_le" | "Nat::succ_le_of_lt" | "Int" | "Int::mul_assoc"
            | "Int::mul_comm" | "Nat::pred" | "Nat::mul_assoc" | "Nat::mul_comm"
            | "Nat::add_assoc" | "Nat::mul_add" => Integers,
            _ => return None,
        })
    }

    pub(crate) fn uses_arithmetic_library(&self) -> bool {
        self.arithmetic_layer().is_some()
    }

    pub(crate) fn uses_classical_library(&self) -> bool {
        matches!(
            self.text.as_str(),
            "Set::ext"
                | "funext"
                | "Classical::byContradiction"
                | "Classical::em"
                | "Classical::choose"
                | "Classical::choose_spec"
        )
    }

    /// Literal names available to mk_const without a project import.
    /// Instantiating a constant does not authorize its dependencies.
    pub fn is_builtin_constant(path: &str) -> bool {
        Self::constant_layer(path).is_some()
    }

    /// Built-in logical rules with the same argument inference as source apply.
    pub fn is_logic_lemma(path: &str) -> bool {
        matches!(
            path,
            "True::intro"
                | "And::intro"
                | "And::left"
                | "And::right"
                | "Or::inl"
                | "Or::inr"
                | "Or::elim"
                | "Iff::intro"
                | "Iff::mp"
                | "Iff::mpr"
                | "Iff::symm"
                | "Iff::trans"
                | "False::elim"
        )
    }

    fn constant_layer(path: &str) -> Option<LibraryLayer> {
        use LibraryLayer::*;
        Some(match path {
            "Or::elim" => Order,
            _ if Self::is_logic_lemma(path) => Logic,
            "And::rec" | "Or::rec" | "Iff::rec" | "Exists::rec" | "Subtype::rec"
            | "Subtype::mk" | "Subtype::val" | "Eq::rec" => Logic,
            "Eq::refl" | "Nat::succ" => Bare,
            "Classical::indefiniteDescription"
            | "funext"
            | "propext"
            | "Set::ofPred"
            | "Set::Mem" => Classical,
            "congrArg" => Order,
            "ite_eq_left" | "ite_eq_right" | "Nat::decLt" | "Nat::decLe" => Counting,
            "Bool" | "Bool::false" | "Bool::true" | "Bool::and" => Classical,
            "Int::rec" | "Int::ofNat" | "Int::negSucc" => Integers,
            _ => return None,
        })
    }

    /// Proof operations supplied by the checked Lean declarations.
    pub fn is_logic_rule(&self) -> bool {
        Self::is_builtin_constant(&self.text)
            || self.is_sigma_term()
            || self.is_variant_term()
            || self.is_list_term()
            || self.uses_classical_library()
            || (!matches!(self.text.as_str(), "Int" | "Real") && self.uses_arithmetic_library())
            || matches!(
                self.text.as_str(),
                ".val"
                    | ".property"
                    | ".is_lt"
                    | "Fin::mk"
                    | "Subtype::mk"
                    | "Subtype::ext"
                    | "congrFun"
                    | "congrArg"
                    | "numElts"
                    | "Eq::symm"
                    | "Eq::trans"
                    | "Set::empty"
                    | "Set::ofPred"
                    | "Set::Mem"
                    | "Iff::rfl"
                    | "Exists::intro"
                    | "Exists::elim"
            )
    }
}

pub struct ProofType<'a> {
    pub path: ProofPath,
    pub argument: Option<&'a str>,
    pub function_result: Option<ProofPath>,
}

pub enum EquationEvidence {
    Refl(Vec<ProofPath>),
    Apply(Vec<ProofPath>),
    Strategy(String),
}

pub struct Equation<'a> {
    pub name: &'a str,
    pub generic: Option<&'a str>,
    pub parameters: IndexMap<&'a str, ProofType<'a>>,
    pub lhs: Vec<ProofPath>,
    pub rhs: Vec<ProofPath>,
    pub evidence: EquationEvidence,
}

pub struct IndexedProof<'a> {
    pub name: &'a str,
    pub parameters: IndexMap<&'a str, ProofType<'a>>,
    pub target: Vec<ProofPath>,
    pub evidence: Vec<ProofPath>,
}

fn equality(lhs: Vec<ProofPath>, rhs: Vec<ProofPath>, token: usize) -> Vec<ProofPath> {
    let mut terms = vec![ProofPath {
        text: "==".into(),
        token,
        arity: 2,
    }];
    terms.extend(lhs);
    terms.extend(rhs);
    terms
}

#[derive(Clone, serde::Serialize)]
pub enum ClaimEvidence {
    Axiom,
    Term(Vec<ProofPath>),
    Strategy(String),
    /// Alternatives, each an ordered list of calls in prefix form.
    Steps(Vec<Vec<ProofCall>>),
}

impl ClaimEvidence {
    // Older sources proved member(x, Set::univ(A)) by reflexivity on x.
    // Keep that spelling for this direct goal only. The statement still
    // checks the element and its type, and the kernel checks True.intro.
    fn normalize_univ_refl(&mut self, goal: &[ProofPath]) {
        let [member, x, set, ty] = goal else { return };
        if member.text != ProofPath::MEMBER
            || x.arity != 0
            || set.text != "Set::univ"
            || set.arity != 1
            || ty.arity != 0
        {
            return;
        }
        let proof = match self {
            Self::Term(term) => term,
            Self::Steps(branches) => {
                let [steps] = branches.as_mut_slice() else {
                    return;
                };
                let [step] = steps.as_mut_slice() else { return };
                if step.action.text != "exact" || step.action.arity != 1 {
                    return;
                }
                &mut step.arguments
            }
            _ => return,
        };
        if let [refl, arg] = proof.as_mut_slice()
            && refl.text == "Eq::refl"
            && refl.arity == 1
            && arg.text == x.text
            && arg.arity == 0
        {
            refl.text = "True::intro".into();
            refl.arity = 0;
            proof.truncate(1);
        }
    }
}

#[derive(Clone, Default, serde::Serialize)]
pub struct ProofOperator {
    /// A local function name or a selection diagnostic for each type parameter.
    pub choices: Vec<Result<String, String>>,
    /// A local Nat declaration rules out a literal's default interpretation.
    pub nat_shadowed: bool,
}

pub type ProofOperators = std::collections::BTreeMap<&'static str, ProofOperator>;

/// Type is monomorphic by default. Each underscore binds a fresh universe.
/// A repeated name in Type(u) or Sort(u) refers to the same universe.
#[derive(Clone, PartialEq, Eq, serde::Serialize)]
pub enum ParameterSort {
    Fixed,
    Sort,
    Type,
    /// Positions bound as Type(_). All other positions use Sort(_).
    Mixed {
        types: Vec<usize>,
    },
    /// Universe indices in declaration order, including type families.
    Shared {
        types: Vec<usize>,
        levels: Vec<usize>,
    },
}

#[derive(Clone, Copy)]
struct SortSlot<'a> {
    is_type: bool,
    level: Option<&'a str>,
}

impl<'a> Tokens<'_, 'a> {
    fn sort_slot(&mut self, is_type: bool) -> Result<SortSlot<'a>> {
        self.expect("(")?;
        let level = if self.take("_") {
            None
        } else {
            Some(self.name()?)
        };
        self.expect(")")?;
        Ok(SortSlot { is_type, level })
    }

    fn type_parameter(&mut self, sorts: &mut Vec<SortSlot<'a>>) -> Result<Vec<ProofPath>> {
        let token = self.next - 1;
        let is_type = self.text == "Type";
        self.advance();
        sorts.push(self.sort_slot(is_type)?);
        Ok(vec![ProofPath {
            text: ProofPath::TYPE_PARAMETER.into(),
            token,
            arity: 0,
        }])
    }
}

impl ParameterSort {
    fn from_slots(slots: &[SortSlot<'_>]) -> Self {
        if slots.is_empty() {
            return Self::Fixed;
        }
        let mut names = HashMap::new();
        let mut types = Vec::new();
        let mut levels = Vec::new();
        let mut next = 0;
        for (i, slot) in slots.iter().enumerate() {
            if slot.is_type {
                types.push(i);
            }
            let level = slot
                .level
                .map_or(next, |name| *names.entry(name).or_insert(next));
            if level == next {
                next += 1;
            }
            levels.push(level);
        }
        // The declaration's universe telescope can differ from the order
        // of its type binders. Only a complete set of canonical labels
        // u_1 .. u_n specifies positions. Other names keep first-use order.
        if names.len() == next
            && next > 1
            && let Some(order) = Self::numbered_levels(&names)
            && !order.is_sorted()
        {
            for level in &mut levels {
                *level = order[*level];
            }
            return Self::Shared { types, levels };
        }
        if next < slots.len() {
            return Self::Shared { types, levels };
        }
        match types.len() {
            0 => Self::Sort,
            n if n == slots.len() => Self::Type,
            _ => Self::Mixed { types },
        }
    }

    fn numbered_levels(names: &HashMap<&str, usize>) -> Option<Vec<usize>> {
        let mut order = vec![0; names.len()];
        for i in 0..names.len() {
            let first = *names.get(format!("u_{}", i + 1).as_str())?;
            order[first] = i;
        }
        Some(order)
    }

    pub(crate) fn universe(&self, slot: usize) -> Result<usize> {
        match self {
            Self::Shared { levels, .. } => levels
                .get(slot)
                .copied()
                .filter(|&i| i < levels.len())
                .context("invalid universe slot"),
            _ => Ok(slot),
        }
    }

    pub(crate) fn is_type(&self, slot: usize) -> bool {
        match self {
            Self::Mixed { types } | Self::Shared { types, .. } => {
                types.binary_search(&slot).is_ok()
            }
            Self::Type => true,
            Self::Fixed | Self::Sort => false,
        }
    }
}

/// Data and proposition binders are kept in source order. The host resolves
/// global names before construction of the closed declaration.
#[derive(Clone, serde::Serialize)]
pub struct Claim<'a> {
    pub name: &'a str,
    pub generics: Vec<&'a str>,
    pub param_sort: ParameterSort,
    /// Positions of implicit value parameters in the source telescope.
    pub implicit: Vec<usize>,
    pub binders: Vec<(&'a str, Vec<ProofPath>)>,
    pub conclusion: Vec<ProofPath>,
    pub evidence: ClaimEvidence,
    /// Per-operator lookup by generic parameter slot. Explicit calls and
    /// operations on other types do not force a deferred selection error.
    #[serde(skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub operators: ProofOperators,
    /// Resolved source declarations, with each premise's family before its users.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub relations: Vec<(String, crate::ListPredicate)>,
    #[serde(skip_serializing_if = "std::collections::BTreeMap::is_empty")]
    pub functions: std::collections::BTreeMap<String, crate::SourceFunction>,
    /// Source tokens for appending a step, independent of proof identity.
    #[serde(skip)]
    pub script_ends: Vec<usize>,
}

impl<'a> Claim<'a> {
    /// A tactic can introduce a witness only when the outer goal is existential.
    pub fn is_existential(&self) -> bool {
        self.conclusion
            .first()
            .is_some_and(|p| p.text == ProofPath::EXISTS)
    }

    /// Reopen a proposition-only declaration with a new proof script.
    pub fn from_local(proof: &Proof<'a>, token: usize) -> Self {
        let atom = |text: &str| {
            vec![ProofPath {
                text: text.to_owned(),
                arity: 0,
                token,
            }]
        };
        let binders = proof
            .locals
            .iter()
            .map(|(&name, domain)| {
                let ty = match *domain {
                    Domain::Prop => "Prop",
                    Domain::Proposition(i) => proof.locals.get_index(i).unwrap().0,
                };
                (name, atom(ty))
            })
            .collect();
        Claim {
            name: proof.name,
            generics: vec![],
            param_sort: ParameterSort::Fixed,
            implicit: vec![],
            binders,
            conclusion: atom(proof.target_name()),
            evidence: ClaimEvidence::Steps(vec![vec![]]),
            operators: Default::default(),
            relations: Default::default(),
            functions: Default::default(),
            script_ends: vec![],
        }
    }

    /// Statements, local annotations and explicit proof terms all use the
    /// same library. Step names themselves belong to the host language.
    pub fn terms(&self) -> impl Iterator<Item = &ProofPath> {
        self.terms_and_layer().0
    }

    fn terms_and_layer(&self) -> (impl Iterator<Item = &ProofPath>, LibraryLayer) {
        let body = match &self.evidence {
            ClaimEvidence::Term(body) => body.as_slice(),
            _ => &[],
        };
        let branches = match &self.evidence {
            ClaimEvidence::Steps(branches) => branches.as_slice(),
            _ => &[],
        };
        fn collect<'a>(steps: &'a [ProofCall], calls: &mut Vec<&'a ProofCall>) {
            for step in steps {
                calls.push(step);
                if let StepKind::LetBy { steps, .. } = &step.kind {
                    collect(steps, calls);
                }
                if let StepKind::Split(split) = &step.kind {
                    for branch in &split.branches {
                        collect(&branch.steps, calls);
                    }
                }
            }
        }
        let mut calls = vec![];
        for branch in branches {
            collect(branch, &mut calls);
        }
        // Horner normalization emits Nat.mul_one and Nat.add_comm. The
        // same primitive can be invoked indirectly by a context callback.
        let implicit = if calls.iter().any(|call| {
            matches!(
                call.kind,
                StepKind::Context {
                    polynomial: true,
                    ..
                }
            )
        }) {
            LibraryLayer::Naturals
        } else {
            LibraryLayer::Bare
        };
        let mut implicit = implicit;
        for call in &calls {
            // Even a statement containing only equalities can use the
            // order laws when lattice decomposes a hypothesis.
            if matches!(call.kind, StepKind::Call) && call.action.text == "lattice" {
                implicit = implicit.max(LibraryLayer::Order);
            }
            // A selected occurrence cannot use the whole-goal reduction.
            if matches!(call.kind, StepKind::Rewrite { occ: Some(_), .. })
                && call.arguments.iter().any(|p| p.text == "Nat::add_succ")
            {
                implicit = implicit.max(LibraryLayer::Inequalities);
            }
            if let StepKind::Context { lemmas, .. } = &call.kind {
                for (_, _, name) in lemmas {
                    if let Some(layer) = ProofPath::constant_layer(name) {
                        implicit = implicit.max(layer);
                    }
                }
            }
        }
        let terms = self
            .binders
            .iter()
            .flat_map(|(_, ty)| ty)
            .chain(&self.conclusion)
            .chain(body)
            .chain(calls.into_iter().flat_map(|call| {
                let annotation = match &call.kind {
                    StepKind::Let(_, ty) | StepKind::LetBy { ty, .. } => ty.as_slice(),
                    _ => &[],
                };
                annotation.iter().chain(&call.arguments)
            }));
        (terms, implicit)
    }

    pub(crate) fn library_layer(&self) -> LibraryLayer {
        use LibraryLayer::*;
        let (terms, mut layer) = self.terms_and_layer();
        let mut integer = false;
        let mut order = false;
        // Generic subtraction, division and negation are dictionary projections.
        // Delay their arithmetic library request until we know whether the
        // claim also uses concrete numbers.
        let mut subtract = false;
        let mut divide = false;
        let mut negate = false;
        let mut concrete = false;
        let mut arithmetic = Bare;
        for p in terms {
            match p.text.as_str() {
                "#native-class:SubNegMonoid"
                | "#native-class:SubNegZeroMonoid"
                | "#native-class:SubtractionMonoid"
                | "#native-class:SubtractionCommMonoid"
                | "#native-class:AddCommGroup"
                | "#native-class:AddGroup" => {
                    subtract = true;
                    negate = true;
                }
                "#native-class:InvolutiveNeg"
                | "#native-class:NegZeroClass"
                | "#native-class:Neg" => negate = true,
                "#native-class:Sub" => subtract = true,
                "#native-class:Group"
                | "#native-class:CommGroup"
                | "#native-class:Div"
                | "#native-class:DivInvMonoid"
                | "#native-class:DivInvOneMonoid"
                | "#native-class:DivisionMonoid"
                | "#native-class:DivisionCommMonoid" => divide = true,
                "/" if divide => {
                    arithmetic = IntegerOrder;
                    continue;
                }
                "1" if divide => continue,
                "-" if subtract => {
                    arithmetic = IntegerOrder;
                    continue;
                }
                "#neg" if negate => {
                    arithmetic = arithmetic.max(Integers);
                    continue;
                }
                "Nat" | "Int" | "Real" => concrete = true,
                s if s.starts_with("Nat::")
                    || s.starts_with("Int::")
                    || (s != "0" && s.as_bytes().first().is_some_and(u8::is_ascii_digit)) =>
                {
                    concrete = true
                }
                _ => {}
            }
            integer |= p.text == "Int" || p.is_integer_term();
            order |= matches!(p.text.as_str(), "<" | "<=");
            let needed = if let Some(layer) = ProofPath::constant_layer(&p.text) {
                layer
            } else if p.native_projection().is_some()
                || matches!(
                    p.text.as_str(),
                    "#native-class:AddGroup"
                        | "#native-class:AddCommGroup"
                        | "#native-class:Group"
                        | "#native-class:CommGroup"
                )
            {
                Order
            } else if p.is_equality_rule() {
                // These two rules can be loaded on their own, without
                // introducing the local order classes into the proof.
                Bare
            } else if let Some(arithmetic) = p.arithmetic_layer() {
                arithmetic
            } else if p.uses_classical_library() {
                Classical
            } else if matches!(
                // A query may replace the proof step with a hole. Keep the
                // order lemmas available from the statement alone.
                p.text.as_str(),
                "<" | "<="
                    | ".property"
                    | "Subtype::ext"
                    | "congrArg"
                    | "congrFun"
                    | "Exists::elim"
                    | "Nat::lt_trans"
                    | "Nat::lt_of_lt_of_le"
            ) {
                Order
            } else if matches!(
                p.text.as_str(),
                ProofPath::TRUE
                    | ProofPath::FALSE
                    | ProofPath::EXISTS
                    | ProofPath::SET
                    | ProofPath::PRODUCT
                    | ProofPath::VECTOR
                    | ProofPath::QUEUE
                    | ProofPath::CURSOR
                    | ProofPath::SIGMA
                    | ProofPath::OPTION
                    | ProofPath::SUM
                    | ProofPath::EXCEPT
            ) || p.is_refined()
                || p.is_pair_term()
                || p.source_function().is_some()
                || p.text.starts_with("#native-class:")
                || p.is_set_operation()
                || p.is_set_relation()
                || p.connective().is_some()
                || (p.is_logic_rule() && !p.is_list_term())
            {
                Logic
            } else {
                Bare
            };
            layer = layer.max(needed);
        }
        if concrete {
            layer = layer.max(arithmetic);
        }
        if order && integer {
            layer.max(IntegerOrder)
        } else {
            layer
        }
    }

    pub fn uses_order(&self) -> bool {
        self.terms().any(|p| matches!(p.text.as_str(), "<" | "<="))
    }

    pub fn from_equation(eq: &Equation<'a>) -> Result<Self> {
        let mut binders = vec![];
        for (&key, ty) in &eq.parameters {
            ensure!(
                ty.argument.is_none() && ty.function_result.is_none(),
                "unsupported claim parameter"
            );
            binders.push((key, vec![ty.path.clone()]));
        }
        let evidence = match &eq.evidence {
            EquationEvidence::Apply(terms) => ClaimEvidence::Term(terms.clone()),
            EquationEvidence::Refl(term) => {
                let mut terms = vec![ProofPath {
                    text: "Eq::refl".into(),
                    token: term[0].token,
                    arity: 1,
                }];
                terms.extend(term.iter().cloned());
                ClaimEvidence::Term(terms)
            }
            EquationEvidence::Strategy(s) => ClaimEvidence::Strategy(s.clone()),
        };
        Ok(Self {
            name: eq.name,
            generics: eq.generic.into_iter().collect(),
            param_sort: ParameterSort::Fixed,
            implicit: vec![],
            binders,
            conclusion: equality(eq.lhs.clone(), eq.rhs.clone(), eq.lhs[0].token),
            evidence,
            operators: Default::default(),
            relations: Default::default(),
            functions: Default::default(),
            script_ends: vec![],
        })
    }
}

pub enum ProofSource<'a> {
    Claim(Claim<'a>),
    Local(Proof<'a>),
    Equation(Equation<'a>),
    Dependent(DependentEquation<'a>),
    Indexed(IndexedProof<'a>),
}

impl<'a> ProofSource<'a> {
    pub fn name(&self) -> &'a str {
        match self {
            Self::Claim(c) => c.name,
            Self::Local(p) => p.name(),
            Self::Equation(q) => q.name,
            Self::Dependent(q) => q.name,
            Self::Indexed(p) => p.name,
        }
    }
}

/// Indices refer to the caller's tokens, including intervening line breaks.
pub type ProofItem<'a> = ParsedProof<Proof<'a>>;

pub struct ParsedProof<P> {
    pub proof: P,
    pub name_token: usize,
    pub evidence_token: usize,
    pub consumed: usize,
}

#[derive(Debug)]
pub struct ProofError {
    pub token: usize,
    pub message: String,
}

/// Parse through the closing brace, leaving the enclosing grammar in charge
/// of item separators. The caller supplies its original, positioned tokens.
pub fn parse_proof<'a>(
    tokens: impl Iterator<Item = (Kind, &'a str)>,
) -> Result<ProofItem<'a>, ProofError> {
    let item = parse_proof_decl(tokens)?;
    let ProofSource::Local(proof) = item.proof else {
        return Err(ProofError {
            token: item.name_token,
            message: "data equations and indexed proofs require the AirR compiler (airr build --emit=proof-ir)".into(),
        });
    };
    Ok(ParsedProof {
        proof,
        name_token: item.name_token,
        evidence_token: item.evidence_token,
        consumed: item.consumed,
    })
}

pub fn parse_proof_decl<'a>(
    mut tokens: impl Iterator<Item = (Kind, &'a str)>,
) -> Result<ParsedProof<ProofSource<'a>>, ProofError> {
    let mut input = Tokens {
        iter: (&mut tokens as &mut dyn Iterator<Item = _>).peekable(),
        text: "",
        kind: Kind::End,
        next: 0,
        previous: 0,
        bound: IndexSet::new(),
        script_ends: vec![],
        marked: 0,
    };
    input.advance();
    parse(&mut input).map_err(|error| ProofError {
        token: input.marked,
        message: error.to_string(),
    })
}

fn parse<'a>(input: &mut Tokens<'_, 'a>) -> Result<ParsedProof<ProofSource<'a>>> {
    input.take("pub");
    let axiom = input.take("axiom");
    if !axiom {
        input.expect("proof")?;
    }
    input.expect("fn")?;
    let name = input.name()?;
    let name_token = input.marked;
    let mut generics = Vec::new();
    let mut bounds = Vec::new();
    let mut sorts = Vec::new();
    if input.take("<") {
        loop {
            let parameter = input.name()?;
            let token = input.marked;
            let mut polymorphic = false;
            if input.take(":") {
                if !axiom
                    && ((input.text == "Sort" && (generics.is_empty() || !sorts.is_empty()))
                        || (input.text == "fn" && !sorts.is_empty()))
                {
                    return input.dependent(name, name_token, parameter, generics, sorts);
                }
                if input.take("Type") {
                    if input.text == "(" {
                        ensure!(
                            !axiom && sorts.len() == generics.len(),
                            "expected Type(_) for all type parameters of a proof"
                        );
                        sorts.push(input.sort_slot(true)?);
                        polymorphic = true;
                    }
                } else {
                    ensure!(!axiom, "expected Type in an axiom declaration");
                    let class = input.path()?;
                    let carrier = ProofPath {
                        text: parameter.into(),
                        token,
                        arity: 0,
                    };
                    bounds.push((parameter, class.instance([carrier])));
                }
            }
            ensure!(
                sorts.is_empty() || polymorphic,
                "expected Type(_) for {parameter}"
            );
            ensure!(
                input.bound.insert(parameter),
                "duplicate type parameter {parameter}"
            );
            generics.push(parameter);
            if !input.take(",") {
                break;
            }
        }
        input.expect(">")?;
    }
    input.expect("(")?;
    parse_parameters(input, name, name_token, axiom, generics, sorts, bounds)
}

fn parse_parameters<'a>(
    input: &mut Tokens<'_, 'a>,
    name: &'a str,
    name_token: usize,
    axiom: bool,
    mut generics: Vec<&'a str>,
    mut sorts: Vec<SortSlot<'a>>,
    mut binders: Vec<(&'a str, Vec<ProofPath>)>,
) -> Result<ParsedProof<ProofSource<'a>>> {
    let generic = generics.first().copied();
    let leading = generics.len();
    let mut implicit = Vec::new();
    let mut locals = IndexMap::new();
    let mut parameters = IndexMap::new();
    let mut structured = !binders.is_empty() || generics.len() > 1 || !sorts.is_empty();
    while !input.take(")") {
        let first = input.name()?;
        let instance = first == "instance" && input.text != ":";
        let inferred = first == "implicit" && input.text != ":";
        let param = if inferred {
            implicit.push(binders.len());
            structured = true;
            input.name()?
        } else if instance {
            structured = true;
            input.name()?
        } else {
            first
        };
        ensure!(input.bound.insert(param), "duplicate parameter {param}");
        // A group such as `implicit a b: α` is a sequence of ordinary
        // binders. Never share a dependent domain across new locals.
        if !instance && !axiom && !sorts.is_empty() && input.kind == Kind::Name {
            let mut names = vec![param];
            while input.kind == Kind::Name {
                let next = input.name()?;
                ensure!(input.bound.insert(next), "duplicate parameter {next}");
                names.push(next);
            }
            input.expect(":")?;
            let ty = input.path()?;
            ensure!(
                generics.contains(&ty.text.as_str()),
                "expected a type parameter for grouped binders"
            );
            if inferred {
                implicit.extend(binders.len() + 1..binders.len() + names.len());
            }
            binders.extend(names.into_iter().map(|n| (n, vec![ty.clone()])));
            if input.take(",") {
                continue;
            }
            input.expect(")")?;
            break;
        }
        input.expect(":")?;
        if !instance && !axiom && matches!(input.text, "Type" | "Sort") {
            // Make the type available to subsequent domains without moving
            // its binder ahead of earlier value parameters.
            ensure!(
                sorts.len() == generics.len(),
                "expected a polymorphic proof signature"
            );
            structured = true;
            generics.push(param);
            binders.push((param, input.type_parameter(&mut sorts)?));
        } else if instance {
            ensure!(
                !axiom && (sorts.is_empty() || sorts.iter().any(|s| s.is_type)),
                "expected a Type parameter for a local instance"
            );
            let mut class = input.path()?;
            input.expect("<")?;
            let mut carrier = input.domain(0)?;
            if !sorts.is_empty() {
                if matches!(
                    class
                        .text
                        .strip_prefix("std::proof::")
                        .unwrap_or(&class.text),
                    "SMul" | "MulAction" | "SemigroupAction"
                ) {
                    input.expect(",")?;
                    carrier.extend(input.domain(0)?);
                    ensure!(
                        carrier.len() == 2,
                        "expected two type parameters for a scalar action"
                    );
                } else {
                    ensure!(
                        carrier.len() == 1,
                        "expected a type parameter for an imported instance"
                    );
                }
                ensure!(
                    carrier.iter().all(|t| t.arity == 0
                        && generics
                            .iter()
                            .position(|&s| s == t.text)
                            .is_some_and(|i| sorts[i].is_type)),
                    "expected a type parameter for an imported instance"
                );
                class.text = format!("#class:{}", class.text);
                class.arity = carrier.len();
            }
            for part in &carrier {
                ensure!(
                    matches!(
                        (part.text.as_str(), part.arity),
                        (ProofPath::LIST | ProofPath::OPTION, 1) | (ProofPath::PRODUCT, 2)
                    ) || part.arity == 0
                        && (part.instance_carrier().is_some()
                            || generics.contains(&part.text.as_str())),
                    "expected an instance type built from a declared type parameter, Nat, Int, Real, Bool, UInt64, List, Option or a pair, got {}",
                    part.text
                );
            }
            input.expect(">")?;
            let ty = if !sorts.is_empty() {
                std::iter::once(class).chain(carrier).collect()
            } else {
                class.instance(carrier)
            };
            binders.push((param, ty));
        } else if !axiom
            && !inferred
            && matches!(input.text, "forall" | "exists")
            && !input.bound.contains(input.text)
        {
            // A quantified premise can precede a later implicit parameter.
            // Keep its position instead of moving it into trailing requires.
            structured = true;
            binders.push((param, input.proposition(Some(&locals))?));
        } else if input.take("Prop") {
            binders.push((
                param,
                vec![ProofPath {
                    text: "Prop".into(),
                    token: input.next - 2,
                    arity: 0,
                }],
            ));
            locals.insert(param, Domain::Prop);
        } else {
            let function = input.take("fn");
            if function {
                input.expect("(")?;
            }
            let mut domain = input.domain(0)?;
            if function && domain.len() == 1 && input.text == ":" {
                structured = true;
                binders.push((param, input.named_function(domain.pop().unwrap())?));
                if input.take(",") {
                    continue;
                }
                input.expect(")")?;
                break;
            }
            let valid = ProofPath::unknown_domain(&domain, &generics)?.is_none();
            let path = domain.last().unwrap();
            let argument = if domain.len() == 1 && input.take("<") {
                let arg = input.name()?;
                ensure!(
                    Some(arg) == generic,
                    "expected the declared type parameter, got {arg}"
                );
                input.expect(">")?;
                Some(arg)
            } else {
                None
            };
            let multiple = function && input.text == ",";
            if function && !multiple {
                input.expect(")")?;
                input.expect("->")?;
            }
            if multiple {
                let token = path.token;
                let signature = input.function_type(domain, 0, token)?;
                ensure!(
                    argument.is_none()
                        && ProofPath::unknown_domain(&signature, &generics)?.is_none(),
                    "invalid function domain"
                );
                structured = true;
                binders.push((param, signature));
            } else if function && input.take("Prop") {
                ensure!(
                    argument.is_none() && valid,
                    "expected Nat, Int or the declared type parameter as predicate domain"
                );
                structured = true;
                let marker = ProofPath::predicate(path.token, 1);
                domain.insert(0, marker);
                binders.push((param, domain));
            } else if function
                && (domain.len() > 1
                    || path.is_refined()
                    || input.text == "Range"
                    || input.text == "Slice"
                    || ranges::INTERVALS.iter().any(|r| r.name == input.text)
                    || matches!(
                        input.text,
                        "(" | "Set"
                            | "List"
                            | "Array"
                            | "Vector"
                            | "Queue"
                            | "Cursor"
                            | "Sigma"
                            | "Option"
                            | "Sum"
                            | "Except"
                            | "HashMap"
                            | "HashSet"
                            | "Subtype"
                            | "Fin"
                            | "fn"
                    ))
            {
                ensure!(valid && argument.is_none(), "invalid function domain");
                structured = true;
                let token = path.token;
                domain.insert(0, ProofPath::arrow(token));
                domain.extend(input.domain(0)?);
                binders.push((param, domain));
            } else if let [head, element] = domain.as_slice()
                && head.text == ProofPath::LIST
                && Some(element.text.as_str()) == generic
            {
                // A plain equation can refer to an executable List<T> enum.
                // Keep its original path for the recursive-function checker.
                parameters.insert(
                    param,
                    ProofType {
                        path: ProofPath {
                            text: "List".into(),
                            token: head.token,
                            arity: 0,
                        },
                        argument: generic,
                        function_result: None,
                    },
                );
                binders.push((param, domain));
            } else if domain.len() > 1 || path.is_refined() || path.text == ProofPath::RANGE {
                ensure!(
                    !function && valid,
                    "expected Nat, Int or the declared type parameter as set element type"
                );
                structured = true;
                binders.push((param, domain));
            } else {
                let function_result = if function { Some(input.path()?) } else { None };
                let path = path.clone();
                structured |= matches!(path.text.as_str(), "Int" | "Real" | "Bool" | "UInt64")
                    && argument.is_none()
                    || function_result.as_ref().is_some_and(|result| {
                        result.uses_real_library() || result.text == "UInt64"
                    });
                if let Some(result) = &function_result {
                    domain.insert(0, ProofPath::arrow(path.token));
                    domain.push(result.clone());
                }
                binders.push((param, domain));
                parameters.insert(
                    param,
                    ProofType {
                        path,
                        argument,
                        function_result,
                    },
                );
            }
        }
        if !input.take(",") {
            input.expect(")")?;
            break;
        }
    }
    generics.truncate(leading);
    let param_sort = ParameterSort::from_slots(&sorts);
    structured |= (!locals.is_empty() && (generic.is_some() || !parameters.is_empty()))
        || (!parameters.is_empty() && input.text == "requires");
    while input.take("requires") {
        let hypothesis = input.name()?;
        ensure!(
            !input.bound.contains(hypothesis),
            "duplicate binding {hypothesis}"
        );
        input.expect(":")?;
        let domain = input.proposition(Some(&locals))?;
        if domain.len() == 1 && !domain[0].is_formula() {
            let ty = proposition_index(&locals, &domain[0].text)?;
            locals.insert(hypothesis, Domain::Proposition(ty));
        } else {
            structured = true;
        }
        input.bound.insert(hypothesis);
        binders.push((hypothesis, domain));
    }
    input.expect("ensures")?;
    let plain_data = parameters
        .values()
        .all(|p| p.argument.is_none() || p.path.text == "List");
    let mut conclusion = input.conclusion(!axiom)?;
    let head = &conclusion[0];
    // Constructors alone do not select the built-in List library. An
    // equation such as first(List::cons(x, xs), z) == x must resolve
    // the executable definition and its nominal family in the host.
    let data_call = generic.is_some()
        && head.text == "=="
        && conclusion[1..]
            .iter()
            .any(|p| p.arity > 0 && !p.is_logic_rule() && !input.bound.contains(p.text.as_str()));
    let logical = head.text == ProofPath::PERM
        || (head.arity > 0
            && head.text != "=="
            && (input.text == "by" || parameters.values().any(|p| p.path.text == "List")))
        || head.is_binary_logic()
        || head.is_quantifier()
        || (matches!(
            head.text.as_str(),
            "implies" | "iff" | "True" | "False" | "member" | "subset" | "numElts" | "equinum"
        ) && !input.bound.contains(head.text.as_str()));
    if axiom
        || structured
        || logical
        || matches!(head.text.as_str(), "<" | "<=")
        || conclusion.iter().any(|p| {
            p.uses_real_library()
                || p.is_integer_term()
                || p.is_variant_term()
                || (p.is_list_term()
                    && !(data_call && matches!(p.text.as_str(), "List::cons" | "List::nil")))
                || matches!(p.text.as_str(), "Int::natAbs" | "Int::toNat")
        })
    {
        ensure!(plain_data, "unsupported claim parameter");
        input.check_proposition(&mut conclusion, Some(&locals))?;
        let (mut evidence, evidence_token, consumed) = if axiom {
            input.marked = input.next - 1;
            ensure!(
                !matches!(input.text, "{" | "by" | "ensures" | "requires"),
                "axiom fn requires one ensures and no body"
            );
            (ClaimEvidence::Axiom, name_token, input.previous)
        } else {
            input.claim_evidence()?
        };
        evidence.normalize_univ_refl(&conclusion);
        return Ok(ParsedProof {
            proof: ProofSource::Claim(Claim {
                name,
                generics,
                param_sort,
                implicit,
                binders,
                conclusion,
                evidence,
                operators: Default::default(),
                relations: Default::default(),
                functions: Default::default(),
                script_ends: std::mem::take(&mut input.script_ends),
            }),
            name_token,
            evidence_token,
            consumed,
        });
    }
    let (proof, evidence_token, consumed) = if locals.is_empty() {
        if conclusion[0].text != "==" && input.take("{") {
            ensure!(
                generic.is_none(),
                "indexed proofs currently require concrete parameters"
            );
            let evidence = input.expression()?;
            let token = evidence[0].token;
            input.expect("}")?;
            (
                ProofSource::Indexed(IndexedProof {
                    name,
                    parameters,
                    target: conclusion,
                    evidence,
                }),
                token,
                input.previous,
            )
        } else {
            ensure!(conclusion[0].text == "==", "expected equality");
            input.check_proposition(&mut conclusion, Some(&locals))?;
            let (evidence, token, consumed) = input.claim_evidence()?;
            let evidence = match evidence {
                ClaimEvidence::Strategy(path) => EquationEvidence::Strategy(path),
                ClaimEvidence::Term(parts) if parts[0].text == "Eq::refl" => {
                    if parameters.values().any(|p| p.function_result.is_some()) && plain_data {
                        return Ok(ParsedProof {
                            proof: ProofSource::Claim(Claim {
                                name,
                                generics,
                                param_sort,
                                implicit,
                                binders,
                                conclusion,
                                evidence: ClaimEvidence::Term(parts),
                                operators: Default::default(),
                                relations: Default::default(),
                                functions: Default::default(),
                                script_ends: vec![],
                            }),
                            name_token,
                            evidence_token: token,
                            consumed,
                        });
                    }
                    ensure!(parts[0].arity == 1, "expected one argument to Eq::refl");
                    EquationEvidence::Refl(parts.into_iter().skip(1).collect())
                }
                ClaimEvidence::Term(parts) => EquationEvidence::Apply(parts),
                ClaimEvidence::Steps(_) | ClaimEvidence::Axiom => {
                    ensure!(plain_data, "unsupported claim parameter");
                    return Ok(ParsedProof {
                        proof: ProofSource::Claim(Claim {
                            name,
                            generics,
                            param_sort,
                            implicit,
                            binders,
                            conclusion,
                            evidence,
                            operators: Default::default(),
                            relations: Default::default(),
                            functions: Default::default(),
                            script_ends: std::mem::take(&mut input.script_ends),
                        }),
                        name_token,
                        evidence_token: token,
                        consumed,
                    });
                }
            };
            let mut lhs = conclusion.split_off(1);
            let rhs = lhs.split_off(ProofPath::term_len(&lhs)?);
            ensure!(
                matches!(evidence, EquationEvidence::Apply(_))
                    || parameters.values().all(|p| p.function_result.is_none()),
                "function parameters currently require an imported theorem application"
            );
            let arithmetic = |terms: &[ProofPath]| {
                terms.iter().any(|t| {
                    matches!(t.text.as_str(), "+" | "*" | "Nat::pow")
                        || t.nat_binary_operation().is_some()
                })
            };
            let claim = !matches!(evidence, EquationEvidence::Apply(_))
                && (arithmetic(&lhs)
                    || arithmetic(&rhs)
                    || matches!(&evidence, EquationEvidence::Refl(t) if arithmetic(t)));
            let equation = Equation {
                name,
                generic,
                parameters,
                lhs,
                rhs,
                evidence,
            };
            if claim {
                (
                    ProofSource::Claim(Claim::from_equation(&equation)?),
                    token,
                    consumed,
                )
            } else {
                (ProofSource::Equation(equation), token, consumed)
            }
        }
    } else {
        input.marked = conclusion[0].token;
        ensure!(conclusion.len() == 1, "expected a proposition");
        let goal = proposition_index(&locals, &conclusion[0].text)?;
        let (evidence, evidence_token, consumed) = input.claim_evidence()?;
        let proof = match evidence {
            ClaimEvidence::Strategy(path) => ProofSource::Local(Proof {
                name,
                locals,
                goal,
                evidence: Evidence::Strategy(path),
            }),
            ClaimEvidence::Term(parts) if parts.len() == 1 && !parts[0].text.contains("::") => {
                let term = parts[0].text.as_str();
                input.marked = evidence_token;
                let index = locals
                    .get_index_of(term)
                    .with_context(|| format!("unknown local {term}"))?;
                ProofSource::Local(Proof {
                    name,
                    locals,
                    goal,
                    evidence: Evidence::Local(index),
                })
            }
            evidence => ProofSource::Claim(Claim {
                name,
                generics,
                param_sort,
                implicit,
                binders,
                conclusion,
                evidence,
                operators: Default::default(),
                relations: Default::default(),
                functions: Default::default(),
                script_ends: std::mem::take(&mut input.script_ends),
            }),
        };
        (proof, evidence_token, consumed)
    };
    Ok(ParsedProof {
        proof,
        name_token,
        evidence_token,
        consumed,
    })
}

impl<'a> Proof<'a> {
    /// Keep a proposition-only declaration's evidence when it is needed
    /// by a step strategy, including as a resolved constant dependency.
    pub fn as_claim(&self, token: usize) -> Claim<'a> {
        let mut claim = Claim::from_local(self, token);
        claim.evidence = match &self.evidence {
            Evidence::Strategy(name) => ClaimEvidence::Strategy(name.clone()),
            Evidence::Local(i) => ClaimEvidence::Term(vec![ProofPath {
                text: self.locals.get_index(*i).unwrap().0.to_string(),
                arity: 0,
                token,
            }]),
        };
        claim
    }

    pub fn name(&self) -> &'a str {
        self.name
    }

    pub fn strategy(&self) -> Option<&str> {
        match &self.evidence {
            Evidence::Strategy(path) => Some(path),
            Evidence::Local(_) => None,
        }
    }

    fn local(&self, index: usize) -> Local<'_> {
        Local {
            scope: &self.locals,
            index,
        }
    }

    pub fn target(&self) -> Local<'_> {
        self.local(self.goal)
    }

    pub fn target_name(&self) -> &'a str {
        self.locals.get_index(self.goal).unwrap().0
    }

    pub fn proof_state(&self) -> crate::ProofState {
        let locals = self
            .locals
            .iter()
            .take(64)
            .map(|(&name, domain)| {
                let ty = match *domain {
                    Domain::Prop => "Prop",
                    Domain::Proposition(id) => self.locals.get_index(id).unwrap().0,
                };
                crate::LocalBinding {
                    name: name.into(),
                    ty: ty.into(),
                }
            })
            .collect();
        crate::ProofState {
            locals,
            goals: vec![self.target_name().into()],
            truncated: self.locals.len() > 64,
            ..Default::default()
        }
    }

    /// In declaration order, return each hypothesis's type and term.
    pub fn hypotheses(&self) -> impl Iterator<Item = (Local<'_>, Local<'_>)> {
        self.locals
            .values()
            .enumerate()
            .filter_map(|(i, domain)| match *domain {
                Domain::Prop => None,
                Domain::Proposition(ty) => Some((self.local(ty), self.local(i))),
            })
    }

    /// Freeze only the candidate. The original binders and goal are fixed.
    pub fn with_candidate(&self, term: Local<'_>) -> Result<Self> {
        ensure!(
            std::ptr::eq(&self.locals, term.scope),
            "candidate belongs to another proof scope"
        );
        let mut result = self.clone();
        result.evidence = Evidence::Local(term.index);
        Ok(result)
    }

    /// Build the same closed graph for in-memory checks and optional export.
    fn close(&self) -> Result<Pending> {
        let Evidence::Local(evidence) = self.evidence else {
            anyhow::bail!("proof strategy requires the AirR compiler (airr build --emit=proof-ir)");
        };
        self.close_local(evidence)
    }

    /// Only the statement is inspected. The placeholder value is never
    /// returned to the strategy or accepted as a proof.
    pub fn open_goal(&self) -> Result<crate::Goal> {
        self.close_local(self.goal)?.into_goal(self.name)
    }

    fn close_local(&self, evidence: usize) -> Result<Pending> {
        let mut names = IndexSet::from([Name::Anonymous]);
        let mut intern = |s: &str| NameId(names.insert_full(Name::Str(NameId(0), s.into())).0);
        let name = intern(self.name);
        let mut exprs = vec![Expr::Sort(LevelId(0))];
        let mut variables = HashMap::new();
        let mut bound = |depth: usize, local: usize| {
            let index = depth - 1 - local;
            *variables.entry(index).or_insert_with(|| {
                let id = ExprId(exprs.len());
                exprs.push(Expr::BVar(index as u64));
                id
            })
        };
        let mut domains = vec![];
        for (depth, (label, domain)) in self.locals.iter().enumerate() {
            let ty = match domain {
                Domain::Prop => ExprId(0),
                Domain::Proposition(local) => bound(depth, *local),
            };
            domains.push((intern(label), ty));
        }
        let mut ty = bound(self.locals.len(), self.goal);
        let mut value = bound(self.locals.len(), evidence);
        for (name, domain) in domains.into_iter().rev() {
            let binder = |body| Binder {
                name,
                domain,
                body,
                info: BinderInfo::Default,
            };
            exprs.push(Expr::Forall(binder(ty)));
            ty = ExprId(exprs.len() - 1);
            exprs.push(Expr::Lam(binder(value)));
            value = ExprId(exprs.len() - 1);
        }
        let decl = Declaration {
            line: names.len() + exprs.len() + 1,
            name,
            level_params: vec![],
            ty,
            kind: crate::Kind::Theorem {
                value,
                all: vec![name],
            },
        };
        Ok(Pending {
            metadata: Metadata::airr(),
            names,
            levels: vec![Level::Zero],
            exprs,
            declarations: IndexMap::from([(name, decl)]),
            groups: vec![],
            group_index: Default::default(),
            dependency_index: None,
        })
    }

    /// The compiler checks the closed term without a file or JSON round trip.
    pub fn check(&self) -> Result<()> {
        self.close()?.check(self.name).map(|_| ())
    }

    pub fn check_with_policy(
        &self,
        policy: impl Into<crate::Authority>,
    ) -> Result<crate::AxiomReport> {
        Ok(self
            .close()?
            .checker_with_policy(policy)
            .check_named(self.name, true)?
            .axiom_report())
    }

    /// Check the exact serialized declaration before publishing it.
    pub fn emit(&self) -> Result<String> {
        let out = self.close()?.export_local()?;
        Pending::read(out.as_bytes())?.check(self.name)?;
        Ok(out)
    }
}

/// Standalone entry point for exactly one proof declaration.
pub fn emit_proof(mut source: &str) -> Result<String> {
    let mut line = 1;
    let mut tokens = Vec::new();
    while !source.is_empty() {
        let before = source;
        let kind = next_kind(&mut source);
        let text = &before[..before.len() - source.len()];
        if kind != Kind::Skip {
            tokens.push((kind, text, line));
        }
        if kind == Kind::Newline {
            line += 1;
        }
    }
    let location = |index: usize| {
        let line = tokens.get(index).map_or(line, |t| t.2);
        format!("proof source line {line}")
    };
    let item = parse_proof(tokens.iter().map(|&(kind, text, _)| (kind, text)))
        .map_err(|e| anyhow::anyhow!("{}: {}", location(e.token), e.message))?;
    if let Some((_, text, line)) = tokens[item.consumed..]
        .iter()
        .find(|t| t.0 != Kind::Newline)
    {
        anyhow::bail!("proof source line {line}: unexpected trailing input {text:?}");
    }
    item.proof
        .emit()
        .with_context(|| location(item.evidence_token))
}
