//! The host compiler and standalone exporter parse the same proof grammar.
use crate::{
    Binder, BinderInfo, Declaration, Expr, ExprId, Level, LevelId, Metadata, Name, NameId, Pending,
};
use airr_lexer::{Kind, next_kind};
use anyhow::{Context, Result, ensure};
use indexmap::{IndexMap, IndexSet};
use std::collections::HashMap;

mod dependent;
mod steps;
pub use dependent::DependentEquation;
pub(crate) use dependent::Parameter;
pub use steps::{ProofBranch, ProofCall, ProofSplit, StepKind};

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
            ensure!(inputs.len() <= 2, "expected a unary or binary predicate");
            parts.push(ProofPath::predicate(token, inputs.len() == 2));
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
        if path.text == "Fin" && self.take("(") {
            return self.indexed_domain(ProofPath::FIN, token);
        }
        if path.text == "Subtype" && self.take("<") {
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
            return Ok(domain);
        }
        if matches!(path.text.as_str(), "Set" | "List") && self.take("<") {
            let mut parts = vec![ProofPath {
                text: if path.text == "List" {
                    ProofPath::LIST
                } else {
                    ProofPath::SET
                }
                .into(),
                token,
                arity: 1,
            }];
            parts.extend(self.domain(depth + 1)?);
            self.expect(">")?;
            Ok(parts)
        } else {
            Ok(vec![path])
        }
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

    // A dependent predicate has the same telescope as nested forall
    // binders, with Prop as the result rather than a proposition.
    fn named_predicate(&mut self, first: ProofPath) -> Result<Vec<ProofPath>> {
        let mut parts = vec![];
        let mut name = first;
        let mut seen = std::collections::HashSet::new();
        loop {
            ensure!(
                name.arity == 0 && !name.text.contains("::") && !name.is_domain_marker(),
                "expected a predicate binder"
            );
            ensure!(
                !self.bound.contains(name.text.as_str()) && seen.insert(name.text.clone()),
                "duplicate predicate binding {}",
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
            ensure!(seen.len() < 64, "too many predicate binders");
            name = self.path()?;
        }
        self.expect(")")?;
        self.expect("->")?;
        self.expect("Prop")?;
        parts.push(ProofPath {
            text: "Prop".into(),
            token: self.marked,
            arity: 0,
        });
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
            if !logic
                && self.text == "="
                && matches!(pending.last(), Some(Pending::Open(Some(_), _)))
            {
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
            if !logic && !scoped.is_empty() && !bound {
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
                    for part in domain.into_iter().rev() {
                        let mut children = roots.split_off(roots.len() - part.arity);
                        children.reverse();
                        roots.push(nodes.len());
                        nodes.push(Some((part, children)));
                    }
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
            loop {
                // The seed lexer returns .0 and .1 as single number tokens.
                let field = match self.text {
                    ".0" | ".1" => Some(self.text),
                    "." => match self.iter.peek() {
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
                    let method = self.path()?;
                    self.expect("(")?;
                    if self.take(")") {
                        let receiver = roots.pop().context("missing proof receiver")?;
                        roots.push(nodes.len());
                        nodes.push(Some((ProofPath { arity: 1, ..method }, vec![receiver])));
                        continue;
                    }
                    pending.push(Pending::Open(Some(method), roots.len() - 1));
                    continue 'operand;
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
                    "+" | "-" => (self.text, prec::ADD),
                    "*" | "/" | "%" => (self.text, prec::MUL),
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
        let mut pending = vec![Some(0)];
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
            let depth = pending.pop().context("unexpected proposition argument")?;
            let Some(depth) = depth else {
                ensure!(!part.is_formula(), "expected a data term");
                pending.extend(std::iter::repeat_n(None, part.arity));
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
                    Some(depth + 1),
                    domain.is_proof_domain().then_some(depth + 1),
                ]);
            } else if part.is_binary_logic() {
                ensure!(part.arity == 2, "expected two propositions");
                pending.extend([Some(depth + 1); 2]);
            } else if part.text == ProofPath::PERM {
                ensure!(part.arity == 2, "List::Perm expects two lists");
                pending.extend([None; 2]);
            } else if part.is_set_relation() || matches!(part.text.as_str(), "==" | "<" | "<=") {
                ensure!(part.arity == 2, "expected two arguments to set relation");
                pending.extend([None; 2]);
            } else if matches!(part.arity, 1 | 2) && bound {
                pending.extend(std::iter::repeat_n(None, part.arity));
            } else {
                ensure!(part.arity == 0, "expected a proposition");
                if part.text == ProofPath::FALSE {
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

    // Parse the common strategy call, or leave explicit arguments to
    // the grammar for the particular kind of statement.
    fn evidence(&mut self) -> Result<(usize, Witness<'a>)> {
        let outer = self.take("{");
        if outer {
            let first = self.name()?;
            // A local named "by" is still usable as an explicit proof.
            if first != "by" || self.text != "{" {
                return Ok((self.marked, Witness::Direct(first)));
            }
        } else {
            self.expect("by")?;
        }
        self.expect("{")?;
        let path = self.path()?;
        self.expect("(")?;
        self.expect(")")?;
        if outer {
            self.expect("}")?;
        }
        Ok((path.token, Witness::Strategy(path.text)))
    }
}

enum Witness<'a> {
    Direct(&'a str),
    Strategy(String),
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

    pub(crate) const IMPLIES: &'static str = "=>";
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

    fn predicate(token: usize, binary: bool) -> Self {
        Self {
            text: Self::PREDICATE.into(),
            token,
            arity: if binary { 2 } else { 1 },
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

    pub(crate) const PRODUCT: &'static str = "#Prod";
    pub(crate) const PAIR: &'static str = "#pair";

    pub(crate) const LIST: &'static str = "#List";
    pub(crate) const PERM: &'static str = "List::Perm";

    // These folds have their own checked definitions. Keep them distinct
    // from Lean's implementations, which can use different recursors.
    pub(crate) fn list_operation(&self) -> Option<&'static str> {
        Some(match self.text.as_str() {
            "List::reverse" => "AirR.List.reverse",
            "List::take" => "AirR.List.take",
            "List::drop" => "AirR.List.drop",
            "List::foldl" => "AirR.List.foldl",
            "List::filter" => "AirR.List.filter",
            "List::keepIf" => "AirR.List.keepIf",
            "List::zip" => "AirR.List.zip",
            "List::sum" => "AirR.List.sum",
            _ => return None,
        })
    }

    pub(crate) fn is_list_term(&self) -> bool {
        self.list_operation().is_some()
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
            if matches!(head.text.as_str(), Self::FIN | Self::INITIAL) {
                ensure!(head.arity == 1, "expected a Nat bound");
                domain = &rest[Self::term_len(rest)?..];
                continue;
            }
            if !matches!(head.text.as_str(), "Nat" | "Int" | "Real" | "Bool")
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
                | "inter"
                | "diff"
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
                | "image"
                | "inverse_image"
                | "closed_supersets"
        )
    }

    pub(crate) const FAMILY: &'static str = "#family";
    pub(crate) const SET: &'static str = "#Set";
    pub(crate) const COUNT: &'static str = "#numElts";
    pub(crate) const EQUINUM: &'static str = "#equinum";
    pub(crate) const MEMBER: &'static str = "#member";
    pub(crate) const SUBSET: &'static str = "#subset";

    pub(crate) fn is_set_relation(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::MEMBER | Self::SUBSET | Self::COUNT | Self::EQUINUM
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

    /// The host resolves the trait in the declaring module before building
    /// the proof environment. The kernel only receives ordinary binders.
    pub fn instance_trait(&self) -> Option<&str> {
        self.text.strip_prefix("#instance:")
    }

    /// Proof domains accepted alongside declared type parameters in instances.
    pub fn instance_carrier(&self) -> Option<&'static str> {
        match self.text.as_str() {
            "Nat" => Some("Nat"),
            "Int" => Some("Int"),
            "Real" => Some("Real"),
            _ => None,
        }
    }

    fn instance(mut self, carrier: ProofPath) -> Vec<Self> {
        self.text = format!("#instance:{}", self.text);
        self.arity = 1;
        vec![self, carrier]
    }

    pub fn forall(token: usize) -> Self {
        Self {
            text: Self::FORALL.into(),
            arity: 3,
            token,
        }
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

    pub fn is_domain_marker(&self) -> bool {
        matches!(
            self.text.as_str(),
            Self::FAMILY
                | Self::PRODUCT
                | Self::SET
                | Self::LIST
                | Self::FUNCTION
                | Self::PREDICATE
        ) || self.is_refined()
    }

    pub fn is_formula(&self) -> bool {
        self.is_binary_logic()
            || self.is_quantifier()
            || self.is_set_relation()
            || matches!(
                self.text.as_str(),
                Self::FALSE | Self::PERM | "==" | "<" | "<="
            )
    }

    /// The arity and result of a fully applied local function. A higher-order
    /// parameter occupies just one input, regardless of its own arity.
    pub fn result_type(mut domain: &[Self]) -> Option<(usize, &Self)> {
        let mut arity = 0;
        while let Some((head, rest)) = domain.split_first() {
            if head.text != Self::FUNCTION {
                return (rest.is_empty() && head.arity == 0).then_some((arity, head));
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
        if self.uses_real_library() {
            return Some(Real);
        }
        if self.nat_binary_operation().is_some() || self.text == "Int::sub" {
            return Some(IntegerOrder);
        }
        if self.is_integer_term() {
            return Some(Integers);
        }
        Some(match self.text.as_str() {
            "Int::natAbs" | "Int::toNat" => Integers,
            "List::filter" | "List::keepIf" | "Bool::dichotomy" => Classical,
            "List::sum" => Integers,
            "List::zip" => Logic,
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
            "Int::mul_add" | "Nat::beq" | "Nat::ne_of_beq_eq_false" | "Nat::pred_succ" => {
                Distributivity
            }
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

    fn constant_layer(path: &str) -> Option<LibraryLayer> {
        use LibraryLayer::*;
        Some(match path {
            "Iff::intro" | "And::rec" | "Or::rec" | "Iff::rec" | "Exists::rec" | "Subtype::rec"
            | "Subtype::mk" | "Subtype::val" | "Eq::rec" => Logic,
            "Eq::refl" | "Nat::succ" => Bare,
            "Classical::indefiniteDescription"
            | "funext"
            | "propext"
            | "Set::ofPred"
            | "Set::Mem" => Classical,
            "congrArg" => Order,
            "ite_eq_left" | "ite_eq_right" | "Nat::decLt" | "Nat::decLe" => Counting,
            "Bool" | "Bool::false" | "Bool::true" => Classical,
            "Int::rec" | "Int::ofNat" | "Int::negSucc" => Integers,
            _ => return None,
        })
    }

    /// Proof operations supplied by the checked Lean declarations.
    pub fn is_logic_rule(&self) -> bool {
        Self::is_builtin_constant(&self.text)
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
                    | "And::intro"
                    | "congrFun"
                    | "congrArg"
                    | "numElts"
                    | "Eq::symm"
                    | "Eq::trans"
                    | "Set::empty"
                    | "And::left"
                    | "And::right"
                    | "Or::inl"
                    | "Or::inr"
                    | "Or::elim"
                    | "Iff::intro"
                    | "Iff::mp"
                    | "Iff::mpr"
                    | "False::elim"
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

#[derive(Clone, Default, serde::Serialize)]
pub struct ProofOperator {
    /// A local function name or a selection diagnostic for each type parameter.
    pub choices: Vec<Result<String, String>>,
    /// A local Nat declaration rules out a literal's default interpretation.
    pub nat_shadowed: bool,
}

pub type ProofOperators = std::collections::BTreeMap<&'static str, ProofOperator>;

/// Type is monomorphic by default. Type(_) and Sort(_) bind a fresh
/// universe for each parameter and infer the type arguments at calls.
#[derive(Clone, Copy, PartialEq, Eq, serde::Serialize)]
pub enum ParameterSort {
    Fixed,
    Sort,
    Type,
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
                    StepKind::Let(_, ty) => ty.as_slice(),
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
        for p in terms {
            integer |= p.text == "Int" || p.is_integer_term();
            order |= matches!(p.text.as_str(), "<" | "<=");
            let needed = if let Some(layer) = ProofPath::constant_layer(&p.text) {
                layer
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
                    | "And::left"
                    | "And::right"
                    | "Or::elim"
                    | "Iff::mp"
                    | "Iff::mpr"
                    | "Eq::symm"
                    | "Eq::trans"
                    | "Exists::elim"
                    | "Nat::lt_trans"
                    | "Nat::lt_of_lt_of_le"
            ) {
                Order
            } else if matches!(
                p.text.as_str(),
                ProofPath::FALSE | ProofPath::EXISTS | ProofPath::SET | ProofPath::PRODUCT
            ) || p.is_refined()
                || p.is_pair_term()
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
    let mut param_sort = ParameterSort::Fixed;
    if input.take("<") {
        loop {
            let parameter = input.name()?;
            let token = input.marked;
            let mut polymorphic = false;
            if input.take(":") {
                if input.text == "Sort" && !axiom && generics.is_empty() {
                    return input.dependent(name, name_token, parameter);
                }
                if input.take("Type") {
                    if input.take("(") {
                        input.expect("_")?;
                        input.expect(")")?;
                        ensure!(
                            !axiom && (generics.is_empty() || param_sort == ParameterSort::Type),
                            "expected Type(_) for all type parameters of a proof"
                        );
                        param_sort = ParameterSort::Type;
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
                    bounds.push((parameter, class.instance(carrier)));
                }
            }
            ensure!(
                param_sort == ParameterSort::Fixed || polymorphic,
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
    parse_parameters(input, name, name_token, axiom, generics, param_sort, bounds)
}

fn parse_parameters<'a>(
    input: &mut Tokens<'_, 'a>,
    name: &'a str,
    name_token: usize,
    axiom: bool,
    generics: Vec<&'a str>,
    param_sort: ParameterSort,
    mut binders: Vec<(&'a str, Vec<ProofPath>)>,
) -> Result<ParsedProof<ProofSource<'a>>> {
    let generic = generics.first().copied();
    let mut implicit = Vec::new();
    let mut locals = IndexMap::new();
    let mut parameters = IndexMap::new();
    let mut structured =
        !binders.is_empty() || generics.len() > 1 || param_sort != ParameterSort::Fixed;
    while !input.take(")") {
        let first = input.name()?;
        let instance = first == "instance" && input.text != ":";
        let param = if first == "implicit" && input.text != ":" {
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
        input.expect(":")?;
        if instance {
            ensure!(
                !axiom && param_sort == ParameterSort::Fixed,
                "expected a Type parameter for a local instance"
            );
            let class = input.path()?;
            input.expect("<")?;
            let carrier = input.path()?;
            ensure!(
                carrier.instance_carrier().is_some() || generics.contains(&carrier.text.as_str()),
                "expected a declared type parameter, Nat, Int or Real, got {}",
                carrier.text
            );
            input.expect(">")?;
            binders.push((param, class.instance(carrier)));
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
                binders.push((param, input.named_predicate(domain.pop().unwrap())?));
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
                let marker = ProofPath::predicate(path.token, false);
                domain.insert(0, marker);
                binders.push((param, domain));
            } else if function
                && (domain.len() > 1
                    || path.is_refined()
                    || matches!(input.text, "(" | "Set" | "List" | "Subtype" | "Fin" | "fn"))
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
            } else if domain.len() > 1 || path.is_refined() {
                ensure!(
                    !function && valid,
                    "expected Nat, Int or the declared type parameter as set element type"
                );
                structured = true;
                binders.push((param, domain));
            } else {
                let function_result = if function { Some(input.path()?) } else { None };
                let path = path.clone();
                structured |= matches!(path.text.as_str(), "Int" | "Real" | "Bool")
                    && argument.is_none()
                    || function_result
                        .as_ref()
                        .is_some_and(ProofPath::uses_real_library);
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
        if domain.len() == 1 && domain[0].text != ProofPath::FALSE {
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
    let mut conclusion = input.parse_expression(None, ExpressionKind::Proposition)?;
    let head = &conclusion[0];
    let logical = head.text == ProofPath::PERM
        || head.is_binary_logic()
        || head.is_quantifier()
        || (matches!(
            head.text.as_str(),
            "implies" | "iff" | "False" | "member" | "subset" | "numElts" | "equinum"
        ) && !input.bound.contains(head.text.as_str()));
    if axiom
        || structured
        || logical
        || matches!(head.text.as_str(), "<" | "<=")
        || conclusion.iter().any(|p| {
            p.uses_real_library()
                || p.is_integer_term()
                || p.is_list_term()
                || matches!(p.text.as_str(), "Int::natAbs" | "Int::toNat")
        })
    {
        ensure!(plain_data, "unsupported claim parameter");
        input.check_proposition(&mut conclusion, Some(&locals))?;
        let (evidence, evidence_token, consumed) = if axiom {
            input.marked = input.next - 1;
            ensure!(
                !matches!(input.text, "{" | "by" | "ensures" | "requires"),
                "axiom fn requires one ensures and no body"
            );
            (ClaimEvidence::Axiom, name_token, input.previous)
        } else {
            input.claim_evidence()?
        };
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
