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
pub use steps::{NatSplit, ProofCall, StepKind};

// Named by the source, then resolved to an absolute binder slot.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum SubtypeSet<T> {
    Named(T),
    Initial(T),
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
            text.push_str("::");
            text.push_str(self.name()?);
        }
        Ok(ProofPath {
            text,
            token,
            arity: 0,
        })
    }

    // Types and expressions use the same prefix encoding. Bound recursion
    // here independently of expression length.
    fn domain(&mut self, depth: usize) -> Result<Vec<ProofPath>> {
        ensure!(depth <= 16, "set type nesting limit exceeded");
        let token = self.next - 1;
        if self.take("fn") {
            self.expect("(")?;
            let mut parts = vec![ProofPath::arrow(token)];
            parts.extend(self.domain(depth + 1)?);
            let second = parts.len();
            let binary = self.take(",");
            if binary {
                parts.extend(self.domain(depth + 1)?);
            }
            self.expect(")")?;
            self.expect("->")?;
            if self.take("Prop") {
                parts[0] = ProofPath::predicate(token, binary);
            } else {
                if binary {
                    parts.insert(second, ProofPath::arrow(token));
                }
                parts.extend(self.domain(depth + 1)?);
            }
            return Ok(parts);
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
        if path.text == "Subtype" && self.take("<") {
            let set = self.name()?;
            let text = if set == "initial" && self.take("(") {
                let bound = self.name()?;
                self.expect(")")?;
                format!("#initial:{bound}")
            } else {
                format!("#subtype:{set}")
            };
            self.expect(">")?;
            return Ok(vec![ProofPath {
                text,
                token,
                arity: 0,
            }]);
        }
        if path.text == "Set" && self.take("<") {
            let mut parts = vec![ProofPath {
                text: ProofPath::SET.into(),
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

    fn expression(&mut self) -> Result<Vec<ProofPath>> {
        self.expression_from(None)
    }

    fn expression_from(&mut self, first: Option<ProofPath>) -> Result<Vec<ProofPath>> {
        self.parse_expression(first, false)
    }

    fn parse_expression(
        &mut self,
        mut first: Option<ProofPath>,
        logic: bool,
    ) -> Result<Vec<ProofPath>> {
        use precedence as prec;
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
            } else if self.text == "|" {
                // A closure binds the rest of this argument, including sums.
                let token = self.next - 1;
                self.advance();
                let name = self.name()?;
                self.expect("|")?;
                ensure!(scoped.insert(name), "duplicate proof binding {name}");
                pending.push(Pending::Operator(
                    ProofPath {
                        text: format!("#lambda:{name}"),
                        token,
                        arity: 1,
                    },
                    prec::BINDER,
                ));
                continue;
            } else if self.text == "-" {
                pending.push(Pending::Operator(
                    ProofPath { text: "#neg".into(), token: self.next - 1, arity: 1 },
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
                item.text = if item.text == "forall" {
                    ProofPath::FORALL
                } else {
                    ProofPath::EXISTS
                }
                .into();
                // Each binder is a separate three-argument node. Reduce
                // from the inside out, just like nested quantifier calls.
                loop {
                    ensure!(
                        nodes.len() + pending.len() < crate::kernel::TERM_LIMIT,
                        "proof term limit exceeded"
                    );
                    let base = roots.len();
                    let name = self.name()?;
                    let variable = ProofPath {
                        text: name.into(),
                        token: self.marked,
                        arity: 0,
                    };
                    self.expect(":")?;
                    let domain = self.domain(0)?;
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
                    "*" | "/" => (self.text, prec::MUL),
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
        let mut terms = self.parse_expression(None, true)?;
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
                let variable = terms.peek().context("missing quantifier binder")?;
                quantified.push((pending.len(), variable.text.clone()));
                pending.extend([Some(depth + 1), None, None]);
            } else if part.is_binary_logic() {
                ensure!(part.arity == 2, "expected two propositions");
                pending.extend([Some(depth + 1); 2]);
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
    pub(crate) const IMPLIES: &'static str = "=>";
    pub(crate) const FALSE: &'static str = "#False";
    const AND: &'static str = "&&";
    const OR: &'static str = "||";
    const IFF: &'static str = "<=>";
    pub(crate) const FUNCTION: &'static str = "#function";
    fn arrow(token: usize) -> Self {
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

    pub(crate) fn nat_fold(&self) -> Option<&str> {
        self.text.strip_prefix("#natFold:")
    }

    pub fn closure_parameter(&self) -> Option<&str> {
        self.text.strip_prefix("#lambda:")
    }
    pub(crate) const PREDICATE: &'static str = "#predicate";
    pub(crate) const FORALL: &'static str = "#forall";
    pub(crate) const EXISTS: &'static str = "#exists";

    pub(crate) const PRODUCT: &'static str = "#Prod";
    pub(crate) const PAIR: &'static str = "#pair";

    pub(crate) fn subtype_set(&self) -> Option<SubtypeSet<&str>> {
        self.text
            .strip_prefix("#subtype:")
            .map(SubtypeSet::Named)
            .or_else(|| self.text.strip_prefix("#initial:").map(SubtypeSet::Initial))
    }

    pub fn is_pair_term(&self) -> bool {
        matches!(self.text.as_str(), Self::PAIR | ".0" | ".1")
    }

    pub fn is_set_operation(&self) -> bool {
        matches!(
            self.text.as_str(),
            ".val"
                | ".property"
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
        matches!(self.text.as_str(), Self::FORALL | Self::EXISTS)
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
            Self::PRODUCT | Self::SET | Self::FUNCTION | Self::PREDICATE
        ) || self.subtype_set().is_some()
    }

    pub fn is_formula(&self) -> bool {
        self.is_binary_logic()
            || self.is_quantifier()
            || self.is_set_relation()
            || matches!(self.text.as_str(), Self::FALSE | "==" | "<" | "<=")
    }

    // Length of the first complete prefix term, including all its arguments.
    pub(crate) fn term_len(input: &[Self]) -> Result<usize> {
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

    pub(crate) fn is_integer_literal_head(&self) -> bool {
        matches!(self.text.as_str(), "#neg" | "Int::ofNat" | "Int::negSucc")
    }

    pub(crate) fn is_arithmetic_term(&self) -> bool {
        matches!(
            self.text.as_str(),
            "+" | "*" | "Nat::succ" | "Nat::Succ" | "Nat::zero" | "Nat::Zero"
        )
    }

    pub(crate) fn uses_integer_order_library(&self) -> bool {
        matches!(
            self.text.as_str(),
            "Int::pow"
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
                | "Int::mul_eq_zero"
        )
    }

    pub(crate) fn uses_inequality_library(&self) -> bool {
        // Bare rw(Nat::add_succ) reduces by definition, just like simp_only().
        // Only a theorem application needs the exported declaration.
        (self.text == "Nat::add_succ" && self.arity != 0)
            || matches!(
                self.text.as_str(),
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
                    | "Nat::zero_add"
            )
    }

    pub(crate) fn uses_counting_library(&self) -> bool {
        self.uses_inequality_library()
            || matches!(
                self.text.as_str(),
                "Nat::skipAt"
                    | "Nat::zero_lt_succ"
                    | "Nat::not_succ_le_zero"
                    | "Nat::not_lt_zero"
                    | "Nat::le_of_lt_succ"
                    | "Nat::eq_zero_of_le_zero"
                    | "Nat::skipAt_lt"
                    | "Nat::skipAt_ne"
                    | "Nat::skipAt_inj"
                    | "Nat::skipAt_preimage"
            )
    }

    pub(crate) fn uses_natural_library(&self) -> bool {
        self.uses_counting_library()
            || matches!(
                self.text.as_str(),
                "Nat::pow_succ"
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
                    | "Nat::sum_from_zero"
            )
    }

    pub(crate) fn uses_arithmetic_library(&self) -> bool {
        self.uses_real_library()
            || self.is_integer_literal_head()
            || self.uses_integer_order_library()
            || self.uses_natural_library()
            || matches!(
                self.text.as_str(),
                "Int"
                    | "Int::mul_assoc"
                    | "Int::mul_comm"
                    | "Int::mul_add"
                    | "Nat::mul_assoc"
                    | "Nat::mul_comm"
                    | "Nat::add_assoc"
                    | "Nat::mul_add"
            )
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

    /// Proof operations supplied by the checked Lean declarations.
    pub fn is_logic_rule(&self) -> bool {
        self.uses_classical_library()
            || (!matches!(self.text.as_str(), "Int" | "Real") && self.uses_arithmetic_library())
            || matches!(
                self.text.as_str(),
                ".val"
                    | ".property"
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

/// Data and proposition binders are kept in source order. The host resolves
/// global names before construction of the closed declaration.
#[derive(Clone, serde::Serialize)]
pub struct Claim<'a> {
    pub name: &'a str,
    pub generics: Vec<&'a str>,
    pub binders: Vec<(&'a str, Vec<ProofPath>)>,
    pub conclusion: Vec<ProofPath>,
    pub evidence: ClaimEvidence,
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
            binders,
            conclusion: atom(proof.target_name()),
            evidence: ClaimEvidence::Steps(vec![vec![]]),
            script_ends: vec![],
        }
    }

    /// Statements, local annotations and explicit proof terms all use the
    /// same library. Step names themselves belong to the host language.
    pub fn terms(&self) -> impl Iterator<Item = &ProofPath> {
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
                    collect(&split.zero.1, calls);
                    collect(&split.succ.1, calls);
                }
            }
        }
        let mut calls = vec![];
        for branch in branches {
            collect(branch, &mut calls);
        }
        self.binders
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
            }))
    }

    pub(crate) fn uses_embedded_library(&self) -> bool {
        self.terms().any(|p| {
            matches!(
                p.text.as_str(),
                "<" | "<="
                    | ProofPath::FALSE
                    | ProofPath::EXISTS
                    | ProofPath::SET
                    | ProofPath::PRODUCT
            ) || p.subtype_set().is_some()
                || p.is_pair_term()
                || p.is_set_operation()
                || p.uses_arithmetic_library()
                || p.is_set_relation()
                || p.connective().is_some()
                || p.is_logic_rule()
        })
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
            binders,
            conclusion: equality(eq.lhs.clone(), eq.rhs.clone(), eq.lhs[0].token),
            evidence,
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
    if input.take("<") {
        loop {
            let parameter = input.name()?;
            if input.take(":") {
                if input.text == "Sort" && !axiom && generics.is_empty() {
                    return input.dependent(name, name_token, parameter);
                }
                input.expect("Type")?;
            }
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
    let generic = generics.first().copied();
    input.expect("(")?;
    let mut binders = vec![];
    let mut locals = IndexMap::new();
    let mut parameters = IndexMap::new();
    let mut structured = generics.len() > 1;
    while !input.take(")") {
        let param = input.name()?;
        ensure!(input.bound.insert(param), "duplicate parameter {param}");
        input.expect(":")?;
        if input.take("Prop") {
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
            let binary = function && input.take(",");
            if binary {
                domain.extend(input.domain(0)?);
            }
            let valid = domain.iter().all(|part| {
                matches!(
                    part.text.as_str(),
                    "Nat" | "Int" | "Real" | ProofPath::PRODUCT | ProofPath::SET | ProofPath::FUNCTION
                ) || part.subtype_set().is_some()
                    || generics.contains(&part.text.as_str())
            });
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
            if function {
                input.expect(")")?;
                input.expect("->")?;
            }
            if function && input.take("Prop") {
                ensure!(
                    argument.is_none() && valid,
                    "expected Nat, Int or the declared type parameter as predicate domain"
                );
                structured = true;
                let marker = ProofPath::predicate(path.token, binary);
                domain.insert(0, marker);
                binders.push((param, domain));
            } else if function
                && (domain.len() > 1
                    || path.subtype_set().is_some()
                    || matches!(input.text, "(" | "Set" | "Subtype" | "fn"))
            {
                ensure!(valid && argument.is_none(), "invalid function domain");
                structured = true;
                let token = path.token;
                if binary {
                    let end = ProofPath::term_len(&domain)?;
                    domain.insert(end, ProofPath::arrow(token));
                }
                domain.insert(0, ProofPath::arrow(token));
                domain.extend(input.domain(0)?);
                binders.push((param, domain));
            } else if domain.len() > 1 || path.subtype_set().is_some() {
                ensure!(
                    !function && valid,
                    "expected Nat, Int or the declared type parameter as set element type"
                );
                structured = true;
                binders.push((param, domain));
            } else {
                let function_result = if function { Some(input.path()?) } else { None };
                let path = path.clone();
                structured |= matches!(path.text.as_str(), "Int" | "Real") && argument.is_none()
                    || function_result.as_ref().is_some_and(ProofPath::uses_real_library);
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
    let plain_data = parameters.values().all(|p| p.argument.is_none());
    let mut conclusion = input.parse_expression(None, true)?;
    let head = &conclusion[0];
    let logical = head.is_binary_logic()
        || head.is_quantifier()
        || (matches!(
            head.text.as_str(),
            "implies" | "iff" | "False" | "member" | "subset" | "numElts" | "equinum"
        ) && !input.bound.contains(head.text.as_str()));
    if axiom
        || structured
        || logical
        || matches!(head.text.as_str(), "<" | "<=")
        || conclusion
            .iter()
            .any(|p| p.uses_real_library() || p.is_integer_literal_head())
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
                binders,
                conclusion,
                evidence,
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
                                binders,
                                conclusion,
                                evidence: ClaimEvidence::Term(parts),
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
                            binders,
                            conclusion,
                            evidence,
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
                terms
                    .iter()
                    .any(|t| matches!(t.text.as_str(), "+" | "*" | "Nat::pow"))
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
                binders,
                conclusion,
                evidence,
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
