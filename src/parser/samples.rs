//! Literal input/output rows on a function declaration. These are never
//! added to its executable body or to a caller's logical assumptions.
mod float;
#[cfg(feature = "compiler")]
pub(crate) use float::Float;
#[cfg(feature = "compiler")]
mod matching;
pub(crate) mod types;
mod value;
use super::{Function, Grammar, Kind, ParseError, SourceFile, Token, TypeName, unescape};
use crate::{
    diagnostic::{Diagnostic, Position},
    value::{NativeType, RustNumber, Ty},
};
use std::collections::HashSet;
pub(crate) use value::Literal;

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Row {
    pub pos: Position,
    pub types: Vec<TypeName>,
    pub inputs: Vec<Literal>,
    pub output: Literal,
    /// Final values of all mutable arguments, in declaration order.
    pub updates: Vec<(String, Literal)>,
}

fn error(at: Position, why: impl Into<String>) -> Diagnostic {
    Diagnostic::new("PlanError", at, why)
}

fn scalar(name: &str) -> Option<&'static Ty> {
    if let Some(NativeType::Scalar(t)) = NativeType::named(name)
        && (*t == Ty::Bool || t.is_float() || t.integer_bits().is_some())
    {
        return Some(t);
    }
    None
}

fn spelling(ty: &Ty) -> &'static str {
    match ty {
        Ty::Bool => "bool",
        Ty::RustNumber(RustNumber::F32) => "f32",
        Ty::F64 => "f64",
        Ty::I64 => "i64",
        Ty::U8 => "u8",
        Ty::RustNumber(RustNumber::U16) => "u16",
        Ty::Usize => "usize",
        Ty::RustNumber(RustNumber::U32) => "u32",
        Ty::RustNumber(RustNumber::U64) => "u64",
        _ => unreachable!("checked by scalar"),
    }
}

impl Literal {
    fn parse(text: &str, ty: &'static Ty, at: Position) -> Result<Self, Diagnostic> {
        let name = spelling(ty);
        let bad = || {
            error(
                at,
                format!("expected a {name} sample literal, got '{text}'"),
            )
        };
        if *ty == Ty::Bool {
            return text.parse().map(Self::Bool).map_err(|_| bad());
        }
        let number = text.strip_suffix(name).unwrap_or(text);
        let (radix, digits) = match number.strip_prefix("0x") {
            Some(hex) => (16, hex),
            None => (10, number),
        };
        if !number
            .trim_start_matches('-')
            .starts_with(|ch: char| ch.is_ascii_digit())
        {
            return Err(bad());
        }
        let value = i128::from_str_radix(&digits.replace('_', ""), radix).map_err(|_| bad())?;
        let fits = if *ty == Ty::I64 {
            i64::try_from(value).is_ok()
        } else {
            (0..1i128 << ty.unsigned_bits().unwrap()).contains(&value)
        };
        if !fits {
            return Err(bad());
        }
        Ok(Self::Integer(ty, value))
    }
}

struct Samples<'s, 'a> {
    source: &'a str,
    tokens: &'s [Token<'a>],
    scope: &'s SourceFile<'s>,
    cfg: &'s crate::cfg::Cfg,
    at: Position,
    diagnostic: bool,
}

impl<'a> Samples<'_, 'a> {
    fn eat(&mut self, symbol: &str) -> bool {
        if let Some((token, rest)) = self.tokens.split_first()
            && token.text == symbol
        {
            self.tokens = rest;
            return true;
        }
        false
    }

    fn need(&mut self, symbol: &str) -> Result<(), Diagnostic> {
        if !self.eat(symbol) {
            return Err(error(
                self.at,
                format!("expected '{symbol}' in plan sample"),
            ));
        }
        Ok(())
    }

    fn literal(&mut self, ty: &'static Ty) -> Result<Literal, Diagnostic> {
        if ty.is_float() {
            return self.float(ty).map(Literal::Float);
        }
        let (text, at) = self.literal_text()?;
        Literal::parse(text, ty, at)
    }

    fn literal_text(&mut self) -> Result<(&'a str, Position), Diagnostic> {
        let Some(first) = self.tokens.first() else {
            return Err(error(self.at, "missing plan sample literal"));
        };
        let start = first.start;
        let mut end = start;
        // The AirR lexer splits numeric suffixes and hex digits into
        // adjacent tokens. Only a parsed, typed value reaches the body.
        while let Some((t, rest)) = self.tokens.split_first()
            && t.start == end
            && (matches!(t.kind, Kind::Number | Kind::Name) || (end == start && t.text == "-"))
        {
            end = t.start + t.text.len();
            self.tokens = rest;
        }
        Ok((&self.source[start..end], first.pos))
    }

    fn inputs(&mut self, types: &[TypeName], grouped: bool) -> Result<Vec<Literal>, Diagnostic> {
        // A single tuple (or unit) already has its own parentheses.
        // Also accept the optional argument-list wrapper used for scalars.
        if !grouped
            && let [ty] = types
            && (matches!(ty, TypeName::Tuple(_)) || matches!(ty, TypeName::Named(n) if n == "Null"))
        {
            let start = self.tokens;
            match self.value(Some(ty)) {
                Ok(x) => return Ok(vec![x]),
                Err(e) => {
                    self.tokens = start;
                    if !self.eat("(") {
                        return Err(e);
                    }
                    let x = self.value(Some(ty)).map_err(|_| e)?;
                    self.need(")")?;
                    return Ok(vec![x]);
                }
            }
        }
        let opened = self.eat("(");
        if !opened && (grouped || types.len() != 1) {
            return Err(error(
                self.at,
                "group plan inputs in parentheses, e.g. (2, 3) => 5",
            ));
        }
        let mut inputs = vec![];
        for (i, ty) in types.iter().enumerate() {
            if i > 0 {
                self.need(",")?;
            }
            inputs.push(self.value(Some(ty))?);
        }
        if opened {
            self.need(")")?;
        }
        Ok(inputs)
    }

    fn rows(mut self, f: &Function<'_>) -> Result<Vec<Row>, Diagnostic> {
        let mut rows = vec![];
        while let Some(first) = self.tokens.first().filter(|t| t.kind != Kind::End) {
            self.at = first.pos;
            let types = self.arguments(f)?;
            let signature = types::Signature::new(f, &types)?;
            signature.check(self.scope, self.at)?;
            let inputs = self.inputs(&signature.inputs, !types.is_empty())?;
            self.need("=>")?;
            let mutable = f.parameters.iter().any(|p| p.mutable);
            if mutable && !self.eat("(") {
                return Err(error(
                    self.at,
                    "give the return value and each mut argument, e.g. (5, r = 2)",
                ));
            }
            let output = self.value(signature.output.as_ref())?;
            let mut updates = Vec::new();
            for (p, ty) in f
                .parameters
                .iter()
                .zip(&signature.inputs)
                .filter(|(p, _)| p.mutable)
            {
                self.need(",")?;
                self.need(p.name)?;
                self.need("=")?;
                updates.push((p.name.into(), self.value(Some(ty))?));
            }
            if mutable {
                self.need(")")?;
            }
            rows.push(Row {
                pos: self.at,
                types,
                inputs,
                output,
                updates,
            });
            if self.tokens.first().is_some_and(|t| t.kind != Kind::End) {
                self.need(",")?;
            }
        }
        // Borrow the normalized inputs so a large sample table is stored once.
        let mut seen = HashSet::with_capacity(rows.len());
        for row in &rows {
            if !seen.insert((&row.types, &row.inputs)) {
                return Err(error(
                    row.pos,
                    format!("duplicate plan input for {}", f.name),
                ));
            }
        }
        Ok(rows)
    }
}

pub(super) fn resolve<'a>(
    source: &'a str,
    file: &mut SourceFile<'a>,
    shared: Option<&SourceFile<'_>>,
    cfg: &crate::cfg::Cfg,
) -> Result<(), ParseError> {
    for (index, mut tokens) in std::mem::take(&mut file.sample_tokens) {
        let f = &file.functions[index];
        if f.is_generic()
            && let Some(last) = tokens.last()
        {
            // The common type-argument grammar expects an end sentinel.
            tokens.push(Token {
                kind: Kind::End,
                text: "",
                start: last.start + last.text.len(),
                pos: last.pos,
            });
        }
        let rows =
            parse(source, &tokens, f, shared.unwrap_or(file), cfg).map_err(|diagnostic| {
                ParseError {
                    diagnostic,
                    incomplete: false,
                }
            })?;
        file.functions[index].contract.samples = rows;
    }
    Ok(())
}

fn parse(
    source: &str,
    tokens: &[Token<'_>],
    f: &Function<'_>,
    scope: &SourceFile<'_>,
    cfg: &crate::cfg::Cfg,
) -> Result<Vec<Row>, Diagnostic> {
    if tokens.is_empty() {
        return Err(error(f.pos, "#[plan] requires at least one sample"));
    }
    if f.is_generic()
        && (f.contract.decreases.is_some()
            || f.is_indexed()
            || f.generics.is_empty() && f.const_parameters.is_empty())
    {
        return Err(error(
            f.pos,
            "generic plan samples require ordinary type or const parameters without a recursive measure",
        ));
    }
    if f.tile
        || f.const_only
        || f.is_async
        || f.raises.is_some()
        || f.infer_raises
        || f.return_origins.is_reference()
    {
        return Err(error(
            f.pos,
            "#[plan] requires a synchronous function with an owned result",
        ));
    }
    Samples {
        source,
        tokens,
        scope,
        cfg,
        at: f.pos,
        diagnostic: false,
    }
    .rows(f)
}

#[cfg(feature = "compiler")]
pub(crate) fn check_inputs(f: &Function<'_>, file: &SourceFile<'_>) -> Result<(), Diagnostic> {
    if !f.contract.samples.is_empty() {
        return Ok(());
    }
    types::Signature::new(f, &[])?.check(file, f.pos)
}

#[cfg(feature = "compiler")]
pub(crate) fn diagnostic_inputs(
    f: &Function<'_>,
    source: &str,
    scope: &SourceFile<'_>,
    cfg: &crate::cfg::Cfg,
) -> Option<(Vec<String>, serde_json::Value)> {
    let tokens = super::borrow_tokens(source, super::spans(source, 1), 1).ok()?;
    let mut parser = Samples {
        source,
        tokens: &tokens,
        scope,
        cfg,
        at: f.pos,
        diagnostic: true,
    };
    let types = parser.arguments(f).ok()?;
    let signature = types::Signature::new(f, &types).ok()?;
    let inputs = parser.inputs(&signature.inputs, true).ok()?;
    (parser.tokens.first()?.kind == Kind::End).then(|| {
        (
            types.iter().map(ToString::to_string).collect(),
            inputs.iter().map(Literal::json).collect(),
        )
    })
}

#[cfg(feature = "compiler")]
impl Row {
    pub(crate) fn json(&self) -> serde_json::Value {
        let inputs: Vec<_> = self.inputs.iter().map(Literal::json).collect();
        let mut row = serde_json::json!({"inputs": inputs, "expected": self.output.json()});
        if !self.types.is_empty() {
            row["type_arguments"] = self
                .types
                .iter()
                .map(|ty| serde_json::Value::String(ty.to_string()))
                .collect();
        }
        for (name, value) in &self.updates {
            row["updates"][name] = value.json();
        }
        row
    }

    pub(crate) fn assertion(&self, f: &Function<'_>) -> String {
        let names = types::parameters(f);
        let concrete = |ty| types::substitute(ty, &names, &self.types);
        let mut init = String::new();
        let mut checks = String::new();
        let mut args = Vec::new();
        let mut updates = self.updates.iter();
        for (i, (p, value)) in f.parameters.iter().zip(&self.inputs).enumerate() {
            if p.mutable {
                let (_, after) = updates.next().unwrap();
                let var = format!("plan_arg_{i}");
                let ty = concrete(p.ty.as_ref().unwrap());
                init.push_str(&format!("{var}: {ty} := {}; ", value.code()));
                args.push(format!("mut {var}"));
                checks.push_str(&format!("; {}", after.assert_value(&var, Some(&ty))));
            } else {
                args.push(value.code());
            }
        }
        let call = format!(
            "{}{}({})",
            f.name,
            types::suffix(&self.types),
            args.join(", ")
        );
        let call = self
            .output
            .assert_value(&call, f.returns.as_ref().map(concrete).as_ref());
        if self.updates.is_empty() {
            call
        } else {
            // Keep each call's scratch arguments local to its row.
            format!("if true {{ {init}{call}{checks} }}")
        }
    }
}

#[derive(Clone, serde::Serialize)]
pub(crate) struct Progress {
    pub status: String,
    pub message: String,
    pub line: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub author: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub at: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tag: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub refs: Vec<String>,
}

impl Grammar<'_, '_> {
    fn progress_text(&mut self) -> Result<String, ParseError> {
        let t = self.current();
        if t.kind != Kind::Text
            || !t.text.starts_with('"')
            || !t.text.ends_with('"')
            || t.text.len() < 2
        {
            return Err(self.error("progress! expects string literals"));
        }
        let text = unescape(&t.text[1..t.text.len() - 1]).map_err(|why| self.error(why))?;
        self.advance();
        self.newlines();
        Ok(text)
    }

    fn progress_tag(&mut self) -> Result<String, ParseError> {
        let tag = self.progress_text()?;
        if tag.is_empty()
            || !tag
                .chars()
                .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.' | '/' | ':'))
        {
            return Err(self.error("expected a nonempty progress tag without spaces"));
        }
        Ok(tag)
    }

    fn progress_refs(&mut self) -> Result<Vec<String>, ParseError> {
        self.require("[", "expected a list of progress tags")?;
        self.newlines();
        let mut refs = vec![];
        let mut seen = HashSet::new();
        while self.current().text != "]" {
            let tag = self.progress_tag()?;
            if !seen.insert(tag.clone()) {
                return Err(self.error("duplicate progress reference"));
            }
            refs.push(tag);
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require("]", "expected ']' after progress tags")?;
        self.newlines();
        Ok(refs)
    }

    pub(super) fn progress(&mut self) -> Result<(), ParseError> {
        if self.body_depth != 1 || self.contract.is_none() {
            return Err(self.error("progress! belongs directly in a function body"));
        }
        let note = self.progress_note()?;
        self.contract.as_mut().unwrap().progress.push(note);
        Ok(())
    }

    pub(super) fn leading_progress(&mut self) -> Result<Vec<Progress>, ParseError> {
        let mut notes = Vec::new();
        while self.current().text == "progress" && self.rest.get(1).is_some_and(|t| t.text == "!") {
            notes.push(self.progress_note()?);
            if !self.eat(";") && self.current().kind != Kind::Newline && self.current().text != "}"
            {
                return Err(self.error("expected a newline or ';' after progress!"));
            }
            self.newlines();
        }
        Ok(notes)
    }

    // Ghost statements never enter the proof language. Preserve the caller's
    // original token indices so proof diagnostics and queries still line up.
    pub(super) fn proof_progress(
        &mut self,
    ) -> Result<(std::ops::Range<usize>, Vec<Progress>), ParseError> {
        if self.current().text != "proof" {
            return Ok((0..0, Vec::new()));
        }
        let tokens = self.rest;
        let Some(open) = tokens.iter().position(|t| t.text == "{") else {
            return Ok((0..0, Vec::new()));
        };
        self.rest = &tokens[open + 1..];
        self.newlines();
        let notes = self.leading_progress()?;
        let end = tokens.len() - self.rest.len();
        self.rest = tokens;
        Ok((open + 1..end, notes))
    }

    fn progress_note(&mut self) -> Result<Progress, ParseError> {
        let pos = self.current().pos;
        self.advance();
        self.advance();
        self.require("(", "expected progress!(status, message)")?;
        self.newlines();
        let status = self.progress_text()?;
        if !matches!(status.as_str(), "working" | "blocked") {
            return Err(self.error("progress! status must be working or blocked"));
        }
        self.require(",", "expected a progress! message")?;
        self.newlines();
        let message = self.progress_text()?;
        if message.trim().is_empty() {
            return Err(self.error("progress! needs a nonempty message"));
        }
        // All metadata comes from the author. Recompiling or previewing a
        // file must never change its attribution or creation time.
        let mut note = Progress {
            status,
            message,
            line: pos.line,
            author: None,
            at: None,
            tag: None,
            refs: vec![],
        };
        let mut keys = HashSet::new();
        while self.eat(",") {
            self.newlines();
            if self.current().text == ")" {
                break;
            }
            let key = self.identifier()?.text;
            if !keys.insert(key) {
                return Err(self.error(&format!("duplicate progress! field {key}")));
            }
            self.require("=", "expected '=' after progress! field")?;
            self.newlines();
            match key {
                "author" => {
                    let name = self.progress_text()?;
                    if name.trim().is_empty() || name.chars().any(char::is_control) {
                        return Err(self.error("expected a nonempty progress! author"));
                    }
                    note.author = Some(name);
                }
                "at" => {
                    let at = self.progress_text()?;
                    if at.as_bytes().get(10) != Some(&b'T')
                        || at.as_bytes().get(16) != Some(&b':')
                        || !at
                            .parse::<toml_datetime::Datetime>()
                            .is_ok_and(|t| t.offset.is_some())
                    {
                        return Err(self.error("progress! at expects a timestamp with a time zone, e.g. 2026-12-21T12:30:00Z"));
                    }
                    note.at = Some(at);
                }
                "tag" => note.tag = Some(self.progress_tag()?),
                "refs" => note.refs = self.progress_refs()?,
                _ => return Err(self.error("expected author, at, tag or refs in progress!")),
            }
        }
        self.require(")", "expected ')' after progress! fields")?;
        if note.tag.as_ref().is_some_and(|tag| note.refs.contains(tag)) {
            return Err(self.error("progress! cannot reference its own tag"));
        }
        Ok(note)
    }
}
