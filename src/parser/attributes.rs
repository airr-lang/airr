use super::{Grammar, Kind, ParseError, Position, unescape};

#[derive(Default)]
pub(super) struct Attributes<'a> {
    pub disabled_by: Option<&'a str>,
    pub derive_clone: bool,
    pub derive_copy: bool,
    pub structural: super::StructuralDerives,
    pub test: bool,
    pub ignore: bool,
    pub expected_error: Option<&'a str>,
    pub tile: bool,
    pub no_alloc: bool,
    pub pure: bool,
    pub panic: Option<bool>,
    unknown: Option<(&'a str, Position)>,
}

impl<'a> Grammar<'_, 'a> {
    pub(super) fn doc_start(&self, token: super::Token<'a>) -> usize {
        let docs = self.source[..token.start]
            .rsplit('\n')
            .skip(1)
            .take_while(|line| {
                let line = line.trim();
                line.is_empty()
                    || line.starts_with("//")
                    || (line.starts_with('#')
                        && !line.starts_with("#[")
                        && !line.starts_with("#!["))
            })
            .count();
        token.pos.line.saturating_sub(docs)
    }

    pub(super) fn inner_cfg(
        &mut self,
        start_line: usize,
        nested: bool,
        no_panic: &mut bool,
    ) -> Result<bool, ParseError> {
        let mut attrs = Attributes::default();
        while self.eat("#![") {
            self.newlines();
            if !matches!(self.current().text, "cfg" | "cfg_attr" | "no_panic") {
                return Err(self.error("expected cfg, cfg_attr, or no_panic as an inner attribute"));
            }
            self.attribute(&mut attrs, true, 0)?;
            if attrs.unknown.is_some()
                || attrs.derive_clone
                || attrs.derive_copy
                || attrs.structural.any()
                || attrs.test
                || attrs.tile
                || attrs.no_alloc
                || attrs.pure
                || attrs.ignore
                || attrs.panic == Some(true)
                || attrs.expected_error.is_some()
            {
                return Err(self.error("this attribute applies to a declaration"));
            }
            self.newlines();
            self.require("]", "expected ']' after inner attribute")?;
            self.newlines();
        }
        *no_panic = attrs.panic == Some(false);
        if attrs.disabled_by.is_some() {
            while self.current().kind != Kind::End && !(nested && self.current().text == "}") {
                match self.current().text {
                    "(" | "[" | "#[" | "#![" | "{" => {
                        self.skip_group(0)?;
                    }
                    ")" | "]" | "}" => return Err(self.error("unmatched closing delimiter")),
                    _ => self.advance(),
                }
            }
            self.excluded_lines
                .push(start_line..=self.current().pos.line);
        }
        Ok(attrs.disabled_by.is_some())
    }

    pub(super) fn attributes(&mut self) -> Result<Attributes<'a>, ParseError> {
        let mut attrs = Attributes::default();
        while self.eat("#[") {
            self.newlines();
            self.attribute(&mut attrs, true, 0)?;
            self.newlines();
            self.require("]", "expected ']' after attribute")?;
            self.newlines();
        }
        if attrs.disabled_by.is_none()
            && let Some((name, pos)) = attrs.unknown
        {
            let mut error = if name == "target_feature" {
                self.error("place #[target_feature] on a Rust function inside unsafe rust or in a Rust adapter")
            } else {
                self.error(&format!("unknown attribute {name}"))
            };
            error.diagnostic.pos = pos;
            error.incomplete = false;
            return Err(error);
        }
        Ok(attrs)
    }

    pub(super) fn cfg_only_attributes(&mut self) -> Result<bool, ParseError> {
        let attrs = self.attributes()?;
        if attrs.disabled_by.is_none()
            && (attrs.derive_clone
                || attrs.derive_copy
                || attrs.structural.any()
                || attrs.test
                || attrs.ignore
                || attrs.expected_error.is_some()
                || attrs.tile
                || attrs.no_alloc
                || attrs.pure
                || attrs.panic.is_some())
        {
            return Err(self.error("only conditional attributes apply here"));
        }
        Ok(attrs.disabled_by.is_some())
    }

    fn attribute(
        &mut self,
        attrs: &mut Attributes<'a>,
        apply: bool,
        depth: usize,
    ) -> Result<(), ParseError> {
        if depth >= 64 {
            return Err(self.error("attributes nested too deeply"));
        }
        let name = self.identifier()?;
        match name.text {
            "cfg" => {
                let enabled = self.cfg_condition()?;
                if apply && !enabled {
                    attrs.disabled_by.get_or_insert(
                        self.source[name.start..self.current().start].trim_end(),
                    );
                }
            }
            "cfg_attr" => {
                self.require("(", "expected '(' after cfg_attr")?;
                let enabled = self.cfg_predicate(0)?;
                self.newlines();
                self.require(",", "cfg_attr expects a predicate and attributes")?;
                self.newlines();
                while self.current().text != ")" {
                    self.attribute(attrs, apply && enabled, depth + 1)?;
                    self.newlines();
                    if !self.eat(",") {
                        break;
                    }
                    self.newlines();
                }
                self.require(")", "expected ')' after cfg_attr")?;
            }
            "derive" => {
                self.require("(", "expected '(' after derive")?;
                self.newlines();
                while self.current().text != ")" {
                    let path = self.path(false)?;
                    if apply {
                        let flag = match path.as_slice() {
                            ["Clone"] | ["std", "clone", "Clone"] => &mut attrs.derive_clone,
                            ["Copy"] | ["std", "marker", "Copy"] => &mut attrs.derive_copy,
                            ["PartialEq"] | ["std", "cmp", "PartialEq"] => &mut attrs.structural.partial_eq,
                            ["Eq"] | ["std", "cmp", "Eq"] => &mut attrs.structural.eq,
                            ["Hash"] | ["std", "hash", "Hash"] => &mut attrs.structural.hash,
                            _ => {
                                return Err(
                                    self.error(&format!("unsupported derive {}", path.join("::")))
                                );
                            }
                        };
                        if std::mem::replace(flag, true) {
                            return Err(
                                self.error(&format!("duplicate derive {}", path.last().unwrap()))
                            );
                        }
                    }
                    self.newlines();
                    if !self.eat(",") {
                        break;
                    }
                    self.newlines();
                }
                self.require(")", "expected ')' after derive traits")?;
            }
            "test" | "ignore" | "tile" | "no_alloc" | "pure" => {
                let flag = match name.text {
                    "test" => &mut attrs.test,
                    "ignore" => &mut attrs.ignore,
                    "no_alloc" => &mut attrs.no_alloc,
                    "pure" => &mut attrs.pure,
                    _ => &mut attrs.tile,
                };
                if apply && *flag {
                    return Err(self.error(&format!("duplicate attribute {}", name.text)));
                }
                *flag |= apply;
                if name.text == "ignore" && self.eat("=") {
                    self.attr_string()?;
                }
            }
            "panic" | "no_panic" => {
                if apply && attrs.panic.replace(name.text == "panic").is_some() {
                    return Err(self.error("only one panic attribute is allowed"));
                }
            }
            "should_error" => {
                self.require("(", "expected an AirR error kind")?;
                let kind = self.identifier()?.text;
                self.require(")", "expected ')' after error kind")?;
                if apply && attrs.expected_error.replace(kind).is_some() {
                    return Err(self.error("duplicate should_error"));
                }
            }
            _ => {
                if apply {
                    attrs.unknown.get_or_insert((name.text, name.pos));
                }
                while self.eat("::") {
                    self.identifier()?;
                }
                if self.current().text == "(" {
                    self.skip_group(0)?;
                } else if self.eat("=") {
                    self.attr_string()?;
                }
            }
        }
        Ok(())
    }

    fn attr_string(&mut self) -> Result<String, ParseError> {
        let token = self.current();
        if token.kind != Kind::Text {
            return Err(self.error("expected a quoted string"));
        }
        let value =
            unescape(&token.text[1..token.text.len() - 1]).map_err(|why| self.error(why))?;
        self.advance();
        Ok(value)
    }

    pub(super) fn cfg_condition(&mut self) -> Result<bool, ParseError> {
        self.require("(", "expected '(' after cfg")?;
        let enabled = self.cfg_predicate(0)?;
        self.newlines();
        self.eat(",");
        self.newlines();
        self.require(")", "cfg expects one predicate")?;
        Ok(enabled)
    }

    fn cfg_predicate(&mut self, depth: usize) -> Result<bool, ParseError> {
        if depth >= 64 {
            return Err(self.error("cfg predicate nested too deeply"));
        }
        self.newlines();
        if self.eat("true") {
            return Ok(true);
        }
        if self.eat("false") {
            return Ok(false);
        }
        let key = self.identifier()?.text;
        if !self.eat("(") {
            let value = self.eat("=").then(|| self.attr_string()).transpose()?;
            return Ok(self.cfg.enabled(key, value.as_deref(), self.testing));
        }
        if !matches!(key, "not" | "all" | "any") {
            return Err(self.error("expected all, any or not"));
        }
        self.newlines();
        let mut matched = key == "all";
        let mut count = 0;
        while self.current().text != ")" {
            let item = self.cfg_predicate(depth + 1)?;
            matched = match key {
                "all" => matched && item,
                "any" => matched || item,
                _ => !item,
            };
            count += 1;
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require(")", "expected ')' after cfg predicate")?;
        if key == "not" && count != 1 {
            return Err(self.error("not expects one predicate"));
        }
        Ok(matched)
    }

    pub(super) fn skip_group(&mut self, depth: usize) -> Result<Position, ParseError> {
        if depth >= 256 {
            return Err(self.error("delimiters nested too deeply"));
        }
        let close = match self.current().text {
            "(" => ")",
            "{" => "}",
            _ => "]",
        };
        self.advance();
        loop {
            let t = self.current();
            if self.eat(close) {
                return Ok(t.pos);
            }
            match t.text {
                "(" | "[" | "#[" | "#![" | "{" => {
                    self.skip_group(depth + 1)?;
                }
                ")" | "]" | "}" | "" => return Err(self.error(&format!("expected '{close}'"))),
                _ => self.advance(),
            }
        }
    }

    pub(super) fn skip_cfg_item(
        &mut self,
        attr: super::Token<'a>,
        field: bool,
    ) -> Result<(), ParseError> {
        self.eat("pub");
        // A bodyless axiom can span several lines. Consume exactly its
        // signature, without registering a declaration or asking for a grant.
        if !field && self.current().text == "axiom" && self.rest[1].text == "fn" {
            let item = airr_proof_ir::parse_proof_decl(self.rest.iter().map(|t| (t.kind, t.text)))
                .map_err(|error| self.error(&error.message))?;
            let end = self.rest[item.consumed - 1].pos;
            self.rest = &self.rest[item.consumed..];
            self.excluded_lines.push(self.doc_start(attr)..=end.line);
            return Ok(());
        }
        if matches!(self.current().text, "const" | "proof") && self.rest[1].text == "fn" {
            self.advance();
        }
        let body = matches!(self.current().text, "fn" | "struct");
        let mut type_depth = 0;
        let mut end = self.current().pos;
        if matches!(self.current().text, "" | "}" | "," | ";") {
            return Err(self.error("expected an item after cfg"));
        }
        loop {
            let t = self.current();
            if t.text == "{" {
                end = self.skip_group(0)?;
                if body {
                    break;
                }
                continue;
            }
            if matches!(t.text, ")" | "]") {
                return Err(self.error("unmatched closing delimiter"));
            }
            if matches!(t.text, ";" | "}" | "")
                || (field && type_depth == 0 && t.text == ",")
                || (!body && type_depth == 0 && t.kind == Kind::Newline)
            {
                if body && t.text != ";" {
                    return Err(self.error("expected a body for cfg item"));
                }
                break;
            }
            if matches!(t.text, "(" | "[" | "#[" | "#![") {
                end = self.skip_group(0)?;
            } else {
                if field {
                    match t.text {
                        "<" => type_depth += 1,
                        ">" if type_depth > 0 => type_depth -= 1,
                        _ => {}
                    }
                }
                end = t.pos;
                self.advance();
            }
        }
        self.excluded_lines.push(self.doc_start(attr)..=end.line);
        Ok(())
    }
}
