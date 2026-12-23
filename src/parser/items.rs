use super::{
    Function, Grammar, HashSet, Import, Kind, ModuleDecl, NativeType, Parameter, ParseError,
    ReturnOrigins, SourceFile, Statement, Struct, TestCase, TypeName, unescape,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SignatureKind {
    Function,
    Inherent,
    Trait,
}

// Invert just the single-symbol sums supported by the vector checker.
// Borrowed slices use their exact length as a contract parameter.
fn length_offset(ty: &TypeName, parameter: &str) -> Option<i64> {
    let (family, _, index) = ty.indexed_parts()?;
    if matches!(index, TypeName::Named(n) if n == parameter) {
        return Some(0);
    }
    let TypeName::Applied {
        constructor,
        arguments,
    } = index
    else {
        return None;
    };
    if family == "Slice" || constructor != "#sum" {
        return None;
    }
    let mut found = false;
    let mut offset = 0i64;
    for term in arguments {
        match term {
            TypeName::Named(n) if n == parameter && !found => found = true,
            TypeName::Const(super::ConstLiteral::Integer(k)) if *k >= 0 => {
                offset = offset.checked_add(i64::try_from(*k).ok()?)?;
            }
            _ => return None,
        }
    }
    found.then_some(offset)
}

impl<'a> Grammar<'_, 'a> {
    // Both proof languages allow a by-value binder such as x: C<T>.
    // Route record contracts and explicit float decisions here. Leave dependent
    // families, instance binders and proof terms to the proof parser.
    fn contract_lemma(&mut self, file: &SourceFile<'a>) -> bool {
        let Some(end) = self
            .rest
            .iter()
            .skip(3)
            .position(|t| matches!(t.text, "by" | "{" | "fn" | "axiom" | "proof"))
        else {
            return false;
        };
        let (header, body) = self.rest[3..].split_at(end);
        if body[0].text != "by" {
            return false;
        }
        let Some(tactic) = body[1..]
            .iter()
            .find(|t| t.kind != Kind::Newline && t.text != "{")
        else {
            return false;
        };
        if matches!(tactic.text, "float_decide" | "interval" | "roundoff") {
            return true;
        }
        // A plain exact term can also mention a logical family
        // shadowed by a local type. Require a program projection.
        if !(tactic.text == "exact" && header.iter().any(|t| matches!(t.text, "." | "$"))
            || matches!(
                tactic.text,
                "auto" | "omega" | "grind" | "intro" | "unfold" | "apply"
            ))
        {
            return false;
        }
        let Some(start) = header.iter().position(|t| t.text == "(") else {
            return false;
        };
        if header
            .iter()
            .any(|t| matches!(t.text, "instance" | "implicit" | "Type"))
        {
            return false;
        }
        // Index forward declarations at most once, even in a file with
        // many proof-only definitions. A path can also name another module.
        let forward = self.forward_structs.get_or_insert_with(|| {
            body.windows(2)
                .filter(|pair| pair[0].text == "struct")
                .map(|pair| pair[1].text)
                .collect()
        });
        header[start..]
            .windows(3)
            .take_while(|pair| pair[0].text != ")")
            .any(|pair| {
                if pair[0].text != ":" {
                    return false;
                }
                let name = pair[1].text;
                if header[..start].iter().any(|t| t.text == name) {
                    return false;
                }
                if let Some(record) = file.structs.iter().find(|r| r.name == name) {
                    return record.refinement.is_none() && record.proof_field.is_none();
                }
                forward.contains(name)
                    || pair[2].text == "::"
                    || file.imports.iter().any(|i| {
                        i.alias == name
                            && !matches!(
                                i.path.as_slice(),
                                ["std", "nat", "Nat"]
                                    | ["std", "list", "List"]
                                    | ["std", "option", "Option"]
                            )
                    })
            })
    }

    pub(super) fn eat_fn(&mut self) -> Result<bool, ParseError> {
        if self.current().text == "function"
            && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name)
        {
            return Err(self.error("use 'fn' instead of 'function'"));
        }
        Ok(self.eat("fn"))
    }

    pub(super) fn item(
        &mut self,
        file: &mut SourceFile<'a>,
        names: &mut HashSet<&'a str>,
    ) -> Result<(), ParseError> {
        let pos = self.current().pos;
        if self
            .rest
            .get(1)
            .is_some_and(|t| matches!(t.text, ":=" | "="))
        {
            file.script.statements.push(self.statement()?);
            return Ok(());
        }
        let start = self.current();
        if self.current().text == "@" {
            let name = self
                .rest
                .get(1)
                .filter(|t| t.kind == Kind::Name)
                .map_or("test", |t| t.text);
            let args = if self.rest.get(2).is_some_and(|t| t.text == "(") {
                "(...)"
            } else {
                ""
            };
            return Err(self.error(&format!("write this attribute as #[{name}{args}]")));
        }
        let attrs = self.attributes()?;
        if let Some(condition) = attrs.disabled_by {
            if let [visibility, link, abi, kind, name, ..] = self.rest
                && (visibility.text, link.text, abi.text, kind.text) == ("pub", "extern", "\"C\"", "fn")
            {
                file.disabled_exports.push((name.text, condition));
            }
            if let [visibility, kind, name, rest @ ..] = self.rest
                && visibility.text == "pub"
                && matches!(
                    kind.text,
                    "mod"
                        | "fn"
                        | "struct"
                        | "enum"
                        | "trait"
                        | "type"
                        | "const"
                        | "proof"
                        | "axiom"
                )
                && name.kind == Kind::Name
            {
                let name = if matches!(kind.text, "const" | "proof" | "axiom") && name.text == "fn"
                {
                    rest.first().unwrap_or(name)
                } else {
                    name
                };
                file.disabled_exports.push((name.text, condition));
                if let Some((dual, _)) = attrs.to_dual {
                    file.disabled_exports.push((dual, condition));
                }
            }
            return self.skip_cfg_item(start, false);
        }
        if attrs.work.is_some() {
            let rest = &self.rest[usize::from(self.current().text == "pub")..];
            let mut words = rest.iter().map(|t| t.text);
            if attrs.test
                || attrs.tile
                || !matches!(
                    (words.next(), words.next()),
                    (Some("fn"), _) | (Some("proof"), Some("fn"))
                )
            {
                return Err(self.error("#[work] requires a host fn or proof fn"));
            }
        }
        if attrs.plan.is_some()
            && (attrs.test
                || attrs.tile
                || !matches!(
                    self.rest.iter().find(|t| t.text != "pub").map(|t| t.text),
                    Some("fn")
                ))
        {
            return Err(self.error("#[plan] requires an ordinary host function"));
        }
        if !attrs.search_rules.is_empty() || attrs.to_dual.is_some() {
            let rest = &self.rest[usize::from(self.current().text == "pub")..];
            if attrs.test
                || !rest.first().is_some_and(|t| t.text == "proof")
                || !rest.get(1).is_some_and(|t| t.text == "fn")
            {
                return Err(self.error(if attrs.to_dual.is_some() {
                    "#[to_dual] requires a proof fn"
                } else {
                    "#[aesop] or #[simp] requires a proof fn"
                }));
            }
        }
        if self.current().text == "export"
            && let Some(next) = self.rest.get(1)
            && next.kind == Kind::Name
        {
            return Err(self.error(match next.text {
                "function" => "use 'pub fn' instead of 'export function'",
                "extern" | "unsafe" => "ABI export declarations are not supported here",
                _ => "use 'pub' instead of 'export'",
            }));
        }
        if (attrs.derive_clone || attrs.derive_copy || attrs.structural.any())
            && !matches!(
                self.rest.iter().find(|t| t.text != "pub").map(|t| t.text),
                Some("struct" | "enum")
            )
        {
            return Err(self.error("derive applies to a struct or enum"));
        }
        if (attrs.no_alloc || attrs.pure)
            && (attrs.test
                || attrs.tile
                || !matches!(
                    self.rest.iter().find(|t| t.text != "pub").map(|t| t.text),
                    Some("fn" | "extern")
                ))
        {
            return Err(self.error("#[no_alloc] and #[pure] require an ordinary host function"));
        }
        if attrs.test {
            if attrs.tile {
                return Err(self.error("#[tile] cannot mark a test"));
            }
            if attrs.panic.is_some() {
                return Err(self.error("panic attributes apply to functions"));
            }
            file.tests.push(self.test_case(names, pos, attrs)?);
            return Ok(());
        }
        if attrs.ignore || attrs.expected_error.is_some() {
            return Err(self.error("expected #[test] with this test attribute"));
        }
        let public = self.eat("pub");
        if self.current().text == "proof" && self.rest[1].text == "impl" {
            if public || attrs.tile || attrs.panic.is_some() {
                return Err(self.error("expected a plain proof impl"));
            }
            self.advance();
            self.advance();
            file.proof_impls.push(self.proof_impl()?);
            return Ok(());
        }
        if matches!(self.current().text, "proof" | "axiom") && self.rest[1].text == "fn" {
            if attrs.tile || attrs.panic.is_some() {
                return Err(self.error("proof fn cannot have tile or panic attributes"));
            }
            // Borrowed parameters and indexed slices are unambiguous.
            let mut parameters = self
                .rest
                .iter()
                .skip(4)
                .take_while(|t| !matches!(t.text, ")" | "{" | "requires" | "ensures" | "by"));
            let mut implicit = false;
            let mut index = false;
            if self.current().text == "proof"
                && (parameters.any(|t| {
                    if matches!(t.text, "ref" | "mut") || (index && t.text == "(") {
                        return true;
                    }
                    implicit |= t.text == "implicit";
                    index = implicit && t.text == ">";
                    false
                }) || self.contract_lemma(file))
            {
                if attrs.to_dual.is_some() {
                    return Err(self.error("to_dual requires an order proof"));
                }
                if attrs.search_rules.iter().any(|rule| rule.penalty < 0) {
                    return Err(self.error("contract lemmas cannot be norm rules"));
                }
                self.advance();
                self.advance();
                let name = self.identifier()?;
                let mut lemma = self.signature(name, SignatureKind::Function)?;
                lemma.public = public;
                self.lemma_body(&mut lemma)?;
                lemma.contract.work = attrs.work;
                lemma.contract.search_rules = attrs.search_rules;
                file.lemmas.push(lemma);
                return Ok(());
            }
            let (notes, progress) = self.proof_progress()?;
            #[cfg(not(feature = "compiler"))]
            drop(progress);
            let tokens = self.rest.iter().enumerate().map(|(i, t)| {
                if notes.contains(&i) {
                    (Kind::Skip, "")
                } else {
                    (t.kind, t.text)
                }
            });
            let item = airr_proof_ir::parse_proof_decl(tokens)
                .map_err(|error| {
                    let token = self.rest[error.token];
                    ParseError {
                        diagnostic: super::Diagnostic::new("ParseError", token.pos, error.message),
                        incomplete: token.kind == Kind::End,
                    }
                })?;
            if attrs.search_rules.iter().any(|r| r.simp_priority.is_some()) {
                let rewrite = match &item.proof {
                    airr_proof_ir::ProofSource::Claim(c) => {
                        c.conclusion.first().is_some_and(|p| p.is_rewrite_relation())
                    }
                    airr_proof_ir::ProofSource::Equation(_)
                    | airr_proof_ir::ProofSource::Dependent(_) => true,
                    _ => false,
                };
                if !rewrite {
                    return Err(self.error("#[simp] requires an equality conclusion or equivalence"));
                }
            }
            let original = super::ProofDecl {
                #[cfg(feature = "compiler")]
                work: attrs.work,
                #[cfg(feature = "compiler")]
                progress,
                #[cfg(feature = "compiler")]
                body_span: (notes.start > 0 && notes.start < item.consumed).then(|| {
                    self.rest[notes.start - 1].start + 1..self.rest[item.consumed - 1].start
                }),
                #[cfg(feature = "compiler")]
                planned: notes.start > 0
                    && notes.end == item.evidence_token
                    && self.rest[notes.end..item.consumed]
                        .iter()
                        .filter(|t| t.kind != Kind::Newline)
                        .map(|t| t.text)
                        .eq(["plan", "(", ")", "}"]),
                search_rules: attrs.search_rules,
                positions: match &item.proof {
                    // A standalone tactic may reopen this proof for refinement.
                    // Its generated terms all point at the same source location.
                    airr_proof_ir::ProofSource::Local(_) if !cfg!(feature = "query") => {
                        vec![self.rest[item.evidence_token].pos]
                    }
                    _ => self.rest[..item.consumed].iter().map(|t| t.pos).collect(),
                },
                proof: item.proof,
                public,
                pos: self.rest[item.name_token].pos,
                evidence: self.rest[item.evidence_token].pos,
            };
            if let Some((name, pos)) = attrs.to_dual {
                let airr_proof_ir::ProofSource::Claim(claim) = &original.proof else {
                    return Err(self.error("to_dual requires an order proof"));
                };
                let dual = claim.to_dual(name, &file.proof_duals).map_err(|error| ParseError {
                    diagnostic: super::Diagnostic::new("ParseError", pos, error.to_string()),
                    incomplete: false,
                })?;
                file.proof_duals.insert(claim.name, name);
                file.proof_duals.insert(name, claim.name);
                file.proofs.push(super::ProofDecl {
                    #[cfg(feature = "compiler")]
                    work: None,
                    #[cfg(feature = "compiler")]
                    progress: Vec::new(),
                    #[cfg(feature = "compiler")]
                    body_span: None,
                    #[cfg(feature = "compiler")]
                    planned: original.planned,
                    search_rules: Vec::new(),
                    positions: original.positions.clone(),
                    proof: airr_proof_ir::ProofSource::Claim(dual),
                    public,
                    pos,
                    evidence: original.evidence,
                });
            }
            file.proofs.push(original);
            self.rest = &self.rest[item.consumed..];
            return Ok(());
        }
        #[cfg(feature = "cpp-codegen")]
        let extern_c = self.eat("extern");
        #[cfg(feature = "cpp-codegen")]
        if extern_c && (!public || attrs.tile || !self.eat("\"C\"") || self.current().text != "fn") {
            return Err(self.error("a C export requires pub extern \"C\" fn"));
        }
        let is_async = self.current().text == "async"
            && self
                .rest
                .get(1)
                .is_some_and(|t| t.text == "fn" || t.text == "function");
        if is_async {
            self.advance();
            if attrs.tile {
                return Err(self.error("async fn requires the host backend"));
            }
        }
        let const_fn = self.current().text == "const" && self.rest[1].text == "fn";
        if const_fn {
            if is_async || attrs.tile || attrs.panic.is_some() {
                return Err(
                    self.error("const fn cannot be async, #[tile] or have panic attributes")
                );
            }
            self.advance();
        }
        let is_function = self.eat_fn()?;
        if attrs.tile && !is_function {
            return Err(self.error("#[tile] applies to a function"));
        }
        if attrs.panic.is_some() && (attrs.tile || !is_function) {
            return Err(self.error("panic attributes apply to host functions"));
        }
        if is_function {
            let token = self.identifier()?;
            let mut function = self.signature(token, SignatureKind::Function)?;
            function.public = public;
            #[cfg(feature = "cpp-codegen")]
            if extern_c {
                if token.text == "main" || function.is_generic() {
                    return Err(self.error("a C export requires a concrete function other than main"));
                }
                function.extern_c = true;
            }
            function.tile = attrs.tile;
            function.no_alloc = attrs.no_alloc;
            function.pure = attrs.pure;
            function.const_only = const_fn;
            if const_fn
                && matches!(&function.returns, Some(TypeName::Named(name)) if name == "syntax::Expr")
            {
                let template = self.template(&function)?;
                if file.templates.iter().any(|t| {
                    t.name == template.name
                        && (t.repeat == template.repeat || t.public != template.public)
                }) {
                    return Err(
                        self.error("duplicate expression template or inconsistent visibility")
                    );
                }
                file.templates.push(template);
                return Ok(());
            }
            function.is_async = is_async;
            function.allow_panic = attrs.panic == Some(true);
            if matches!(&function.returns, Some(TypeName::Named(n)) if n == "Prop") {
                if attrs.plan.is_some()
                    || attrs.work.is_some()
                    || is_async
                    || const_fn
                    || attrs.tile
                    || attrs.no_alloc
                    || attrs.pure
                    || attrs.panic.is_some()
                    || function.raises.is_some()
                    || function.infer_raises
                    || function.return_origins.is_reference()
                {
                    return Err(self.error("a predicate must be a pure fn returning Prop"));
                }
                let body = self.predicate_body(&mut function)?;
                file.relations.push((function, body));
                return Ok(());
            }
            self.contracted_body(&mut function)?;
            function.contract.work = attrs.work;
            if let Some(tokens) = attrs.plan {
                file.sample_tokens.push((file.functions.len(), tokens));
            }
            if let Some(last) = function.body.last_mut() {
                super::hint_expression(&mut last.expression, function.returns.as_ref());
            }
            file.functions.push(function);
        } else if self.current().text == "type"
            && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name)
        {
            self.advance();
            let name = self.identifier()?;
            let mut bound = None;
            let parameters = self.parameters_with_bound(Some(&mut bound))?;
            self.require("=", "expected '=' before type alias target")?;
            self.newlines();
            let target = self.type_name()?;
            if self.eat("where") {
                let constraint = self.refinement(&parameters, &target, bound)?;
                file.structs.push(Struct {
                    name: name.text,
                    public,
                    pos: name.pos,
                    parameters,
                    positional: false,
                    private_fields: vec![0],
                    fields: vec![("value".into(), target, name.pos)],
                    proof_field: None,
                    invariants: vec![],
                    sequence_model: None,
                    refinement: Some(constraint),
                    derive_clone: false,
                    derive_copy: false,
                    structural: Default::default(),
                });
                return Ok(());
            }
            if bound.is_some() {
                return Err(self.error("expected a sorted vector refinement after the trait bound"));
            }
            file.type_aliases.push(super::TypeAlias {
                name: name.text,
                public,
                pos: name.pos,
                parameters,
                target,
            });
        } else if self.current().text == "const" && self.rest[1].text == "assert" {
            if public {
                return Err(self.error("const assert cannot be public"));
            }
            let at = self.current().pos;
            self.advance();
            self.advance();
            let mut condition = vec![];
            self.expression(&mut condition, 0, 0)?;
            file.assertions
                .push((Statement::from_expression(condition), at));
        } else if self.current().text == "const"
            && !matches!(self.rest[1].text, "{" | "if" | "match" | "for")
        {
            self.advance();
            let name = self.identifier()?;
            self.require(":", "const requires a type annotation")?;
            let ty = self.type_name()?;
            self.require("=", "expected '=' before constant initializer")?;
            self.newlines();
            let mut expression = Vec::new();
            self.expression(&mut expression, 0, 0)?;
            super::hint_expression(&mut expression, Some(&ty));
            file.constants.push(super::Constant {
                name: name.text,
                public,
                pos: name.pos,
                ty,
                expression,
            });
        } else if self.current().text == "comptime" && self.rest[1].kind == Kind::Name {
            return Err(self.error("use 'const' instead of 'comptime'"));
        } else if self.eat("mod") {
            let token = self.identifier()?;
            let name = token.text;
            let doc_start = self.doc_start(start);
            let mut end_line = token.pos.line;
            let inline = if self.eat("{") {
                let mut nested = SourceFile::default();
                let mut tests = HashSet::new();
                self.newlines();
                let disabled = self.inner_cfg(doc_start, true, &mut nested.no_panic)?;
                while self.current().text != "}" {
                    if self.current().kind == Kind::End {
                        return Err(self.error("expected '}' after inline module"));
                    }
                    self.item(&mut nested, &mut tests)?;
                    if !self.eat(";")
                        && self.current().text != "}"
                        && self.current().kind != Kind::Newline
                    {
                        return Err(self.error("expected end of module item"));
                    }
                    self.newlines();
                }
                end_line = self.current().pos.line;
                self.advance();
                if disabled {
                    return Ok(());
                }
                super::samples::resolve(self.source, &mut nested, None, self.cfg)?;
                Some(nested)
            } else {
                None
            };
            file.modules.push(ModuleDecl {
                name,
                public,
                pos,
                doc_start,
                end_line,
                inline,
            });
        } else if self.eat("trait") {
            file.traits.push(self.trait_item(public)?);
        } else if !public && self.eat("impl") {
            self.impl_block(file)?;
        } else if self.eat("enum") {
            let name = self.identifier()?;
            let list_predicate = self.current().text == "<"
                && self.rest.windows(2)
                    .take_while(|ts| ts[0].text != "{")
                    .any(|ts| ts[0].text == "->" && ts[1].text == "Prop");
            if self.current().text == "(" || list_predicate {
                if attrs.derive_clone || attrs.derive_copy || attrs.structural.any() {
                    return Err(self.error("cannot derive runtime traits for a proposition"));
                }
                file.predicates.push(if list_predicate {
                    self.list_predicate_item(name, public)?
                } else {
                    self.predicate_item(name, public)?
                });
            } else {
                file.enums.push(self.enum_item(
                    name,
                    public,
                    attrs.derive_clone,
                    attrs.derive_copy,
                    attrs.structural,
                )?);
            }
        } else if self.eat("struct") {
            let name = self.identifier()?.text;
            let parameters = self.type_parameters()?;
            self.newlines();
            let bound =
                if self.current().text == "(" && self.rest.get(2).is_some_and(|t| t.text == ":") {
                    self.open();
                    let n = self.identifier()?.text;
                    self.require(":", "expected ':' before bound type")?;
                    self.require("Nat", "expected a Nat bound")?;
                    self.close()?;
                    self.newlines();
                    Some(n)
                } else {
                    None
                };
            let positional = self.current().text == "(";
            let mut fields = vec![];
            let mut proof_field = None;
            let mut invariants = Vec::new();
            let mut sequence_model = None;
            let mut private_fields = vec![];
            if positional {
                self.open();
                while self.current().text != ")" {
                    let field_pos = self.current().pos;
                    if !self.eat("pub") {
                        private_fields.push(fields.len());
                    }
                    fields.push((fields.len().to_string(), self.type_name()?, field_pos));
                    self.newlines();
                    if !self.eat(",") {
                        break;
                    }
                    self.newlines();
                }
                self.close()?;
            } else {
                self.require("{", "expected '{' before struct fields")?;
                self.newlines();
                while self.current().text != "}" {
                    let start = self.current();
                    if start.text == "#[" && self.cfg_only_attributes()? {
                        self.skip_cfg_item(start, true)?;
                    } else if start.text == "model" && self.rest[1].text != ":" {
                        if sequence_model.is_some() || proof_field.is_some() {
                            return Err(self.error("expected a single sequence model"));
                        }
                        self.advance();
                        sequence_model = Some(self.sequence_model()?);
                    } else if start.text == "invariant" && self.rest[1].text != ":" {
                        if fields.is_empty() || proof_field.is_some() {
                            return Err(self.error("expected data fields before struct invariant"));
                        }
                        self.advance();
                        invariants.push(self.clause()?);
                    } else if sequence_model.is_some() {
                        return Err(self.error("struct model must follow all fields"));
                    } else if !invariants.is_empty() {
                        return Err(self.error("struct invariants must follow all fields"));
                    } else if start.text == "proof"
                        && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name)
                    {
                        if proof_field.is_some() {
                            return Err(self.error("expected a single proof field"));
                        }
                        self.advance();
                        let field = self.identifier()?;
                        if fields.iter().any(|(n, _, _)| *n == field.text) {
                            return Err(self.error("duplicate proof field"));
                        }
                        self.require(":", "expected ':' before proof field type")?;
                        let (index, claim) = if let Some(n) = bound {
                            let index = self.identifier()?.text;
                            self.require("<", "expected a strict upper bound")?;
                            if self.identifier()?.text != n || index == n || field.text == n {
                                return Err(self.error(
                                    "expected a field strictly below the declared Nat bound",
                                ));
                            }
                            (index, super::FieldClaim::Below(n))
                        } else {
                            let predicate = self.path(false)?.join("::");
                            self.require("(", "expected a predicate applied to a preceding field")?;
                            let index = self.identifier()?.text;
                            self.require(")", "expected ')' after proof index")?;
                            (index, super::FieldClaim::Predicate(predicate))
                        };
                        if !fields.iter().any(|(n, _, _)| *n == index) {
                            return Err(self.error("proof index must name a preceding field"));
                        }
                        proof_field = Some(super::ProofField {
                            name: field.text,
                            claim,
                            index,
                            pos: field.pos,
                        });
                    } else {
                        if proof_field.is_some() {
                            return Err(self.error("the proof field must follow the value field"));
                        }
                        if !self.eat("pub") {
                            private_fields.push(fields.len());
                        }
                        let field = self.identifier()?;
                        if fields.iter().any(|(n, _, _)| *n == field.text) {
                            return Err(self.error(&format!("duplicate field {}", field.text)));
                        }
                        self.require(":", "expected ':' after field name")?;
                        fields.push((field.text.into(), self.type_name()?, field.pos));
                    }
                    if !self.eat(",")
                        && self.current().kind != Kind::Newline
                        && self.current().text != "}"
                    {
                        return Err(self.error("expected a comma, newline or '}' after field"));
                    }
                    self.newlines();
                }
                self.advance();
            }
            if bound.is_some() && proof_field.is_none() {
                return Err(self.error("expected a proof of the strict upper bound"));
            }
            file.structs.push(Struct {
                refinement: None,
                invariants,
                sequence_model,
                proof_field,
                positional,
                private_fields,
                derive_clone: attrs.derive_clone,
                derive_copy: attrs.derive_copy,
                structural: attrs.structural,
                name,
                parameters,
                public,
                pos,
                fields,
            });
        } else if self.eat("use") {
            let path = self.path_segments(!public, super::PathContext::Import)?;
            if self.eat("::") || self.eat(".") {
                self.require("{", "expected '{' before imported names")?;
                self.newlines();
                loop {
                    let name = self.import_segment()?;
                    let mut member = path.clone();
                    member.push(name.text);
                    let alias = self.import_alias(name.text)?;
                    file.imports.push(Import {
                        path: member, alias, public, pos: name.pos, source: None, module_only: false,
                    });
                    self.newlines();
                    if !self.eat(",") { break; }
                    self.newlines();
                    if self.current().text == "}" { break; }
                }
                self.require("}", "expected '}' after imported names")?;
                return Ok(());
            }
            let last = path[path.len() - 1];
            let alias = self.import_alias(last)?;
            file.imports.push(Import {
                path,
                alias,
                public,
                pos,
                source: None,
                module_only: false,
            });
        } else if public {
            return Err(self.error("expected mod, fn, struct, trait or use after visibility"));
        } else if self.eat("module") {
            let name = self.identifier()?.text;
            if file.declared_name.replace(name).is_some() {
                return Err(self.error("duplicate module name"));
            }
        } else if self.current().text == "library"
            && self.rest.get(1).is_some_and(|t| t.text == "(")
        {
            self.advance();
            self.advance();
            let path = self.path(true)?;
            let source = if self.eat(",") {
                self.require("path", "local library sources use path")?;
                self.require("=", "expected '=' after path")?;
                let t = self.current();
                if t.kind != Kind::Text {
                    return Err(self.error("expected a quoted library path"));
                }
                self.advance();
                Some(unescape(&t.text[1..t.text.len() - 1]).map_err(|why| self.error(why))?)
            } else {
                None
            };
            self.require(")", "expected ')' after local module path")?;
            // The bundled GPU package is also available under std::gpu.
            let mut path = path;
            if source.is_none()
                && matches!(
                    path.as_slice(),
                    ["airr", "gpu"] | ["airr", "gpu", "tile" | "layout" | "*"] | ["airr", "gpu", "tile" | "layout", "*"]
                )
            {
                path[0] = "std";
            }
            file.imports.push(Import {
                alias: path[path.len() - 1],
                path,
                public: false,
                pos,
                source,
                module_only: true,
            });
        } else {
            file.script.statements.push(self.statement()?);
        }
        Ok(())
    }

    fn import_alias(&mut self, name: &'a str) -> Result<&'a str, ParseError> {
        if name != "*" && self.eat("as") {
            return Ok(self.identifier()?.text);
        }
        if Self::needs_import_alias(name) {
            return Err(self.error("a quoted import name needs an alias with 'as'"));
        }
        Ok(name)
    }

    pub(super) fn type_name(&mut self) -> Result<TypeName, ParseError> {
        self.nested_type(0)
    }

    fn nested_type(&mut self, depth: usize) -> Result<TypeName, ParseError> {
        if depth >= 128 {
            return Err(self.error("type nested too deeply"));
        }
        if self.current().text == "ref" && self.rest.get(1).is_some_and(|t| t.text == "[") {
            self.advance();
            self.open();
            let mut sources = Vec::new();
            loop {
                let source = self.identifier()?.text.to_string();
                if sources.contains(&source) {
                    return Err(self.error("duplicate marker borrow source"));
                }
                sources.push(source);
                self.newlines();
                if !self.eat(",") {
                    break;
                }
                self.newlines();
            }
            self.require("]", "expected ']' after marker borrow sources")?;
            self.parentheses -= 1;
            return Ok(TypeName::SourcedRef {
                sources,
                item: Box::new(self.nested_type(depth + 1)?),
            });
        }
        if self.current().text == "dyn" && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name) {
            self.advance();
            let name = self.path(false)?.join("::");
            let mut sources = Vec::new();
            if self.eat("+") {
                self.require("ref", "expected ref after '+' in trait object type")?;
                self.require("[", "expected '[' before borrow sources")?;
                loop {
                    let source = self.identifier()?.text.to_string();
                    if sources.contains(&source) {
                        return Err(self.error("duplicate trait object borrow source"));
                    }
                    sources.push(source);
                    if !self.eat(",") {
                        break;
                    }
                }
                self.require("]", "expected ']' after borrow sources")?;
            }
            return Ok(TypeName::Dyn { name, sources });
        }
        let legacy = (self.current().text == "Vector")
            .then(|| self.error("use 'Vec<T>' instead of 'Vector<T>'"));
        if self.current().text == "(" {
            let (mut arguments, comma) = self.type_list(depth, false)?;
            return if arguments.is_empty() {
                Ok(TypeName::Named("Null".into()))
            } else if arguments.len() == 1 && !comma {
                Ok(arguments.pop().unwrap())
            } else {
                Ok(TypeName::Tuple(arguments))
            };
        }
        let name = self.path(false)?.join("::");
        if name == "fn" && self.current().text == "(" {
            return Ok(TypeName::Applied {
                constructor: "#fn".into(),
                arguments: self.type_list(depth, false)?.0,
            });
        }
        if self.eat("(") {
            let bound = self.nat_bound()?;
            self.require(")", "expected ')' after Nat bound")?;
            return Ok(TypeName::Applied {
                constructor: name,
                arguments: vec![TypeName::Applied {
                    constructor: "#index".into(),
                    arguments: vec![bound],
                }],
            });
        }
        if self.eat("<") {
            let mut arguments = vec![self.nested_type(depth + 1)?];
            while self.eat(",") {
                if name == "Array" && arguments.len() == 1 {
                    arguments.push(self.array_length()?);
                } else {
                    arguments.push(self.nested_type(depth + 1)?);
                }
            }
            self.require(">", "expected '>' after type arguments")?;
            if self.eat("(") {
                let length = self.array_length()?;
                self.require(")", "expected ')' after length index")?;
                arguments.push(TypeName::Applied {
                    constructor: "#index".into(),
                    arguments: vec![length],
                });
            } else if let Some(error) = legacy {
                return Err(error);
            }
            Ok(TypeName::Applied {
                constructor: name,
                arguments,
            })
        } else {
            Ok(TypeName::Named(name))
        }
    }

    pub(super) fn type_list(
        &mut self,
        depth: usize,
        callable: bool,
    ) -> Result<(Vec<TypeName>, bool), ParseError> {
        self.open();
        let mut arguments = vec![];
        let mut comma = false;
        while self.current().text != ")" {
            let mutable = callable && self.eat("mut");
            let slice = mutable && self.eat("[");
            let mut ty = self.nested_type(depth + 1)?;
            if slice {
                self.require("]", "expected ']' after slice element")?;
                ty = TypeName::Applied {
                    constructor: "Vec".into(),
                    arguments: vec![ty],
                };
            }
            if mutable {
                ty = TypeName::Applied {
                    constructor: if slice { "#mut_slice" } else { "#mut" }.into(),
                    arguments: vec![ty],
                };
            }
            arguments.push(ty);
            self.newlines();
            if !self.eat(",") {
                break;
            }
            comma = true;
            self.newlines();
        }
        self.close()?;
        Ok((arguments, comma))
    }

    pub(super) fn generic_parameters(
        &mut self,
        mut values: Option<&mut Vec<super::ConstParameter<'a>>>,
    ) -> Result<super::GenericParameters<'a>, ParseError> {
        let mut generics = vec![];
        let mut bounds = vec![];
        if self.eat("<") {
            loop {
                if self.current().text == "comptime" && self.rest[1].kind == Kind::Name {
                    return Err(self.error("use 'const' instead of 'comptime'"));
                }
                let constant = self.eat("const");
                let parameter = self.identifier()?.text;
                if parameter == "Self"
                    || generics.contains(&parameter)
                    || values
                        .as_ref()
                        .is_some_and(|v| v.iter().any(|p| p.name == parameter))
                    || NativeType::named(parameter).is_some()
                {
                    return Err(
                        self.error(&format!("invalid or duplicate type parameter {parameter}"))
                    );
                }
                if constant {
                    let Some(params) = values.as_deref_mut() else {
                        return Err(self.error("const parameters require a free function"));
                    };
                    self.require(":", "expected ':' after const parameter")?;
                    let ty = self.identifier()?.text;
                    if !matches!(ty, "usize" | "i64" | "bool") {
                        return Err(self.error("const parameter must have type usize, i64 or bool"));
                    }
                    params.push(super::ConstParameter {
                        index: generics.len() + params.len(),
                        name: parameter,
                        ty,
                    });
                } else {
                    generics.push(parameter);
                }
                if !constant && self.eat(":") {
                    loop {
                        bounds.push((parameter, self.trait_ref()?));
                        if !self.eat("+") {
                            break;
                        }
                    }
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.require(">", "expected '>' after type parameters")?;
        }
        Ok((generics, bounds))
    }

    pub(super) fn signature(
        &mut self,
        token: super::Token<'a>,
        kind: SignatureKind,
    ) -> Result<Function<'a>, ParseError> {
        let method = kind != SignatureKind::Function;
        let mut const_parameters = vec![];
        let (generics, bounds) =
            self.generic_parameters((!method).then_some(&mut const_parameters))?;
        self.require("(", "expected '(' after function name")?;
        self.newlines();
        let implicit = !method
            && self.current().text == "implicit"
            && self.rest.get(1).is_some_and(|t| t.kind == Kind::Name);
        if implicit {
            self.advance();
        }
        let mut positions = super::SignaturePositions::default();
        let mut parameters = self.parameters(")", kind != SignatureKind::Trait, &mut positions)?;
        if implicit {
            let n = &parameters[0];
            if n.reference
                || n.mutable
                || !n.ty.as_ref().is_some_and(TypeName::is_nat)
                || parameters.iter().any(|p| p.default.is_some())
            {
                return Err(self.error("expected a leading implicit Nat length without defaults"));
            }
            let (vector, offset) = parameters
                .iter()
                .enumerate()
                .filter_map(|(i, p)| Some((i, length_offset(p.ty.as_ref()?, n.name)?)))
                .min_by_key(|&(_, offset)| offset)
                .ok_or_else(|| {
                    self.error("implicit Nat length needs a matching vector parameter")
                })?;
            parameters[0].default = Some(Box::new(super::DefaultArgument::VectorLength {
                vector,
                offset,
            }));
        }
        if parameters
            .iter()
            .any(|p| const_parameters.iter().any(|c| c.name == p.name))
        {
            return Err(self.error("duplicate parameter and const parameter name"));
        }
        let after_parameters = self.rest;
        self.newlines();
        if !matches!(self.current().text, "!" | "raises" | "->") {
            self.rest = after_parameters;
        }
        let infer_raises = self.eat("!");
        let raises = if infer_raises {
            None
        } else if self.eat("raises") {
            let mut effects = vec![self.path(false)?.join("::")];
            while self.eat("|") {
                effects.push(self.path(false)?.join("::"));
            }
            if effects == ["Never"] {
                None
            } else {
                if effects
                    .iter()
                    .any(|e| matches!(e.as_str(), "auto" | "Never"))
                {
                    return Err(self.error("expected an explicit error type"));
                }
                Some(effects)
            }
        } else {
            None
        };
        let (mut returns, return_origins) = if self.eat("->") {
            let origins = self.return_origins(&parameters, method)?;
            (Some(self.type_name()?), origins)
        } else {
            (None, ReturnOrigins::Value)
        };
        let marker_lifetimes = super::MarkerLifetimes::extract(&mut parameters, returns.as_mut())
            .map_err(|message| {
            let mut error = self.error(&message);
            error.diagnostic.pos = token.pos;
            error
        })?;
        Ok(Function {
            #[cfg(feature = "analysis")]
            positions,
            contract: super::Contract::default(),
            const_parameters,
            const_only: false,
            #[cfg(feature = "cpp-codegen")]
            extern_c: false,
            marker_lifetimes,
            is_async: false,
            allow_panic: false,
            no_alloc: false,
            pure: false,
            name: token.text,
            pos: token.pos,
            generics,
            bounds,
            public: false,
            tile: false,
            parameters,
            returns,
            return_origins,
            raises,
            infer_raises,
            body: Vec::new(),
        })
    }

    fn return_origins(
        &mut self,
        parameters: &[Parameter<'a>],
        method: bool,
    ) -> Result<ReturnOrigins, ParseError> {
        if self.current().text != "ref" {
            return Ok(ReturnOrigins::Value);
        }
        // Resolve elision from the signature alone, including bodyless trait methods.
        if self.rest.get(1).is_none_or(|t| t.text != "[") {
            let mut borrowed = parameters
                .iter()
                .enumerate()
                .filter(|(_, p)| p.reference || p.mutable);
            let Some((index, parameter)) = borrowed.next() else {
                return Err(self
                    .error("cannot infer reference return source without a ref or mut parameter"));
            };
            let receiver = method && index == 0 && parameter.name == "self";
            if !receiver && let Some((_, other)) = borrowed.next() {
                let hint = match (parameter.name, other.name) {
                    ("_", name) | (name, "_") => {
                        format!("Use ref[{name}] or name the ignored parameter")
                    }
                    (a, b) => {
                        format!("Specify the candidates explicitly, e.g. ref[{a}] or ref[{a}, {b}]")
                    }
                };
                return Err(self.error(&format!("ambiguous reference return source. {hint}")));
            }
            self.advance();
            return Ok(ReturnOrigins::Parameters(vec![index]));
        }
        self.advance();
        self.open();
        if self.eat("static") {
            self.newlines();
            self.require("]", "static must be the only reference return source")?;
            self.parentheses -= 1;
            return Ok(ReturnOrigins::Static);
        }
        let mut origins = Vec::new();
        loop {
            let source = self.identifier()?;
            let index = parameters
                .iter()
                .position(|p| p.name == source.text && p.name != "_")
                .ok_or_else(|| self.error("unknown reference return source parameter"))?;
            if !parameters[index].reference && !parameters[index].mutable {
                return Err(self.error("reference return source must be a ref or mut parameter"));
            }
            if origins.contains(&index) {
                return Err(self.error("duplicate reference return source"));
            }
            origins.push(index);
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require("]", "expected ']' after reference return sources")?;
        self.parentheses -= 1;
        origins.sort_unstable();
        Ok(ReturnOrigins::Parameters(origins))
    }

    fn test_case(
        &mut self,
        names: &mut HashSet<&'a str>,
        pos: super::Position,
        _attrs: super::attributes::Attributes<'a>,
    ) -> Result<TestCase<'a>, ParseError> {
        self.eat("pub");
        let is_async = self.eat("async");
        if !self.eat_fn()? {
            return Err(self.error("expected a function after #[test]"));
        }
        if self.current().kind != Kind::Name {
            return Err(self.error("expected a test name"));
        }
        if !names.insert(self.current().text) {
            return Err(self.error(&format!("duplicate test {}", self.current().text)));
        }
        let name = self.identifier()?;
        self.require("(", "expected '(' after test name")?;
        self.newlines();
        self.require(")", "#[test] functions take no arguments")?;
        self.newlines();
        let returns = self.eat("->").then(|| self.type_name()).transpose()?;
        let mut body = self.body()?;
        if let Some(last) = body.last_mut() {
            super::hint_expression(&mut last.expression, returns.as_ref());
        }
        Ok(TestCase {
            is_async,
            returns,
            name: name.text,
            pos,
            ignored: _attrs.ignore,
            doc: false,
            expected_error: _attrs.expected_error,
            imports: vec![],
            body: Ok(body),
        })
    }

    pub(super) fn body(&mut self) -> Result<Vec<Statement<'a>>, ParseError> {
        self.nested_body(Self::parse_body)
    }

    // Chained conditionals have the same limits and scope as an explicit block.
    pub(super) fn nested_body(
        &mut self,
        parse: impl FnOnce(&mut Self) -> Result<Vec<Statement<'a>>, ParseError>,
    ) -> Result<Vec<Statement<'a>>, ParseError> {
        if self.body_depth >= 128 {
            return Err(self.error("blocks nested too deeply"));
        }
        self.body_depth += 1;
        let parentheses = std::mem::take(&mut self.parentheses);
        let body = crate::with_stack(|| parse(self));
        self.body_depth -= 1;
        self.parentheses = parentheses;
        body
    }

    fn parse_body(&mut self) -> Result<Vec<Statement<'a>>, ParseError> {
        self.newlines();
        self.require("{", "expected '{' before body")?;
        self.newlines();
        let mut body = Vec::new();
        while self.current().text != "}" {
            if self.current().kind == Kind::End {
                return Err(self.error("expected '}' after body"));
            }
            let start = self.current();
            if start.text == "#[" && self.cfg_only_attributes()? {
                self.skip_cfg_item(start, false)?;
            } else if start.text == "progress" && self.rest.get(1).is_some_and(|t| t.text == "!") {
                self.progress()?;
            } else if start.text == "proof" && self.rest.get(1).is_some_and(|t| t.text == "{") {
                body.push(self.local_proof()?);
            } else {
                body.push(self.statement()?);
            }
            if self.eat(";") {
                self.newlines();
                continue;
            }
            if self.current().text != "}"
                && !matches!(self.current().kind, Kind::Newline | Kind::End)
            {
                return Err(self.error("expected end of statement or '}'"));
            }
            self.newlines();
        }
        self.advance();
        Ok(body)
    }
}
