use super::{Grammar, MacroInput, ParseError, Template, TypeName};

impl<'a> Grammar<'_, 'a> {
    pub(super) fn macro_input(&mut self, depth: usize) -> Result<MacroInput<'a>, ParseError> {
        if self.current().text != "[" {
            return Err(self.error("expected '[' after macro name in an AirR template; use unsafe rust for Rust macro tokens"));
        }
        self.open();
        let mut expressions = Vec::new();
        let mut repeat = false;
        while self.current().text != "]" {
            let mut expr = Vec::new();
            self.expression(&mut expr, 0, depth + 1)?;
            expressions.push(expr);
            if expressions.len() == 1 && self.eat(";") {
                self.newlines();
                if self.current().text == "]" {
                    return Err(self.error("expected a repeat count"));
                }
                repeat = true;
            } else if repeat || !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require("]", "expected ']' after macro arguments")?;
        self.parentheses -= 1;
        Ok(MacroInput {
            repeat,
            expressions,
        })
    }

    // The initial const fn template interface accepts a quoted call. Its
    // arguments are spliced syntax, so no user expression executes here.
    pub(super) fn template(
        &mut self,
        function: &super::Function<'a>,
    ) -> Result<Template<'a>, ParseError> {
        if function.is_generic()
            || function.infer_raises
            || function.raises.is_some()
            || function.return_origins.is_reference()
        {
            return Err(self.error("expected a plain expression template signature"));
        }
        let params = &function.parameters;
        let types: Vec<_> = params
            .iter()
            .map(|p| match &p.ty {
                Some(TypeName::Named(name)) if !p.mutable && !p.reference => name.as_str(),
                _ => "",
            })
            .collect();
        let repeat =
            match types.as_slice() {
                ["syntax::ExprList"] => false,
                ["syntax::Expr", "syntax::Expr"] => true,
                _ => return Err(self.error(
                    "an expression template takes syntax::ExprList or two syntax::Expr parameters",
                )),
            };
        self.newlines();
        self.require("{", "expected template body")?;
        self.newlines();
        self.require("quote", "expected a quoted call in expression template")?;
        self.require("{", "expected '{' after quote")?;
        self.newlines();
        let callee = self.path(false)?.join("::");
        self.require("(", "expected a call inside quote")?;
        self.newlines();
        let mut splices = Vec::new();
        while self.current().text != ")" {
            self.require("splice", "expected splice(parameter) in quoted call")?;
            self.require("(", "expected '(' after splice")?;
            let param = self.identifier()?;
            splices.push(
                params
                    .iter()
                    .position(|p| p.name == param.text)
                    .ok_or_else(|| self.error("unknown splice parameter"))?,
            );
            self.require(")", "expected ')' after splice parameter")?;
            self.newlines();
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require(")", "expected ')' after quoted arguments")?;
        self.newlines();
        self.require("}", "expected '}' after quoted call")?;
        self.newlines();
        self.require("}", "expected '}' after template body")?;
        Ok(Template {
            name: function.name,
            public: function.public,
            repeat,
            callee,
            splices,
            pos: function.pos,
        })
    }
}
