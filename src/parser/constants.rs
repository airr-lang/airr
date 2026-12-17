use super::{Expr, Grammar, Kind, ParseError, Statement};

pub struct ConstParameter<'a> {
    pub index: usize,
    pub name: &'a str,
    pub ty: &'a str,
}

// Keep the sign until the callee determines whether the argument is i64 or usize.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConstLiteral {
    Integer(i128),
    Bool(bool),
}

impl std::fmt::Display for ConstLiteral {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Integer(n) => write!(f, "{n}"),
            Self::Bool(b) => write!(f, "{b}"),
        }
    }
}

impl<'a> Grammar<'_, 'a> {
    pub(super) fn array_literal(
        &mut self,
        out: &mut Vec<(Expr<'a>, super::Position)>,
        depth: usize,
    ) -> Result<(), ParseError> {
        let pos = self.current().pos;
        self.open();
        let mut count = 0;
        let mut repeat = None;
        while self.current().text != "]" {
            self.expression(out, 0, depth + 1)?;
            count += 1;
            if count == 1 && self.eat(";") {
                self.newlines();
                let mut length = Vec::new();
                self.expression(&mut length, 0, depth + 1)?;
                repeat = Some(Box::new(Statement::from_expression(length)));
                break;
            }
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require("]", "expected ']' after array elements")?;
        self.parentheses -= 1;
        out.push((Expr::Array { count, repeat }, pos));
        Ok(())
    }

    pub(super) fn array_length(&mut self) -> Result<super::TypeName, ParseError> {
        self.index_sum(false)
    }

    pub(super) fn nat_bound(&mut self) -> Result<super::TypeName, ParseError> {
        self.index_sum(true)
    }

    fn index_sum(&mut self, arbitrary_precision: bool) -> Result<super::TypeName, ParseError> {
        use super::TypeName;
        let mut terms = Vec::new();
        loop {
            // A decimal that cannot fit a machine const is still a valid
            // Nat. Keep the token intact until the bound is resolved.
            let token = self.current();
            terms.push(
                if arbitrary_precision
                    && token.kind == Kind::Number
                    && token.text.bytes().all(|c| c.is_ascii_digit())
                    && token.text.parse::<u64>().is_err()
                {
                    self.advance();
                    TypeName::NatLiteral(token.text.into())
                } else if let Some(value) = self.const_literal()? {
                    TypeName::Const(value)
                } else {
                    TypeName::Named(self.path(false)?.join("::"))
                },
            );
            if !self.eat("+") {
                break;
            }
        }
        Ok(if terms.len() == 1 {
            terms.pop().unwrap()
        } else {
            TypeName::Applied {
                constructor: "#sum".into(),
                arguments: terms,
            }
        })
    }

    pub(super) fn const_for(&mut self, depth: usize) -> Result<Expr<'a>, ParseError> {
        let grouped = self.current().text == "(";
        if grouped {
            self.open();
        }
        let element = self.identifier()?.text;
        self.require("in", "expected 'in' after const for variable")?;
        let mut start = vec![];
        let mut end = vec![];
        self.expression(&mut start, 1, depth + 1)?;
        self.require("..", "const for expects an integer range")?;
        self.expression(&mut end, 1, depth + 1)?;
        if grouped {
            self.close()?;
        }
        Ok(Expr::ConstFor {
            element,
            bounds: Box::new([start, end].map(Statement::from_expression)),
            body: self.body()?,
        })
    }

    pub(super) fn const_literal(&mut self) -> Result<Option<ConstLiteral>, ParseError> {
        if self.eat("true") {
            return Ok(Some(ConstLiteral::Bool(true)));
        }
        if self.eat("false") {
            return Ok(Some(ConstLiteral::Bool(false)));
        }
        let negative = self.eat("-");
        if !negative && self.current().kind != Kind::Number {
            return Ok(None);
        }
        let value = self
            .current()
            .text
            .parse::<u64>()
            .map_err(|_| self.error("expected an integer const argument"))?;
        self.advance();
        let n = i128::from(value);
        Ok(Some(ConstLiteral::Integer(if negative { -n } else { n })))
    }

    pub(super) fn const_select(&mut self, depth: usize) -> Result<Expr<'a>, ParseError> {
        let conditional = self.eat("if");
        if !conditional {
            self.require("match", "expected const match")?;
        }
        let mut condition = vec![];
        self.expression(&mut condition, 0, depth + 1)?;
        let selector = Box::new(Statement::from_expression(condition));
        let mut arms = vec![];
        let mut discard = false;
        if conditional {
            arms.push((Some(ConstLiteral::Bool(true)), self.body()?));
            let rest = self.rest;
            self.newlines();
            let no = if self.eat("else") {
                self.body()?
            } else {
                self.rest = rest;
                discard = true;
                vec![]
            };
            arms.push((Some(ConstLiteral::Bool(false)), no));
        } else {
            self.require("{", "expected '{' after const match")?;
            self.newlines();
            while !self.eat("}") {
                let pattern = if self.eat("_") {
                    None
                } else {
                    Some(self.const_literal()?.ok_or_else(|| {
                        self.error("expected integer, bool or '_' in const match")
                    })?)
                };
                if arms.iter().any(|(p, _)| p.is_none() || *p == pattern) {
                    return Err(self.error("unreachable const match arm"));
                }
                self.require("=>", "expected '=>' in const match")?;
                self.newlines();
                let body = if self.current().text == "{" {
                    self.body()?
                } else {
                    let mut expr = vec![];
                    self.expression(&mut expr, 0, depth + 1)?;
                    vec![Statement::from_expression(expr)]
                };
                arms.push((pattern, body));
                self.arm_separator()?;
            }
        }
        Ok(Expr::ConstSelect {
            selector,
            arms,
            discard,
        })
    }
}
