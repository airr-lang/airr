use super::{Grammar, Kind, ParseError, TypeName};
use crate::value::{Operator, Value};

pub struct ScalarTest {
    pub op: Operator,
    pub bound: Value,
}

pub enum Refinement {
    Scalar(Vec<ScalarTest>),
    NonEmpty,
    Sorted {
        bound: Option<String>,
        key: Option<String>,
        compare: Option<String>,
    },
}

impl Grammar<'_, '_> {
    pub(super) fn refinement(
        &mut self,
        params: &[&str],
        ty: &TypeName,
        bound: Option<String>,
    ) -> Result<Refinement, ParseError> {
        if let TypeName::Applied {
            constructor,
            arguments,
        } = ty
            && constructor == "Vec"
            && let [element] = arguments.as_slice()
        {
            if !params.is_empty()
                && !matches!((params, element), ([p], TypeName::Named(t)) if p == t)
            {
                return Err(self.error("expected Vec<T> for a generic vector refinement"));
            }
            self.newlines();
            let braced = self.eat("{");
            self.newlines();
            let constraint = if self.eat("is_sorted") {
                if !params.is_empty() && bound.is_none() {
                    return Err(self.error("is_sorted requires a TotalPreorder bound on T"));
                }
                for token in ["(", "self", ")"] {
                    self.require(token, "expected is_sorted(self)")?;
                }
                Refinement::Sorted {
                    bound,
                    key: None,
                    compare: None,
                }
            } else if self.eat("is_sorted_by_key") {
                if !params.is_empty() {
                    return Err(self.error("a named key requires a concrete vector element type"));
                }
                for token in ["(", "self", ","] {
                    self.require(token, "expected is_sorted_by_key(self, key)")?;
                }
                let key = self.path(false)?.join("::");
                let compare = if self.eat(",") {
                    Some(self.path(false)?.join("::"))
                } else {
                    None
                };
                self.require(")", "expected ')' after the key and optional comparison")?;
                Refinement::Sorted {
                    bound: None,
                    key: Some(key),
                    compare,
                }
            } else {
                if bound.is_some() {
                    return Err(self.error("expected is_sorted(self) after the trait bound"));
                }
                for token in ["self", ".", "len", "(", ")", ">", "0"] {
                    self.require(token, "expected self.len() > 0")?;
                }
                Refinement::NonEmpty
            };
            if braced {
                self.newlines();
                self.require("}", "expected '}' after vector constraint")?;
            }
            return Ok(constraint);
        }
        if !params.is_empty() {
            return Err(self.error("scalar refinements do not take type parameters"));
        }
        self.scalar_tests(ty).map(Refinement::Scalar)
    }

    /// Keep a typed conjunction of comparisons. There are no calls, effects
    /// or captured names to re-evaluate when applying the constraint.
    fn scalar_tests(&mut self, ty: &TypeName) -> Result<Vec<ScalarTest>, ParseError> {
        let float = match ty {
            TypeName::Named(name) if name == "i64" => false,
            TypeName::Named(name) if name == "f64" => true,
            _ => return Err(self.error("expected i64 or f64 before where")),
        };
        self.newlines();
        let braced = self.eat("{");
        let mut tests = vec![];
        loop {
            self.newlines();
            self.require("self", "expected self in scalar constraint")?;
            let op = match self.current().text {
                ">" => Operator::Gt,
                ">=" => Operator::Ge,
                "<" => Operator::Lt,
                "<=" => Operator::Le,
                "==" => Operator::Eq,
                "!=" => Operator::Ne,
                _ => return Err(self.error("expected a comparison after self")),
            };
            self.advance();
            let sign = if self.eat("-") { "-" } else { "" };
            if self.current().kind != Kind::Number {
                return Err(self.error("expected a numeric bound"));
            }
            let digits = format!("{sign}{}", self.current().text);
            let bound = if float {
                let n = digits
                    .parse::<f64>()
                    .ok()
                    .filter(|n| n.is_finite())
                    .ok_or_else(|| self.error("expected a finite f64 bound"))?;
                Value::F64(n.to_bits())
            } else {
                Value::I64(
                    digits
                        .parse()
                        .map_err(|_| self.error("expected an i64 bound"))?,
                )
            };
            self.advance();
            tests.push(ScalarTest { op, bound });
            if braced {
                self.newlines();
            }
            let token = self.current();
            if token.text != "&"
                || !self
                    .rest
                    .get(1)
                    .is_some_and(|t| t.text == "&" && t.start == token.start + 1)
            {
                break;
            }
            self.rest = &self.rest[2..];
        }
        if braced {
            self.require("}", "expected '}' after scalar constraint")?;
        }
        Ok(tests)
    }
}
