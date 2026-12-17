//! Proof-only bounds on operations counted by the loop verifier.
use super::{Grammar, Kind, ParseError, Position};

pub(crate) struct Resources<'a> {
    pub parameter: &'a str,
    pub position: Position,
    pub bounds: Vec<Bound>,
}

pub(crate) struct Bound {
    pub position: Position,
    pub metric: Metric,
    pub limit: Limit,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Metric {
    Comparisons,
    Swaps,
}

pub(crate) enum Limit {
    Zero,
    Length,
    Pairs,
}

impl<'a> Grammar<'_, 'a> {
    pub(super) fn resources(
        &mut self,
        no_alloc: &mut bool,
    ) -> Result<Option<Resources<'a>>, ParseError> {
        self.newlines();
        self.require("{", "expected '{' after resources")?;
        self.newlines();
        if self.eat("heap_allocations") {
            self.heap_bound(no_alloc)?;
            self.eat(";");
            self.newlines();
            self.require("}", "bind the input length first for operation counts")?;
            return Ok(None);
        }
        let size = self.identifier()?.text;
        self.require(":=", "bind the input length with n := xs.len()")?;
        let input = self.identifier()?;
        for token in [".", "len", "(", ")"] {
            self.require(token, "expected input.len() in resource binding")?;
        }
        let mut bounds: Vec<Bound> = Vec::new();
        while !self.eat("}") {
            if !self.eat(";") && self.current().kind != Kind::Newline {
                return Err(self.error("expected a newline or ';' after resource clause"));
            }
            self.newlines();
            if self.eat("}") {
                break;
            }
            let position = self.current().pos;
            if self.eat("heap_allocations") {
                self.heap_bound(no_alloc)?;
                continue;
            }
            let metric = match self.current().text {
                "comparisons" => Metric::Comparisons,
                "swaps" => Metric::Swaps,
                _ => return Err(self.error("expected comparisons or swaps in resources")),
            };
            if bounds.iter().any(|b| b.metric == metric) {
                return Err(self.error("duplicate resource bound"));
            }
            self.advance();
            self.require("<=", "expected '<=' in resource bound")?;
            let limit = if self.eat("0") {
                Limit::Zero
            } else {
                self.require(
                    size,
                    "expected the bound input length in resource expression",
                )?;
                if self.eat("*") {
                    for token in ["(", size, "-", "1", ")", "/", "2"] {
                        self.require(token, "expected the pair count n * (n - 1) / 2")?;
                    }
                    Limit::Pairs
                } else {
                    Limit::Length
                }
            };
            bounds.push(Bound {
                position,
                metric,
                limit,
            });
        }
        if bounds.is_empty() {
            return Err(self.error("resources requires at least one bound"));
        }
        Ok(Some(Resources {
            parameter: input.text,
            position: input.pos,
            bounds,
        }))
    }

    fn heap_bound(&mut self, no_alloc: &mut bool) -> Result<(), ParseError> {
        if *no_alloc {
            return Err(self.error("duplicate heap allocation bound"));
        }
        self.require("==", "expected heap_allocations == 0")?;
        self.require("0", "expected heap_allocations == 0")?;
        *no_alloc = true;
        Ok(())
    }
}
