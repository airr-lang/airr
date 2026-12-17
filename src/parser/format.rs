use super::*;
use crate::value::{FormatPiece, FormatPlan, FormatSpec};
use rustc_parse_format::{
    Alignment, Count, DebugHex, ParseMode, Parser, Piece, Position as Slot, Sign,
};

impl<'a> Grammar<'_, 'a> {
    pub(super) fn string_literal(&mut self) -> Result<String, ParseError> {
        let token = self.current();
        debug_assert_eq!(token.kind, Kind::Text);
        let text = unescape(&token.text[1..token.text.len() - 1]).map_err(|why| self.error(why))?;
        self.advance();
        Ok(text)
    }

    pub(super) fn format_call(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        depth: usize,
        name: &str,
    ) -> Result<Expr<'a>, ParseError> {
        if self.current().text != "(" {
            return Err(self.error(&format!("expected '(' after {name}!")));
        }
        self.open();
        self.format_arguments(out, depth, name)
    }

    pub(super) fn assert_call(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        depth: usize,
        pos: Position,
    ) -> Result<Expr<'a>, ParseError> {
        if self.current().text != "(" {
            return Err(self.error("expected '(' after assert!"));
        }
        self.open();
        let start = self.current().start;
        self.expression(out, 0, depth + 1)?;
        let condition = self.source[start..self.current().start].trim_end();
        let mut failure = Vec::new();
        let comma = self.eat(",");
        self.newlines();
        let message = if comma && self.current().text != ")" {
            self.format_arguments(&mut failure, depth, "assert")?
        } else {
            self.close()?;
            Expr::Text(format!("assertion failed: {condition}"))
        };
        failure.extend([(message, pos), (Expr::Panic, pos)]);
        out.push((Expr::Unary(Operator::Not), pos));
        Ok(Expr::If {
            yes: vec![Statement::from_expression(failure)],
            no: None,
        })
    }

    fn format_arguments(
        &mut self,
        out: &mut Vec<(Expr<'a>, Position)>,
        depth: usize,
        name: &str,
    ) -> Result<Expr<'a>, ParseError> {
        let output = PrintMacro::from_name(name);
        if self.current().text == ")" {
            if name == "panic" {
                self.close()?;
                return Ok(Expr::Text("explicit panic".into()));
            }
            if output.is_some_and(PrintMacro::newline) {
                self.close()?;
                return Ok(Expr::Format {
                    plan: FormatPlan::default(),
                    slots: vec![],
                    count: 0,
                    output,
                });
            }
        }
        let token = self.current();
        if token.kind != Kind::Text {
            return Err(self.error(&format!("{name}! requires a literal format string")));
        }
        let template = self.string_literal()?;
        let mut labels = Vec::new();
        while self.eat(",") {
            self.newlines();
            if self.current().text == ")" {
                break;
            }
            let name = if self.current().kind == Kind::Name
                && self.rest.get(1).is_some_and(|t| t.text == "=")
            {
                let name = self.identifier()?.text;
                self.advance();
                if labels.contains(&Some(name)) {
                    return Err(self.error("duplicate named format argument"));
                }
                Some(name)
            } else {
                if labels.iter().any(Option::is_some) {
                    return Err(
                        self.error("positional format arguments must precede named arguments")
                    );
                }
                None
            };
            labels.push(name);
            self.expression(out, 0, depth + 1)?;
        }
        self.close()?;
        self.format_template(out, token.pos, &template, labels, output)
    }

    pub(super) fn format_template(
        &self,
        out: &mut Vec<(Expr<'a>, Position)>,
        pos: Position,
        template: &str,
        labels: Vec<Option<&str>>,
        output: Option<PrintMacro>,
    ) -> Result<Expr<'a>, ParseError> {
        let err = |why: String| ParseError {
            diagnostic: Diagnostic::new("ParseError", pos, why),
            incomplete: false,
        };
        let mut parser = Parser::new(template, None, None, false, ParseMode::Format);
        let pieces = parser.by_ref().collect::<Vec<_>>();
        if let Some(e) = parser.errors.first() {
            return Err(err(format!("invalid format string: {}", e.description)));
        }
        let mut slots = Vec::new();
        let mut plan = FormatPlan::default();
        let mut captures = Vec::new();
        let mut used = vec![false; labels.len()];
        for piece in pieces {
            match piece {
                Piece::Lit(s) => plan.0.push(FormatPiece::Text(s.into())),
                Piece::NextArgument(arg) => {
                    let index = match arg.position {
                        Slot::ArgumentImplicitlyIs(i) | Slot::ArgumentIs(i) => {
                            if i >= labels.len() {
                                return Err(err(format!("format argument {i} is missing")));
                            }
                            i
                        }
                        Slot::ArgumentNamed(name) => {
                            if let Some(i) = labels.iter().position(|label| *label == Some(name)) {
                                i
                            } else if let Some(i) = captures.iter().position(|n| *n == name) {
                                labels.len() + i
                            } else {
                                let i = labels.len() + captures.len();
                                captures.push(name);
                                out.push((Expr::Name(name.into()), pos));
                                i
                            }
                        }
                    };
                    if let Some(mark) = used.get_mut(index) {
                        *mark = true;
                    }
                    slots.push(index);
                    let count = |n: &Count| match n {
                        Count::CountImplied => Ok(None),
                        Count::CountIs(n) => Ok(Some(*n)),
                        _ => Err(err(
                            "dynamic format width and precision are not supported yet".into(),
                        )),
                    };
                    let f = arg.format;
                    let kind = match f.debug_hex {
                        Some(DebugHex::Lower) => "x?",
                        Some(DebugHex::Upper) => "X?",
                        None => f.ty,
                    };
                    plan.0.push(FormatPiece::Hole(FormatSpec {
                        fill: f.fill,
                        align: match f.align {
                            Alignment::AlignLeft => Some('<'),
                            Alignment::AlignRight => Some('>'),
                            Alignment::AlignCenter => Some('^'),
                            Alignment::AlignUnknown => None,
                        },
                        sign: f.sign.map(|s| match s {
                            Sign::Plus => '+',
                            Sign::Minus => '-',
                        }),
                        alternate: f.alternate,
                        zero_pad: f.zero_pad,
                        width: count(&f.width)?,
                        precision: count(&f.precision)?,
                        kind: kind.into(),
                    }));
                }
            }
        }
        if let Some(i) = used.iter().position(|u| !u) {
            return Err(err(format!("format argument {i} is unused")));
        }
        Ok(Expr::Format {
            plan,
            slots,
            count: labels.len() + captures.len(),
            output,
        })
    }
}
