//! A comma at the outer level distinguishes a table query from an index.
//! Buffer the projection until grouping is known, then use ordinary calls
//! so column hints, argument labels and '?' keep their normal semantics.
use super::{Argument, Expr, Grammar, Kind, ParseError, Position, column_context, column_result};

type Nodes<'a> = Vec<(Expr<'a>, Position)>;

struct Step<'a> {
    name: &'static str,
    pos: Position,
    nodes: Nodes<'a>,
    arguments: Vec<Argument<'a>>,
}

impl<'a> Step<'a> {
    fn one(name: &'static str, mut nodes: Nodes<'a>, pos: Position) -> Self {
        column_context(&mut nodes, 0, None);
        nodes.push((Expr::ArgumentValue(nodes.len()), pos));
        Self {
            name,
            pos,
            nodes,
            arguments: vec![Argument::default()],
        }
    }

    fn emit(self, out: &mut Nodes<'a>) {
        out.extend(self.nodes);
        out.push((
            Expr::Method {
                name: self.name,
                arguments: self.arguments,
                types: vec![],
                expected: None,
                field_first: false,
            },
            self.pos,
        ));
    }
}

impl<'a> Grammar<'_, 'a> {
    pub(super) fn table_query(
        &mut self,
        out: &mut Nodes<'a>,
        receiver: usize,
        rows: Nodes<'a>,
        at: Position,
        depth: usize,
    ) -> Result<(), ParseError> {
        self.newlines();
        let start = out.len();
        let mut output = None;
        let mut group = None;
        let mut drop = None;
        let mut write = None;
        let mut second = true;
        while self.current().text != "]" {
            let pos = self.current().pos;
            let escaped = self.current().text == ".";
            let offset = usize::from(escaped);
            let name = self.rest.get(offset).filter(|t| t.kind == Kind::Name);
            let assignment = self.rest.get(offset + 1).map(|t| t.text);
            if let Some(name) = name.copied()
                && matches!(assignment, Some(":=" | "="))
            {
                let key = name.text;
                let parameter = !escaped && matches!(key, "by" | "keyby" | "drop");
                if parameter && assignment == Some(":=") {
                    return Err(
                        self.error("prefix a column named by, keyby or drop with '.' to add it")
                    );
                }
                if !parameter && (!second || !rows.is_empty()) {
                    return Err(self
                        .error("a column write requires x[, name := value] or x[, name = value]"));
                }
                if parameter
                    && (if key == "drop" {
                        drop.is_some()
                    } else {
                        group.is_some()
                    })
                {
                    return Err(self.error("duplicate query parameter"));
                }
                self.rest = &self.rest[offset + 2..];
                let mut value = vec![];
                self.expression(&mut value, 0, depth)?;
                if parameter {
                    let method = match key {
                        "by" => "group_by",
                        "keyby" => "key_by",
                        _ => "drop_groups",
                    };
                    let step = Step::one(method, value, pos);
                    if key == "drop" {
                        drop = Some(step);
                    } else {
                        group = Some(step);
                    }
                } else {
                    if !column_result(&value) {
                        value.push((Expr::ColumnLiteral(value.len()), pos));
                    }
                    let op = if assignment == Some(":=") {
                        "add_column"
                    } else {
                        "update_column"
                    };
                    let mut step = Step::one(op, value, pos);
                    step.nodes.splice(
                        0..0,
                        [(Expr::Text(key.into()), pos), (Expr::ArgumentValue(1), pos)],
                    );
                    step.arguments.push(Argument::default());
                    write = Some(step);
                    if self.current().text != "]" {
                        return Err(
                            self.error("a column write cannot include more query arguments")
                        );
                    }
                }
            } else if !second {
                return Err(self.error("expected by, keyby or drop in table query"));
            } else if escaped && self.rest.get(1).is_some_and(|t| t.text == "(") {
                self.advance();
                let mut nodes = vec![];
                let arguments = self.call_arguments(&mut nodes, depth)?;
                if arguments.is_empty() || arguments.iter().any(|a| a.label.is_none()) {
                    return Err(self.error("expected named outputs in .(...)"));
                }
                output = Some(Step {
                    name: "summarise",
                    pos,
                    nodes,
                    arguments,
                });
            } else if self.current().text != "," {
                let mut nodes = vec![];
                self.expression(&mut nodes, 0, depth)?;
                output = Some(Step::one(super::QUERY_COLUMNS, nodes, pos));
            }
            second = false;
            if !self.eat(",") {
                break;
            }
            self.newlines();
        }
        self.require("]", "expected ']' after table query")?;
        self.parentheses -= 1;
        if let Some(step) = write {
            out.push((Expr::ArgumentValue(receiver), at));
            out.push((Expr::QueryWrite(step.name), step.pos));
            step.emit(out);
            return Ok(());
        }
        out.push((Expr::QuerySource(receiver), at));
        let filter = rows
            .first()
            .map(|(_, pos)| *pos)
            .map(|pos| Step::one(super::QUERY_ROWS, rows, pos));
        let finish = Step {
            name: "finish",
            pos: at,
            nodes: vec![],
            arguments: vec![],
        };
        for step in [filter, group, drop, output, Some(finish)]
            .into_iter()
            .flatten()
        {
            out.push((Expr::ArgumentValue(receiver + out.len() - start), step.pos));
            step.emit(out);
        }
        Ok(())
    }
}
