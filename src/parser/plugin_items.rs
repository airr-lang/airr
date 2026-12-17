use super::{Grammar, HashSet, Kind, ParseError, SourceFile};
use airr_plugin::Item;

impl<'a> Grammar<'_, 'a> {
    /// Keep the original token spans and declaration namespace. The plugin
    /// only classifies the prefix. All signatures, bodies and conditions are
    /// parsed by the same grammar as their unwrapped counterparts.
    pub(super) fn plugin_items(
        &mut self,
        file: &mut SourceFile<'a>,
        names: &mut HashSet<&'a str>,
    ) -> Result<(), ParseError> {
        let name = self.current().text;
        let classify = crate::plugins::syntax(self.cfg, name)
            .ok_or_else(|| self.error(&format!("unknown declaration syntax {name}!")))?;
        self.advance();
        self.require("!", "expected '!' after syntax name")?;
        self.require("{", "expected declaration block")?;
        self.newlines();
        while !self.eat("}") {
            if self.current().kind == Kind::End {
                return Err(self.error("expected '}' after declarations"));
            }
            let prefix = self.current();
            let mark = classify(prefix.text).map_err(|why| self.error(&why))?;
            let predicate = matches!(mark, Item::MarkedPredicate);
            if predicate {
                if prefix.kind != Kind::Name {
                    return Err(self.error("expected predicate marker"));
                }
                self.advance();
            }
            let after_pub = usize::from(self.current().text == "pub");
            if !self.rest.get(after_pub).is_some_and(|t| t.text == "fn") {
                return Err(self.error("expected function declaration"));
            }
            let relations = file.relations.len();
            let functions = file.functions.len();
            self.item(file, names)?;
            if predicate && file.relations.len() != relations + 1 {
                return Err(ParseError {
                    diagnostic: crate::diagnostic::Diagnostic::new(
                        "ParseError",
                        prefix.pos,
                        "a marked predicate must return Prop",
                    ),
                    incomplete: false,
                });
            }
            if !predicate && file.functions.len() != functions + 1 {
                return Err(self.error("expected a runtime function"));
            }
            if !self.eat(";") && self.current().kind != Kind::Newline && self.current().text != "}"
            {
                return Err(self.error("expected end of declaration"));
            }
            self.newlines();
        }
        Ok(())
    }
}
