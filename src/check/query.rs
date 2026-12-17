use super::{Argument, BorrowInput, Call, Compiler, Diagnostic, Locals, Position, Ty};
use crate::{
    modules::TraitId,
    parser::{Access, QUERY_COLUMNS, QUERY_ROWS},
};

impl Compiler<'_, '_> {
    // Dot columns get their Expr context from filter/select. Once the argument
    // is typed, packing and final dispatch must agree on the same method.
    pub(super) fn query_method<'n>(
        &self,
        module: usize,
        receiver: usize,
        name: &'n str,
        first: Option<&Ty>,
        pos: Position,
    ) -> Result<&'n str, Diagnostic> {
        Ok(match (name, first) {
            (QUERY_ROWS, Some(Ty::I64 | Ty::Usize)) => "row",
            (QUERY_ROWS, _) => "filter",
            (QUERY_COLUMNS, Some(key)) if !Self::is_column_type(key) => {
                // Libraries opt in to index conversion. Existing QueryOps
                // implementations can keep accepting raw keys in select.
                let ty = &self.steps[receiver].ty;
                let methods = self.dot_methods(module, ty, "select_index", pos)?;
                if methods.inherent.is_some() {
                    "select_index"
                } else {
                    "select"
                }
            }
            (QUERY_COLUMNS, _) => "select",
            _ => name,
        })
    }

    // Opt in via the imported trait. A same-named inherent method must not
    // silently change the meaning of bracket syntax.
    fn query_ops(
        &self,
        module: usize,
        source: usize,
        pos: Position,
    ) -> Result<(TraitId, usize), Diagnostic> {
        let ty = &self.steps[source].ty;
        let mut selected = None;
        let mut visible = false;
        for (id, slot) in self.named_methods(module, "query") {
            let decl = self.project.trait_decl(id);
            if decl.name != "QueryOps" {
                continue;
            }
            visible = true;
            if !decl.methods[slot]
                .function
                .parameters
                .first()
                .is_some_and(|p| p.name == "self" && p.reference)
            {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "QueryOps::query requires ref self",
                ));
            }
            if self.project.candidates(id, ty, None, pos)?.is_empty() {
                continue;
            }
            if selected.replace((id, slot)).is_some() {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "ambiguous QueryOps for table query",
                ));
            }
        }
        selected.ok_or_else(|| {
            let reason = if visible {
                format!("{ty:?} is not a TableSource for QueryOps")
            } else {
                "import QueryOps to use table brackets".into()
            };
            Diagnostic::new("TypeError", pos, reason)
        })
    }

    pub(super) fn query_source(
        &mut self,
        module: usize,
        source: usize,
        input: Option<BorrowInput>,
        names: &mut Locals,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let method = self.query_ops(module, source, pos)?;
        self.check_owner_argument(module, source, input.as_ref(), names, pos)?;
        if let Some(input) = &input {
            self.scope_access(&input.place, false, names, pos)?;
        }
        self.dispatch(
            module,
            Call {
                name: "query",
                arguments: &[Argument {
                    label: Some("self"),
                    access: Access::Receiver,
                }],
                places: &[input],
                types: &[],
                pos,
            },
            vec![source],
            Some(method),
            None,
            names,
        )
    }

    pub(super) fn check_query_write(
        &self,
        module: usize,
        source: usize,
        input: Option<&BorrowInput>,
        method: &str,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        self.query_ops(module, source, pos)?;
        let ty = &self.steps[source].ty;
        let candidates = self.dot_methods(module, ty, method, pos)?;
        if candidates
            .inherent
            .is_none_or(|id| !self.project.function(id).1.parameters[0].mutable)
            || candidates.traits.iter().any(|&(id, _)| {
                self.project
                    .candidates(id, ty, None, pos)
                    .is_ok_and(|v| !v.is_empty())
            })
        {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("read-only table source {ty:?} requires {method}(mut self, ...)"),
            ));
        }
        let input = input.ok_or_else(|| {
            Diagnostic::new(
                "TypeError",
                pos,
                "a column write requires a writable table binding",
            )
        })?;
        self.check_place_writable(&input.place, pos)
    }
}
