use super::{AirRepl, completion::Completions, syntax};
use rustyline::{
    CompletionType, Config, Context, Editor, Helper,
    completion::Completer,
    error::ReadlineError,
    highlight::{CmdKind, Highlighter},
    hint::Hinter,
    history::MemHistory,
    validate::Validator,
};
use std::{borrow::Cow, rc::Rc};

struct HelperState {
    prior: String,
    index: Rc<Completions>,
}

impl Helper for HelperState {}
impl Highlighter for HelperState {
    fn highlight<'l>(&self, line: &'l str, _: usize) -> Cow<'l, str> {
        syntax::highlight(line, self.prior.trim_start().starts_with("---"))
    }

    fn highlight_char(&self, _: &str, _: usize, kind: CmdKind) -> bool {
        // A newly typed character can change the preceding token's role.
        kind == CmdKind::Other
    }

    fn highlight_hint<'h>(&self, hint: &'h str) -> Cow<'h, str> {
        format!("\x1b[2m{hint}\x1b[0m").into()
    }
}
impl Validator for HelperState {}

impl Completer for HelperState {
    type Candidate = String;
    fn complete(
        &self,
        line: &str,
        pos: usize,
        _: &Context<'_>,
    ) -> rustyline::Result<(usize, Vec<String>)> {
        let (start, items) = self
            .index
            .complete(&format!("{}{}", self.prior, &line[..pos]));
        Ok((start.saturating_sub(self.prior.len()), items))
    }
}

impl Hinter for HelperState {
    type Hint = String;
    fn hint(&self, line: &str, pos: usize, ctx: &Context<'_>) -> Option<String> {
        if pos != line.len() || !line.ends_with(|c: char| c == '_' || c.is_alphanumeric()) {
            return None;
        }
        let (start, items) = self.complete(line, pos, ctx).ok()?;
        let [item] = items.as_slice() else {
            return None;
        };
        Some(item.strip_prefix(&line[start..])?.to_owned())
    }
}

#[derive(Default)]
pub(super) struct Terminal(Option<Editor<HelperState, MemHistory>>);

impl Terminal {
    pub(super) fn read(
        &mut self,
        active: Option<&AirRepl>,
        prior: &str,
        prompt: &str,
    ) -> anyhow::Result<Option<String>> {
        if self.0.is_none() {
            let config = Config::builder()
                .completion_type(CompletionType::List)
                .auto_add_history(true)
                .build();
            self.0 = Some(Editor::with_history(config, MemHistory::new())?);
        }
        let editor = self.0.as_mut().unwrap();
        editor.set_helper(Some(HelperState {
            prior: prior.into(),
            index: active.map(|a| a.completions.clone()).unwrap_or_default(),
        }));
        loop {
            match editor.readline(prompt) {
                Ok(line) => return Ok(Some(line)),
                Err(ReadlineError::Eof) => return Ok(None),
                Err(ReadlineError::Interrupted) => continue,
                Err(error) => return Err(error.into()),
            }
        }
    }
}
