use super::{Diagnostic, Expr, Item, Position, Project, Statement, named_constant};
use crate::parser::BindingKind;
use indexmap::IndexMap;

// Check names before instantiation so unused functions, uncalled closures and
// scripts selected by "airr test" obey the same declaration rules.
pub(super) struct Bindings<'p, 'a> {
    project: &'p Project<'a>,
    module: usize,
    visible: IndexMap<&'p str, (BindingKind, Option<Position>)>,
    test_setup: usize,
}

impl<'p, 'a> Bindings<'p, 'a> {
    pub fn new(
        project: &'p Project<'a>,
        module: usize,
        parameters: &[crate::parser::Parameter<'a>],
    ) -> Self {
        Self {
            project,
            module,
            visible: parameters
                .iter()
                .filter(|p| p.name != "_")
                .map(|p| (p.name, (BindingKind::Declare, None)))
                .collect(),
            test_setup: 0,
        }
    }

    fn declare(
        &mut self,
        name: &'a str,
        kind: BindingKind,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        if name == "_" || name.starts_with('#') {
            return Ok(());
        }
        if let Some((index, _, &(previous, site))) = self.visible.get_full(name) {
            let mut message = if previous == BindingKind::Let {
                format!("{name} is already declared and read-only. Choose another name")
            } else {
                format!(
                    "{name} is already declared. Use '{name} = ...' to update it or choose another name"
                )
            };
            if let Some(site) = site {
                let source = &self.project.modules[self.module].source;
                let origin = if index < self.test_setup {
                    "This test can see the top-level binding"
                } else {
                    "Previous declaration"
                };
                message.push_str(&format!(
                    ". {origin} at {source}:{}:{}",
                    site.line, site.column
                ));
                return Err(
                    Diagnostic::new("NameError", pos, message).related(source, site, origin)
                );
            }
            return Err(Diagnostic::new("NameError", pos, message));
        }
        self.visible.insert(name, (kind, Some(pos)));
        Ok(())
    }

    pub fn test_body(&mut self, body: &[Statement<'a>]) -> Result<(), Diagnostic> {
        self.test_setup = self.visible.len();
        self.statements(body)
    }

    pub fn with_constants(mut self, parameters: &[crate::parser::ConstParameter<'a>]) -> Self {
        self.visible.extend(
            parameters
                .iter()
                .map(|p| (p.name, (BindingKind::Let, None))),
        );
        self
    }

    pub fn selected(
        &mut self,
        locals: &'p super::Locals,
        body: &[Statement<'a>],
    ) -> Result<(), Diagnostic> {
        // A const block cannot read its runtime surroundings, but their names
        // are still in scope for the no-shadowing rule.
        self.visible.extend(
            locals
                .runtime_names
                .iter()
                .map(|name| (name.as_str(), (BindingKind::Let, None))),
        );
        for name in locals
            .values
            .keys()
            .chain(locals.aliases.keys())
            .chain(locals.borrowing_closures.keys())
        {
            let kind = if locals.readonly.contains(name) {
                BindingKind::Let
            } else {
                BindingKind::Declare
            };
            self.visible.insert(name, (kind, None));
        }
        self.statements(body)
    }

    pub fn script(
        &mut self,
        body: &[Statement<'a>],
        dropped: &[(usize, String)],
    ) -> Result<(), Diagnostic> {
        let mut start = 0;
        for (end, name) in dropped {
            let chunk = body.get(start..*end).ok_or_else(|| {
                Diagnostic::new(
                    "NameError",
                    Position::START,
                    "REPL input changed an earlier cell boundary",
                )
            })?;
            self.statements(chunk)?;
            self.visible.shift_remove(name.as_str());
            start = *end;
        }
        self.statements(&body[start..])
    }

    pub fn statements(&mut self, body: &[Statement<'a>]) -> Result<(), Diagnostic> {
        for statement in body {
            self.expression(&statement.destination)?;
            self.expression(&statement.expression)?;
            if let Some((name, pos)) = statement.binding {
                match statement.binding_kind {
                    kind @ (BindingKind::Declare | BindingKind::Let) => {
                        self.declare(name, kind, pos)?
                    }
                    BindingKind::Update if !self.visible.contains_key(name) => {
                        if named_constant(name).is_some()
                            || matches!(
                                self.project.resolve_item(self.module, name, pos, None)?,
                                Some(Item::Constant(..))
                            )
                        {
                            return Err(Diagnostic::new(
                                "TypeError",
                                pos,
                                format!("{name} is read-only"),
                            ));
                        }
                        return Err(unknown(name, pos, self.visible.keys().copied(), true));
                    }
                    _ if matches!(self.visible.get(name), Some((BindingKind::Let, _))) => {
                        return Err(readonly(name, pos));
                    }
                    _ => {}
                }
            }
            if let Some(pattern) = &statement.pattern {
                for &(name, pos, reference) in &pattern.fields {
                    self.declare(
                        name,
                        if reference {
                            BindingKind::Declare
                        } else {
                            BindingKind::Let
                        },
                        pos,
                    )?;
                }
            }
        }
        Ok(())
    }

    fn block(&mut self, body: &[Statement<'a>]) -> Result<(), Diagnostic> {
        let outer = self.visible.len();
        self.statements(body)?;
        self.visible.truncate(outer);
        Ok(())
    }

    fn expression(&mut self, nodes: &[(Expr<'a>, Position)]) -> Result<(), Diagnostic> {
        for (expr, pos) in nodes {
            let outer = self.visible.len();
            match expr {
                Expr::If { yes, no } => {
                    self.block(yes)?;
                    if let Some(no) = no {
                        self.block(no)?;
                    }
                }
                Expr::For { element, body } => {
                    self.declare(element, BindingKind::Declare, *pos)?;
                    self.statements(body)?;
                }
                Expr::While { condition, body } => {
                    self.expression(condition)?;
                    self.block(body)?;
                }
                Expr::Closure(f) => {
                    for p in &f.parameters[..f.parameters.len() - f.writable_captures] {
                        self.declare(p.name, BindingKind::Declare, f.pos)?;
                    }
                    self.statements(&f.body)?;
                }
                Expr::Match(arms) | Expr::Try { arms, .. } => {
                    if let Expr::Try { body, .. } = expr {
                        self.block(body)?;
                    }
                    for arm in arms {
                        for name in &arm.bindings {
                            self.declare(name, BindingKind::Declare, arm.pos)?;
                        }
                        self.statements(&arm.body)?;
                        self.visible.truncate(outer);
                    }
                }
                Expr::Logical { rhs, .. } => self.block(std::slice::from_ref(rhs))?,
                Expr::Expand { input, .. } => {
                    for argument in &input.expressions {
                        self.expression(argument)?;
                    }
                }
                _ => continue,
            }
            self.visible.truncate(outer);
        }
        Ok(())
    }
}

pub(super) fn readonly(name: &str, pos: Position) -> Diagnostic {
    Diagnostic::new(
        "TypeError",
        pos,
        format!("{name} is read-only. Declare it with ':=' to allow writes"),
    )
}

pub(super) fn unknown<'a>(
    name: &str,
    pos: Position,
    visible: impl Iterator<Item = &'a str>,
    update: bool,
) -> Diagnostic {
    let typo = name.chars().collect::<Vec<_>>();
    // One insertion, deletion, substitution or transposed pair of characters.
    let similar = |candidate: &&str| {
        if candidate.starts_with('#') || typo.len() < 2 {
            return false;
        }
        let other = candidate.chars().collect::<Vec<_>>();
        let common = typo.iter().zip(&other).take_while(|(a, b)| a == b).count();
        let (a, b) = (&typo[common..], &other[common..]);
        match (a, b) {
            ([x, y, rest @ ..], [v, w, tail @ ..]) if x == w && y == v && rest == tail => true,
            _ => {
                a.get(1..) == Some(b)
                    || b.get(1..) == Some(a)
                    || !a.is_empty() && a.get(1..) == b.get(1..)
            }
        }
    };
    let mut message = format!("{name} is not declared");
    let mut candidates: Vec<_> = visible.filter(similar).map(str::to_owned).collect();
    candidates.sort();
    candidates.dedup();
    if let Some(candidate) = candidates.first() {
        message.push_str(&format!(". Did you mean '{candidate}'?"));
    } else if update {
        message.push_str(&format!(". Use '{name} := ...' to declare it"));
    }
    let mut diagnostic = Diagnostic::new("NameError", pos, message);
    diagnostic.details.get_or_insert_with(Default::default).spelling = Some((name.into(), candidates));
    diagnostic
}
