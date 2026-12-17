//! If the first operation on a chunk needs its last lane, every short final
//! chunk fails. Iterate fixed-size arrays, then report that same bounds error.
use super::*;

impl<'p, 'a> Program<'p, 'a> {
    pub(super) fn array_loop(
        &mut self,
        element: &str,
        statements: &'p [Statement<'a>],
        scope: &Scope,
        fail: &mut bool,
        slice: &str,
        width: usize,
    ) -> Option<String> {
        let element = ident(element)?;
        if width < 2 || width > 1024 || scope.contains_key(element) {
            return None;
        }
        for temp in ["chunks", "remainder"] {
            if scope.contains_key(temp) || self.project.direct(0, temp).is_some() {
                return None;
            }
        }
        let first = statements.first()?;
        if first.binding.is_none() || !first.destination.is_empty() || first.reference {
            return None;
        }
        let mut nodes = first
            .expression
            .iter()
            .filter(|(e, _)| {
                !matches!(
                    e,
                    Expr::IndexBase(_) | Expr::Callee { .. } | Expr::ArgumentValue(_)
                )
            })
            .peekable();
        let mut checked = vec![];
        while matches!(nodes.peek(),Some((Expr::Name(n),_)) if n==element) {
            nodes.next();
            let (
                Expr::Number {
                    digits,
                    negative: false,
                },
                _,
            ) = nodes.next()?
            else {
                return None;
            };
            let index = digits.parse::<usize>().ok()?;
            if index >= width {
                return None;
            }
            let (Expr::Index { range: false }, pos) = nodes.next()? else {
                return None;
            };
            checked.push((index, *pos));
        }
        // A tuple-record constructor has no user code. No effects or earlier
        // diagnostics can be skipped before the failing subscript.
        match nodes.next() {
            Some((Expr::Call { arguments, .. }, pos))
                if arguments.len() == checked.len()
                    && matches!(self.target(*pos), Some(Target::Item(Item::Struct(0, _)))) => {}
            None if checked.len() == 1 => {}
            _ => return None,
        }
        if nodes.next().is_some() || !checked.iter().any(|(i, _)| *i == width - 1) {
            return None;
        }
        let mut inner = scope.clone();
        inner.insert(element.into(), Value::with(element, Storage::Array(width)));
        let body = self.block(statements, &mut inner, fail, false)?.text;
        let mut checks = String::new();
        let mut highest = 0;
        for (index, pos) in checked {
            if index <= highest {
                continue;
            }
            highest = index;
            writeln!(checks, "{}", self.comment(pos)).ok()?;
            let read = self
                .checks
                .index("remainder", i64::try_from(index).ok()?, pos);
            writeln!(checks, "{read};").ok()?;
        }
        *fail = true;
        Some(format!(
            "{{\n    let (chunks, remainder) = {slice}.as_chunks::<{width}>();\n    for {element} in chunks {{\n{}    }}\n    if !remainder.is_empty() {{\n{}    }}\n}}",
            indent(&indent(&body)),
            indent(&indent(&checks))
        ))
    }
}
