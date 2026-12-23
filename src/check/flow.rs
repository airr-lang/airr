use super::{
    Block, Compiler, Diagnostic, Expr, Instruction, Operator, Position, Statement, Terminator, Ty,
    Value, named_constant,
};
use std::collections::{BTreeSet, HashMap};

use super::Locals as Names;
use crate::modules::Item;
use crate::parser::{Access, Argument, LogicalOp};

pub(super) struct Loop {
    pub(super) header: usize,
    pub(super) unique_index: Option<usize>,
    frame: usize,
    carried: Vec<String>,
    cursor: Option<usize>,
    break_exit: Option<usize>,
    break_values: Vec<Vec<usize>>,
}

// Loop headers need their carried storage roots before the body is lowered.
// A borrowed return can forward any actual argument used by its accessor.
fn possible_roots(expr: &[(Expr<'_>, Position)], written: &mut BTreeSet<String>) {
    for (node, _) in expr {
        match node {
            Expr::Name(n) => {
                written.insert(n.to_string());
            }
            Expr::DottedName { projection, .. } => possible_roots(projection, written),
            Expr::Callee { name, dotted: true } => {
                if let Some((root, _)) = name.split_once("::") {
                    written.insert(root.into());
                }
            }
            Expr::If { yes, no } => {
                for arm in [Some(yes.as_slice()), no.as_deref()].into_iter().flatten() {
                    if let Some(stmt) = arm.last() {
                        possible_roots(&stmt.expression, written);
                    }
                }
            }
            Expr::Match(arms) => {
                for arm in arms {
                    if let Some(stmt) = arm.body.last() {
                        possible_roots(&stmt.expression, written);
                    }
                }
            }
            _ => {}
        }
    }
}

pub(super) fn moved_binding(expr: &[(Expr<'_>, Position)], written: &mut BTreeSet<String>) {
    if let [(Expr::Name(n), _)] = expr {
        written.insert(super::ownership::flag(n));
        return;
    }
    let mut arm = |body: &[Statement<'_>]| {
        if let Some(last) = body.last() {
            moved_binding(&last.expression, written);
        }
    };
    match expr.last().map(|(node, _)| node) {
        Some(Expr::If { yes, no: Some(no) }) => {
            arm(yes);
            arm(no);
        }
        Some(Expr::Match(arms)) => {
            for a in arms {
                arm(&a.body);
            }
        }
        _ => {}
    }
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn assigned_in(&self, statements: &[Statement<'_>], written: &mut BTreeSet<String>) {
        for s in statements {
            if let Some(pattern) = &s.pattern {
                for &(name, _, _) in &pattern.fields {
                    if name != "_" {
                        written.insert(name.into());
                        written.insert(super::ownership::flag(name));
                    }
                }
                moved_binding(&s.expression, written);
            }
            if let Some((name, _)) = s.binding {
                written.insert(name.into());
                written.insert(super::ownership::flag(name));
                if s.reference {
                    possible_roots(&s.expression, written);
                } else {
                    moved_binding(&s.expression, written);
                }
            }
            self.assigned_in_expression(&s.expression, written);
            self.assigned_in_expression(&s.destination, written);
        }
    }

    fn assigned_in_expression(
        &self,
        expr: &[(Expr<'_>, Position)],
        written: &mut BTreeSet<String>,
    ) {
        let mut operands = Vec::new();
        for (i, (node, _)) in expr.iter().enumerate() {
            match node {
                Expr::RustBlock {
                    inputs: Some(inputs),
                    ..
                } => {
                    written.extend(
                        inputs
                            .iter()
                            .filter(|(_, write)| *write)
                            .map(|(name, _)| (*name).to_owned()),
                    );
                }
                Expr::Move(name) => {
                    written.insert(super::ownership::flag(name));
                }
                Expr::Closure(f) => {
                    written.extend(f.parameters.iter().rev().take(f.writable_captures).map(|p| p.name.to_string()));
                    let free = super::closures::captures(f, &|_| true);
                    let writes = self.closure_uses(f);
                    for ((path, dotted), _) in free {
                        let name = if dotted {
                            path.split("::").next().unwrap()
                        } else {
                            &path
                        };
                        if f.moving || writes.contains(&super::ownership::flag(name)) {
                            written.insert(super::ownership::flag(name));
                        }
                        if writes.contains(name) {
                            written.insert(name.into());
                        }
                    }
                }
                Expr::ArgumentValue(len) => {
                    let argument = &expr[i - len..i];
                    if let [(Expr::Name(name), _)] = argument {
                        written.insert(format!("#call:{name}"));
                    }
                    operands.push(argument);
                }
                Expr::Name(n)
                    if matches!(
                        expr.get(i + 1),
                        Some((
                            Expr::Propagate | Expr::Raise | Expr::Return | Expr::Await | Expr::For { .. },
                            _
                        ))
                    ) =>
                {
                    written.insert(super::ownership::flag(n));
                }
                Expr::Match(arms) | Expr::Try { arms, .. } => {
                    if let Expr::Try { body, .. } = node {
                        self.assigned_in(body, written);
                    }
                    for arm in arms {
                        let mut local = BTreeSet::new();
                        self.assigned_in(&arm.body, &mut local);
                        local.retain(|n| !arm.bindings.contains(&n.as_str()));
                        written.extend(local);
                    }
                }
                Expr::Callee { name, dotted: false } => {
                    written.insert(format!("#call:{name}"));
                }
                Expr::Callee { name, dotted: true } => {
                    if let Some((root, _)) = name.split_once("::") {
                        written.insert(root.into());
                        if name.ends_with("::join") || name.ends_with("::into_iter") {
                            written.insert(super::ownership::flag(root));
                        }
                    }
                }
                Expr::Method { arguments, .. }
                | Expr::Call { arguments, .. }
                | Expr::Invoke(arguments) => {
                    // A local function value or an import can rename an accessor.
                    // Ordinary projects without a ref formal keep their smaller headers.
                    let references = !self.reference_functions.is_empty();
                    let start = operands.len() - arguments.len();
                    for (arg, expr) in arguments.iter().zip(operands.drain(start..)) {
                        if references || arg.access == crate::parser::Access::Mut {
                            possible_roots(expr, written);
                        }
                    }
                    if matches!(node, Expr::Method { .. }) {
                        possible_roots(operands.pop().unwrap(), written);
                    }
                }
                Expr::Expand { input, .. } => {
                    for expr in &input.expressions {
                        self.assigned_in_expression(expr, written);
                    }
                }
                Expr::Logical { rhs, .. } => self.assigned_in_expression(&rhs.expression, written),
                Expr::ConstSelect { arms, .. } => {
                    for (_, body) in arms {
                        self.assigned_in(body, written);
                    }
                }
                Expr::If { yes, no } => {
                    self.assigned_in(yes, written);
                    if let Some(no) = no {
                        self.assigned_in(no, written);
                    }
                }
                Expr::While { condition, body } => {
                    self.assigned_in_expression(condition, written);
                    self.assigned_in(body, written);
                }
                Expr::For { element, body } | Expr::ConstFor { element, body, .. } => {
                    let mut local = BTreeSet::new();
                    self.assigned_in(body, &mut local);
                    local.remove(*element);
                    written.extend(local);
                }
                _ => {}
            }
        }
    }

    pub(super) fn next_iteration(
        &mut self,
        module: usize,
        names: &Names,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let active = self
            .loops
            .last()
            .filter(|l| l.frame == self.calls.len())
            .ok_or_else(|| {
                Diagnostic::new("CompileError", pos, "next requires an enclosing loop")
            })?;
        let to = active.header;
        let cursor = active.cursor;
        let keep = active
            .carried
            .iter()
            .map(|n| (n.clone(), names.values[n]))
            .collect::<Vec<_>>();
        // A loop may start with a literal and later produce an owned String.
        // Copying is valid on exit only when every incoming value is static.
        for (&header, &(_, incoming)) in self.blocks[to].arguments.iter().zip(&keep) {
            self.steps[header].static_text &= self.steps[incoming].static_text;
        }
        let args = keep.iter().map(|(_, v)| *v).chain(cursor).collect();
        self.leave_owner_scope(module, cursor, &keep, names, pos)?;
        self.blocks[self.current].end = Some(Terminator::Jump { to, args });
        Ok(())
    }

    pub(super) fn break_loop(
        &mut self,
        module: usize,
        names: &Names,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let active = self
            .loops
            .last()
            .filter(|l| l.frame == self.calls.len())
            .ok_or_else(|| {
                Diagnostic::new("CompileError", pos, "break requires an enclosing loop")
            })?;
        let values = active
            .carried
            .iter()
            .map(|n| names.values[n])
            .collect::<Vec<_>>();
        let target = active.break_exit;
        let keep = active
            .carried
            .iter()
            .cloned()
            .zip(values.iter().copied())
            .collect::<Vec<_>>();
        self.leave_owner_scope(module, None, &keep, names, pos)?;
        let target = target.unwrap_or_else(|| self.new_block());
        let active = self.loops.last_mut().unwrap();
        active.break_exit = Some(target);
        active.break_values.push(values.clone());
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: target,
            args: values,
        });
        Ok(())
    }

    fn finish_loop(
        &mut self,
        module: usize,
        exit: usize,
        names: &mut Names,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        let active = self.loops.pop().unwrap();
        if self.const_progress.open_loop == Some(active.header) {
            self.const_progress.open_loop = None;
        }
        self.current = exit;
        if let Some(join) = active.break_exit {
            let args = active
                .carried
                .iter()
                .map(|n| names.values[n])
                .collect::<Vec<_>>();
            self.blocks[exit].end = Some(Terminator::Jump { to: join, args });
            self.current = join;
            for (i, name) in active.carried.iter().enumerate() {
                let initial = names.values[name];
                for edge in &active.break_values {
                    self.unify_values(initial, edge[i], pos, name)?;
                }
                let id = self.parameter_like(module, initial, pos);
                self.steps[id].static_text = self.steps[initial].static_text
                    && active
                        .break_values
                        .iter()
                        .all(|edge| self.steps[edge[i]].static_text);
                names.values.insert(name.clone(), id);
            }
        }
        Ok(())
    }

    // A lifetime contract covers all return paths, including a branch the
    // current caller can eliminate with a constant argument.
    pub(super) fn all_predecessors(&self) -> Vec<Vec<&[usize]>> {
        let mut incoming = vec![Vec::new(); self.blocks.len()];
        for block in &self.blocks {
            if let Some(Terminator::Jump { to, args }) = &block.end {
                incoming[*to].push(args.as_slice());
            }
        }
        incoming
    }

    pub(super) fn new_block(&mut self) -> usize {
        let id = self.blocks.len();
        self.blocks.push(Block::default());
        id
    }

    pub(super) fn parameter(&mut self, module: usize, ty: Ty, pos: Position) -> usize {
        let i = self.blocks[self.current].arguments.len();
        let id = self.step(module, Instruction::BlockArgument(i), ty, pos);
        self.blocks[self.current].arguments.push(id);
        id
    }

    pub(super) fn parameter_like(&mut self, module: usize, input: usize, pos: Position) -> usize {
        let id = self.parameter(module, self.steps[input].ty.clone(), pos);
        self.inherit_parameter(id, input);
        id
    }

    fn inherit_parameter(&mut self, id: usize, input: usize) {
        self.add_to_empty_group(id, self.steps[input].empty_group);
        self.steps[id].borrowed_slice = self.steps[input].borrowed_slice;
        self.steps[id].receiver_view = self.steps[input].receiver_view;
        if let Some(frame) = self.calls.last_mut()
            && let Some(bounds) = frame.receivers.get(&input).cloned()
        {
            frame.receivers.insert(id, bounds);
        }
    }

    /// Append a parameter and its argument on each incoming jump together.
    /// A value common to every predecessor already dominates the join.
    pub(super) fn join_operand(
        &mut self,
        module: usize,
        blocks: &[usize],
        values: &[usize],
        ty: Ty,
        pos: Position,
    ) -> usize {
        assert_eq!(blocks.len(), values.len());
        let (&first, rest) = values.split_first().expect("join requires a predecessor");
        if rest.iter().all(|&v| v == first) {
            return first;
        }
        let slot = self.blocks[self.current].arguments.len();
        for (&block, &value) in blocks.iter().zip(values) {
            let Some(Terminator::Jump { to, args }) = &mut self.blocks[block].end else {
                unreachable!("join predecessor must end in a jump")
            };
            assert_eq!(*to, self.current);
            assert_eq!(args.len(), slot);
            debug_assert_eq!(self.steps[value].ty, ty);
            args.push(value);
        }
        self.parameter(module, ty, pos)
    }

    pub(super) fn choose(
        &mut self,
        module: usize,
        tag: usize,
        count: usize,
        pos: Position,
        mut arm: impl FnMut(&mut Self, usize) -> Result<Vec<usize>, Diagnostic>,
    ) -> Result<Vec<usize>, Diagnostic> {
        let join = self.new_block();
        let mut results = Vec::new();
        for i in 0..count {
            let next = if i + 1 < count {
                let label = self.push(module, Instruction::Literal(Value::I64(i as i64)), pos)?;
                let condition = self.push(
                    module,
                    Instruction::Apply(Operator::Eq, vec![tag, label]),
                    pos,
                )?;
                let yes = self.new_block();
                let no = self.new_block();
                self.blocks[self.current].end = Some(Terminator::Branch { condition, yes, no });
                self.current = yes;
                Some(no)
            } else {
                None
            };
            let args = arm(self, i)?;
            results.clone_from(&args);
            self.blocks[self.current].end = Some(Terminator::Jump { to: join, args });
            if let Some(next) = next {
                self.current = next;
            }
        }
        self.current = join;
        Ok(results
            .into_iter()
            .map(|v| self.parameter_like(module, v, pos))
            .collect())
    }

    pub(super) fn prepare_owner_flags(
        &mut self,
        module: usize,
        names: &mut Names,
        written: &BTreeSet<String>,
        pos: Position,
    ) -> Result<(), Diagnostic> {
        for key in written {
            if let Some(name) = key.strip_prefix("#live:")
                && !names.values.contains_key(key)
                && names.values.get(name).is_some_and(|&id| {
                    self.steps[id].ty.owns_resources() || self.moves_data(&self.steps[id].ty)
                })
            {
                self.owner_flag(module, name, names, pos)?;
            }
        }
        Ok(())
    }

    pub(super) fn debug_assertion(
        &mut self,
        module: usize,
        nodes: &[(Expr<'a>, Position)],
        names: &mut Names,
    ) -> Result<(usize, usize), Diagnostic> {
        let pos = nodes[0].1;
        let invalid = || {
            Diagnostic::new("TypeError", pos, "debug_assert expects one boolean condition")
        };
        let call = crate::parser::DirectCall::prefix(nodes).ok_or_else(invalid)?;
        let mut body = call.single().ok_or_else(invalid)?.to_vec();
        body.push((Expr::Unary(Operator::Assert), pos));
        let id = if self.project.cfg.debug_assertions() {
            self.expression(module, &body, names)?
        } else {
            // Both arms are checked, including the operand's type and effects.
            let off = self.push(module, Instruction::Literal(Value::Bool(false)), pos)?;
            let yes = [Statement::from_expression(body)];
            self.conditional(module, off, &yes, None, names, pos, false, None)?
        };
        Ok((id, call.len))
    }

    pub(super) fn conditional(
        &mut self,
        module: usize,
        condition: usize,
        yes: &[Statement<'a>],
        no: Option<&[Statement<'a>]>,
        names: &mut Names,
        pos: Position,
        take: bool,
        boolean_op: Option<LogicalOp>,
    ) -> Result<usize, Diagnostic> {
        self.require_type(
            Some(Ty::Bool),
            condition,
            pos,
            boolean_op.map_or("if condition", LogicalOp::symbol),
        )?;
        let mut written = BTreeSet::new();
        self.assigned_in(yes, &mut written);
        self.assigned_in(no.unwrap_or_default(), &mut written);
        if take && let Some(no) = no {
            for arm in [yes, no] {
                if let Some(last) = arm.last() {
                    moved_binding(&last.expression, &mut written);
                }
            }
        }
        self.cursors.include_roots(names, &mut written);
        names.storage_roots(&mut written);
        self.include_entry_writes(names, &mut written);
        self.prepare_owner_flags(module, names, &written, pos)?;
        let then_block = self.new_block();
        let else_block = self.new_block();
        #[cfg(feature = "cpp-codegen")]
        if self.project.cfg.cpp_debug && self.project.modules[module].owned {
            self.blocks[self.current].exit_site = Some((condition, module, pos.line));
        }
        self.blocks[self.current].end = Some(Terminator::Branch {
            condition,
            yes: then_block,
            no: else_block,
        });

        self.current = then_block;
        let mut then_names = names.clone();
        self.assume_decision(condition, &mut then_names);
        then_names.conditions.push(condition);
        let ranges = self.ranges.len();
        self.assume_condition(condition, true);
        let then_value = if no.is_some() {
            self.value_block(module, yes, &mut then_names, take)?
        } else {
            self.block_with_tail(module, yes.iter(), &mut then_names, false)?
        };
        self.ranges.truncate(ranges);
        let then_result = match then_value {
            Some(id) => id,
            None => self.push(module, Instruction::Literal(Value::Null), pos)?,
        };
        let then_place = self.branch_place(module, yes, then_result, &then_names, pos)?;
        let then_end = self.current;

        self.current = else_block;
        let mut else_names = names.clone();
        self.assume_condition(condition, false);
        let else_value = self.value_block(module, no.unwrap_or_default(), &mut else_names, take)?;
        self.ranges.truncate(ranges);
        let else_result = match else_value {
            Some(id) => id,
            None => self.push(module, Instruction::Literal(Value::Null), pos)?,
        };
        let else_place = self.branch_place(
            module,
            no.unwrap_or_default(),
            else_result,
            &else_names,
            pos,
        )?;
        let else_end = self.current;

        let then_exits = self.blocks[then_end].end.is_some();
        let else_exits = self.blocks[else_end].end.is_some();
        if let Some(op) = boolean_op {
            let (rhs, exits) = match op {
                LogicalOp::And => (then_result, then_exits),
                LogicalOp::Or => (else_result, else_exits),
            };
            if !exits {
                self.require_type(Some(Ty::Bool), rhs, pos, op.symbol())?;
            }
        }
        if then_exits || else_exits {
            if then_exits && else_exits {
                return Ok(else_result);
            }
            let (result, place, surviving) = if then_exits {
                (else_result, else_place, else_names)
            } else {
                self.current = then_end;
                (then_result, then_place, then_names)
            };
            // Only updates to names already visible before the if can escape.
            names.merge_branch(surviving);
            return if no.is_some() {
                if let Some(place) = place {
                    self.reference_result(module, result, place, pos)
                } else {
                    self.value_result(module, result, pos)
                }
            } else {
                self.push(module, Instruction::Literal(Value::Null), pos)
            };
        }
        let join = self.new_block();
        self.current = join;
        let predecessors = [then_end, else_end];
        for block in predecessors {
            self.blocks[block].end = Some(Terminator::Jump {
                to: join,
                args: vec![],
            });
        }
        let mut merged = HashMap::new();
        let mut merge =
            |this: &mut Self, a: usize, b: usize, name: &str| -> Result<usize, Diagnostic> {
                if a == b {
                    return Ok(a);
                }
                if let Some(&id) = merged.get(&(a, b)) {
                    return Ok(id);
                }
                this.unify_values(a, b, pos, name)?;
                let ty = this.steps[a].ty.clone();
                let id = this.join_operand(module, &predecessors, &[a, b], ty, pos);
                this.inherit_parameter(id, a);
                this.steps[id].static_text = this.steps[a].static_text && this.steps[b].static_text;
                merged.insert((a, b), id);
                Ok(id)
            };
        for name in written {
            if names.values.contains_key(&name) && let (Some(&a), Some(&b)) =
                (then_names.values.get(&name), else_names.values.get(&name))
            {
                names.values.insert(name.clone(), merge(self, a, b, &name)?);
            }
        }
        let result = if no.is_some() {
            let (mut a, mut b) = (then_result, else_result);
            self.join_boxes(module, [(then_end, &mut a), (else_end, &mut b)], pos)?;
            merge(self, a, b, "if branches")?
        } else {
            self.push(module, Instruction::Literal(Value::Null), pos)?
        };
        if boolean_op == Some(LogicalOp::And) && self.steps[result].block == join {
            self.conjunctions.insert(result, (condition, then_result));
        }
        if self.want_place && no.is_some() && boolean_op.is_none() {
            self.merge_reference(
                module,
                result,
                &[(then_end, then_place), (else_end, else_place)],
                names,
                pos,
            )
        } else {
            self.value_result(module, result, pos)
        }
    }

    fn loop_header(
        &mut self,
        module: usize,
        mut written: BTreeSet<String>,
        names: &mut Names,
        initial_cursor: Option<usize>,
        pos: Position,
    ) -> Result<(usize, Vec<String>), Diagnostic> {
        self.cursors.include_roots(names, &mut written);
        names.storage_roots(&mut written);
        self.include_entry_writes(names, &mut written);
        self.prepare_owner_flags(module, names, &written, pos)?;
        let carried: Vec<_> = written
            .into_iter()
            .filter(|n| names.values.contains_key(n))
            .collect();
        let header = self.new_block();
        if self.const_eval {
            self.const_progress.open_loop.get_or_insert(header);
        }
        self.blocks[self.current].end = Some(Terminator::Jump {
            to: header,
            args: carried
                .iter()
                .map(|n| names.values[n])
                .chain(initial_cursor)
                .collect(),
        });
        self.current = header;
        for name in &carried {
            let initial = names.values[name];
            let id = self.parameter_like(module, initial, pos);
            self.steps[id].static_text = self.steps[initial].static_text;
            names.values.insert(name.clone(), id);
        }
        Ok((header, carried))
    }

    fn enter_loop_body(&mut self, test: usize) -> usize {
        let body_block = self.new_block();
        let exit = self.new_block();
        self.blocks[self.current].end = Some(Terminator::Branch {
            condition: test,
            yes: body_block,
            no: exit,
        });
        self.current = body_block;
        exit
    }

    pub(super) fn while_loop(
        &mut self,
        module: usize,
        condition: &[(Expr<'a>, Position)],
        body: &[Statement<'a>],
        names: &mut Names,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let mut written = BTreeSet::new();
        self.assigned_in_expression(condition, &mut written);
        self.assigned_in(body, &mut written);
        let (header, carried) = self.loop_header(module, written, names, None, pos)?;
        let test = self.expression(module, condition, names)?;
        if self.blocks[self.current].end.is_some() {
            return Ok(test);
        }
        self.require_type(Some(Ty::Bool), test, pos, "while condition")?;
        #[cfg(feature = "cpp-codegen")]
        let test_block = self.current;
        let exit = self.enter_loop_body(test);
        let mut loop_names = names.clone();
        self.enter_owner_scope();
        self.loops.push(Loop {
            header,
            frame: self.calls.len(),
            carried,
            unique_index: None,
            cursor: None,
            break_exit: None,
            break_values: Vec::new(),
        });
        let ranges = self.ranges.len();
        self.assume_condition(test, true);
        self.block_with_tail(module, body.iter(), &mut loop_names, false)?;
        self.ranges.truncate(ranges);
        if self.blocks[self.current].end.is_none() {
            self.next_iteration(module, &loop_names, pos)?;
        }
        self.pop_owner_scope();
        #[cfg(feature = "cpp-codegen")]
        if self.loops.last().unwrap().break_exit.is_none() {
            self.blocks[header].loop_test = Some(test_block);
        }
        self.finish_loop(module, exit, names, pos)?;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    pub(super) fn for_loop(
        &mut self,
        module: usize,
        element: &str,
        iterable: usize,
        body: &[Statement<'a>],
        names: &mut Names,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if self.steps[iterable].empty_group.is_some() {
            return Err(self.steps[iterable].unknown_element());
        }
        if named_constant(element).is_some() {
            return Err(Diagnostic::new(
                "NameError",
                pos,
                format!("{element} is read-only"),
            ));
        }
        let mut written = BTreeSet::new();
        self.assigned_in(body, &mut written);
        written.remove(element);
        let initial = self.for_method(
            module,
            ("IntoIterator", "into_iter"),
            iterable,
            None,
            names,
            pos,
        )?;
        self.bind_owners(module, std::iter::once(initial), pos)?;
        let preheader = self.current;
        let (header, carried) = self.loop_header(module, written, names, Some(initial), pos)?;
        let cursor = self.parameter_like(module, initial, pos);
        names.values.insert("#for".into(), cursor);
        let place = names
            .location("#for")
            .and_then(|p| names.borrow_input(p));
        let next = self.for_method(
            module,
            ("Iterator", "next"),
            cursor,
            place,
            names,
            pos,
        )?;
        let next_cursor = names.values.remove("#for").expect("loop cursor");
        // A recoverable Iterator::Error wraps the Option in a Result. Propagate
        // it before testing Some, just as an explicit cursor.next()? would.
        let option = if self.is_std_result(&self.steps[next].ty, pos) {
            self.propagate_result(module, next, names, pos)?
        } else {
            next
        };
        let Item::Variant(_, _, some) =
            self.project.std_item(&["option", "Option", "Some"], pos)?
        else {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "expected std::option::Option::Some",
            ));
        };
        let tag = self.push(
            module,
            Instruction::Apply(Operator::Discriminant, vec![option]),
            pos,
        )?;
        let some_tag = self.push(module, Instruction::Literal(Value::I64(some as i64)), pos)?;
        let test = self.push(
            module,
            Instruction::Apply(Operator::Eq, vec![tag, some_tag]),
            pos,
        )?;
        #[cfg(feature = "cpp-codegen")]
        let test_block = self.current;
        let exit = self.enter_loop_body(test);
        let item = self.push(
            module,
            Instruction::Apply(Operator::Payload(some, 0), vec![option]),
            pos,
        )?;
        #[cfg(any(feature = "ts", feature = "cpp-codegen"))]
        if self.project.cfg.keep_binding_names() && self.project.modules[module].owned && element != "_" {
            self.steps[item].binding_name = Some(element.into());
        }
        let mut loop_names = names.clone();
        loop_names.bind_scoped(element, item);
        let body_block = self.current;
        let is_range = matches!((&self.steps[iterable].ty, self.project.std_item(&["ops", "Range"], pos)?),
            (Ty::Struct(s), Item::Struct(m, _)) if s.0.name == "Range" && s.0.module == self.project.modules[m].identity);
        self.enter_owner_scope();
        self.bind_owners(module, std::iter::once(item), pos)?;
        self.loops.push(Loop {
            header,
            frame: self.calls.len(),
            carried,
            unique_index: is_range.then_some(item),
            cursor: Some(next_cursor),
            break_exit: None,
            break_values: Vec::new(),
        });
        let ranges = self.ranges.len();
        if is_range && self.steps[item].ty == Ty::I64 {
            self.assume_range_item(item, iterable);
        }
        self.block_with_tail(module, body.iter(), &mut loop_names, false)?;
        self.ranges.truncate(ranges);
        if self.blocks[self.current].end.is_none() {
            self.next_iteration(module, &loop_names, pos)?;
        }
        self.pop_owner_scope();
        #[cfg(feature = "cpp-codegen")]
        if self.loops.last().unwrap().break_exit.is_none() {
            self.blocks[header].loop_test = Some(test_block);
            if matches!(&self.steps[initial].ty, Ty::Struct(s) if s.is_slice_iter()
                    || s.0.module == "std/src/slice.airr" && s.0.name == "ByteIter")
                || is_range && self.steps[item].ty == Ty::I64
                    && self.steps[initial].ty == self.steps[iterable].ty
                    && matches!(&self.steps[initial].ty, Ty::Struct(s) if s.0.arguments == [Ty::I64])
            {
                self.blocks[header].iter_item = Some(item);
            }
        }
        if is_range
            && self.steps[item].ty == Ty::I64
            && self.steps[initial].ty == self.steps[iterable].ty
            && matches!(&self.steps[initial].ty, Ty::Struct(s) if s.0.arguments == [Ty::I64])
            && matches!(self.blocks[body_block].end, Some(Terminator::Jump { to, .. }) if to == header)
        {
            self.blocks[preheader].range_loop = Some(super::RangeLoop {
                header,
                body: body_block,
                exit,
                item,
            });
        }
        if matches!(self.blocks[body_block].end, Some(Terminator::Jump { to, .. }) if to == header)
            && let Ty::Struct(s) = &self.steps[initial].ty
            && s.0.name == "Chunks"
            && let Ok(Item::Struct(m, _)) = self.project.std_item(&["slice", "Chunks"], pos)
            && s.0.module == self.project.modules[m].identity
        {
            let mut def = initial;
            while let Instruction::Alias(input) = self.steps[def].instruction {
                def = input;
            }
            if let Instruction::Apply(Operator::Construct(_), fields) = &self.steps[def].instruction
                && let &[source, width, offset] = fields.as_slice()
                // The standard constructor checks dynamic widths. A hand-built
                // cursor can only use the native iterator with a positive width.
                && ((self.steps[def].source == self.project.modules[m].source
                    && matches!(self.steps[offset].instruction, Instruction::Literal(Value::I64(0))))
                    || matches!(self.steps[width].instruction, Instruction::Literal(Value::I64(n)) if n > 0))
            {
                self.blocks[preheader].chunks_loop = Some(super::ChunksLoop {
                    region: super::RangeLoop {
                        header,
                        body: body_block,
                        exit,
                        item,
                    },
                    source,
                    width,
                    offset,
                });
            }
        }
        self.finish_loop(module, exit, names, pos)?;
        // Both normal exhaustion and break leave the cursor in next_cursor.
        // End its lifetime here so a stopped producer can release its buffers.
        self.track_temporary(module, next_cursor, pos)?;
        self.push(module, Instruction::Literal(Value::Null), pos)
    }

    fn for_method(
        &mut self,
        module: usize,
        (trait_name, method): (&str, &str),
        receiver: usize,
        place: Option<super::BorrowInput>,
        names: &mut Names,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let target = self.project.std_item(&["iter", trait_name, method], pos)?;
        self.call(
            module,
            Some(super::Target::Item(target)),
            super::Call {
                name: method,
                arguments: &[Argument {
                    label: None,
                    access: Access::Receiver,
                }],
                places: &[place],
                types: &[],
                pos,
            },
            vec![receiver],
            names,
        )
    }
}
