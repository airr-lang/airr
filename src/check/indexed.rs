//! Length-indexed data. Match coverage is checked against the declared
//! index before calls specialize the storage to a fixed-size array.
use super::{Compiler, Diagnostic, Instruction, Locals, Operator, Position, Project, Ty, Value};
use crate::{
    modules::Item,
    parser::{Access, Expr, Import, MatchArm},
    value::RecordType,
};

mod constraints;
pub(crate) use constraints::validate;

type Family = (usize, usize);

fn branches<'a>(
    project: &Project<'a>,
    module: usize,
    imports: Option<&[Import<'a>]>,
    (owner, index): Family,
    arms: &[MatchArm<'_>],
    possible: [bool; 2],
    pos: Position,
) -> Result<[Option<usize>; 2], Diagnostic> {
    let family = &project.modules[owner].file.enums[index];
    let cons = family.successor.unwrap();
    let mut selected = [None; 2];
    for (i, arm) in arms.iter().enumerate() {
        let invalid = |msg| Diagnostic::new("TypeError", arm.pos, msg);
        if arm.variant == "_" && arm.bindings.is_empty() {
            if selected.iter().all(Option::is_some) && !arm.implicit_fallback {
                return Err(invalid("unreachable match arm"));
            }
            for slot in &mut selected {
                slot.get_or_insert(i);
            }
            continue;
        }
        let Some(Item::Variant(m, j, tag)) =
            project.resolve_item(module, &arm.variant, arm.pos, imports)?
        else {
            return Err(invalid("expected a length-indexed constructor"));
        };
        if (m, j) != (owner, index) {
            return Err(invalid("constructor belongs to a different family"));
        }
        if family.variants[tag].1.len() != arm.bindings.len()
            || !arm.null_fields.is_empty()
            || !arm.references.is_empty()
        {
            return Err(invalid(
                "expected positional value bindings for indexed constructor",
            ));
        }
        if selected[usize::from(tag == cons)].replace(i).is_some() {
            return Err(invalid("unreachable match arm"));
        }
    }
    for (i, tag) in [1 - cons, cons].into_iter().enumerate() {
        if possible[i] && selected[i].is_none() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("non-exhaustive match, missing {}", family.variants[tag].0),
            ));
        }
    }
    Ok(selected)
}

impl<'a> Compiler<'_, 'a> {
    pub(super) fn nat_index(&self, id: usize, pos: Position) -> Result<i64, Diagnostic> {
        // Only values proved static may select a fixed layout. Do not mark
        // ordinary Nat parameters as const arguments in the caller's scope.
        match &self.original(id).instruction {
            Instruction::Literal(Value::I64(n)) if *n >= 0 => Ok(*n),
            Instruction::Literal(Value::Nat(n)) => n.as_str().parse().map_err(|_| {
                Diagnostic::new("ShapeError", pos, "length index overflow")
            }),
            _ => Err(Diagnostic::new(
                "ShapeError",
                pos,
                "expected a statically known nonnegative Nat index",
            )),
        }
    }

    fn component(
        &mut self,
        module: usize,
        vector: usize,
        i: usize,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if let Instruction::Apply(Operator::Construct(_), ids) = &self.original(vector).instruction
        {
            return Ok(ids[i]);
        }
        self.push(
            module,
            Instruction::Apply(Operator::Field(i.to_string()), vec![vector]),
            pos,
        )
    }

    pub(super) fn construct_indexed(
        &mut self,
        module: usize,
        (owner, index): Family,
        item: Ty,
        ids: &[usize],
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        let defining = &self.project.modules[owner];
        let name = defining.file.enums[index].name;
        let layout = |len| {
            RecordType::indexed(&defining.identity, name, item.clone(), len)
                .map_err(|why| Diagnostic::new("CompileError", pos, why))
        };
        let mut fields = vec![];
        if let &[k, head, tail] = ids {
            let n = usize::try_from(self.nat_index(k, pos)?)
                .map_err(|_| Diagnostic::new("ShapeError", pos, "length index overflow"))?;
            self.require_type(Some(item.clone()), head, pos, "head")?;
            self.require_type(Some(Ty::Struct(layout(n)?)), tail, pos, "tail")?;
            fields.push(head);
            for i in 0..n {
                fields.push(self.component(module, tail, i, pos)?);
            }
        }
        let record = layout(fields.len())?;
        self.push(
            module,
            Instruction::Apply(Operator::Construct(record), fields),
            pos,
        )
    }

    pub(super) fn match_indexed(
        &mut self,
        module: usize,
        value: usize,
        arms: &[MatchArm<'a>],
        names: &mut Locals,
        pos: Position,
        take: bool,
    ) -> Result<usize, Diagnostic> {
        let Ty::Struct(s) = self.steps[value].ty.clone() else {
            unreachable!()
        };
        let family = self
            .project
            .modules
            .iter()
            .enumerate()
            .find_map(|(m, def)| {
                if Some(def.identity.as_str()) != s.indexed_owner() {
                    return None;
                }
                def.file
                    .enums
                    .iter()
                    .position(|e| e.name == s.0.name && e.successor.is_some())
                    .map(|i| (m, i))
            })
            .ok_or_else(|| Diagnostic::new("TypeError", pos, "missing length-indexed family"))?;
        let n = s.0.fields.len();
        let selected = branches(
            self.project,
            module,
            self.imports(),
            family,
            arms,
            [n == 0, n > 0],
            pos,
        )?;
        let arm = &arms[selected[usize::from(n > 0)].unwrap()];
        let mut locals = names.clone();
        if let [k, head, tail] = arm.bindings.as_slice() {
            let len = n - 1;
            if *k != "_" {
                let id = self.push(
                    module,
                    Instruction::Literal(Value::I64(len as i64)),
                    arm.pos,
                )?;
                locals.bind_scoped(k, id);
                locals.indices.insert(k.to_string(), (id, len as i64));
            }
            if *head != "_" {
                let id = self.component(module, value, 0, arm.pos)?;
                locals.bind_scoped(head, id);
            }
            if *tail != "_" {
                let layout = RecordType::indexed(
                    s.indexed_owner().unwrap(),
                    &s.0.name,
                    s.0.arguments[0].clone(),
                    len,
                )
                .map_err(|why| Diagnostic::new("CompileError", arm.pos, why))?;
                let fields = (1..n)
                    .map(|i| self.component(module, value, i, arm.pos))
                    .collect::<Result<_, _>>()?;
                let id = self.push(
                    module,
                    Instruction::Apply(Operator::Construct(layout), fields),
                    arm.pos,
                )?;
                locals.bind_scoped(tail, id);
            }
        }
        let result = self.value_block(module, &arm.body, &mut locals, take)?;
        names.merge_branch(locals);
        match result {
            Some(id) => Ok(id),
            None => self.push(module, Instruction::Literal(Value::Null), arm.pos),
        }
    }
}

impl<'a> Compiler<'_, 'a> {
    // Fuse the borrowed zip/map/sum chain for fixed arrays. Invoke the user's
    // closure once per pair and accumulate left to right, even for constants.
    pub(super) fn indexed_sum(
        &mut self,
        module: usize,
        code: &[(Expr<'a>, Position)],
        names: &mut Locals,
    ) -> Result<Option<usize>, Diagnostic> {
        let Some((Expr::Method { name: "sum", .. }, pos)) = code.last() else {
            return Ok(None);
        };
        let pos = *pos;
        let nodes = code
            .iter()
            .filter_map(|(e, _)| {
                (!matches!(e, Expr::Callee { .. } | Expr::ArgumentValue(_))).then_some(e)
            })
            .collect::<Vec<_>>();
        let [a, b, zip, Expr::Closure(map), apply, sum] = nodes.as_slice() else {
            return Ok(None);
        };
        fn receiver<'s>(e: &'s Expr<'_>) -> Option<&'s str> {
            if let Expr::Call {
                name,
                dotted: true,
                arguments,
                types,
                ..
            } = e
                && arguments.is_empty()
                && types.is_empty()
            {
                name.strip_suffix("::iter")
            } else {
                None
            }
        }
        let method = |expr: &Expr<'_>, want: &str, arity: usize| {
            matches!(expr,
            Expr::Method{name,arguments,types,field_first:false,..} if *name == want && types.is_empty()
                && arguments.len()==arity && arguments.iter().all(|arg| arg.access == Access::Read && arg.label.is_none()))
        };
        let (Some(a), Some(b)) = (receiver(a), receiver(b)) else {
            return Ok(None);
        };
        if !method(zip, "zip", 1)
            || !method(apply, "map", 1)
            || !method(sum, "sum", 0)
            || map.writable_captures != 0
            || !names.values.get(a).is_some_and(
                |&id| matches!(&self.steps[id].ty,Ty::Struct(s) if s.indexed_owner().is_some()),
            )
        {
            return Ok(None);
        }
        let (Some(a), Some(b)) = (
            self.local_value(module, a, names, pos)?,
            self.local_value(module, b, names, pos)?,
        ) else {
            return Ok(None);
        };
        self.require_type(Some(self.steps[a].ty.clone()), b, pos, "zip")?;
        let Some((item, n)) = self.steps[a].ty.array_parts() else {
            return Ok(None);
        };
        if *item != Ty::F64 {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                "indexed sum expects f64 elements",
            ));
        }
        // A pure arithmetic map can be inlined even by the constant evaluator,
        // which has no first-class runtime closure values.
        let invalid = || {
            Diagnostic::new(
                "TypeError",
                map.pos,
                "expected a pair of f64 values mapped by a scalar arithmetic expression",
            )
        };
        let [pattern, body] = map.body.as_slice() else {
            return Err(invalid());
        };
        let Some(pair) = &pattern.pattern else {
            return Err(invalid());
        };
        let [(left, _, false), (right, _, false)] = pair.fields.as_slice() else {
            return Err(invalid());
        };
        if !pair.null_fields.is_empty()
            || body.binding.is_some()
            || body.pattern.is_some()
            || map.returns.is_some()
            || !body.expression.iter().all(|(e, _)| match e {
                Expr::Name(s) => s == left || s == right,
                Expr::Binary(Operator::Add | Operator::Sub | Operator::Mul) => true,
                _ => false,
            })
        {
            return Err(invalid());
        }
        let mut scope = Locals::default();
        let mut acc = self.push(module, Instruction::Literal(Value::F64(0)), pos)?;
        for i in 0..n {
            let x = self.component(module, a, i, pos)?;
            let y = self.component(module, b, i, pos)?;
            scope.values.insert((*left).into(), x);
            scope.values.insert((*right).into(), y);
            let term = self.expression(module, &body.expression, &mut scope)?;
            acc = self.push(
                module,
                Instruction::Apply(Operator::Add, vec![acc, term]),
                pos,
            )?;
        }
        Ok(Some(acc))
    }
}
