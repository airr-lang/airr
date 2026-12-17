//! Observations shared by the entry checker and its nested device checkers.
//! Store only source coordinates and concrete types, never temporary step IDs.
use crate::{diagnostic::Position, parser::Function, value::Ty};
use std::collections::{BTreeMap, BTreeSet, HashMap};

mod memo;
pub(crate) use memo::Memo;

#[derive(Default)]
pub(crate) struct Facts {
    pub(super) bodies: std::collections::HashSet<Position>,
    pub writes: std::collections::HashSet<Position>,
    pub aliases: HashMap<Position, (String, bool)>,
    pub types: HashMap<Position, BTreeSet<String>>,
    pub labels: HashMap<Position, (&'static str, BTreeSet<String>)>,
    pub signatures: HashMap<Position, BTreeMap<String, BTreeSet<usize>>>,
    pub launches: HashMap<Position, String>,
    pub targets: HashMap<Position, Position>,
    // Module numbers only live until the current index has been built.
    pub imported: HashMap<Position, Option<(usize, Position, String)>>,
    pub parameters: HashMap<Position, Vec<Position>>,
}

impl Facts {
    pub(crate) fn literal(&mut self, pos: Position, expr: &crate::parser::Expr<'_>) {
        use crate::parser::Expr;
        let value = match expr {
            Expr::U8(n) => Some(super::Value::U8(*n)),
            Expr::U32(n) => Some(super::Value::U32(*n)),
            Expr::U64(n) => Some(super::Value::U64(*n)),
            Expr::I32(n) => Some(super::Value::I32(*n)),
            Expr::Usize(digits) => super::usize_literal(digits, pos).ok(),
            Expr::Number { digits, negative } => super::number(digits, *negative, pos).ok(),
            Expr::Text(_) | Expr::OwnedText(_) => return self.binding(pos, true, &Ty::String),
            Expr::Name(name) if matches!(name.as_str(), "true" | "false" | "NULL") => {
                super::named_constant(name)
            }
            _ => None,
        };
        if let Some(v) = value {
            self.binding(pos, true, &v.ty());
        }
    }

    pub(super) fn observe(&mut self, pos: Position, ty: &Ty) {
        if !ty.has_inference() {
            self.types.entry(pos).or_default().insert(format!("{ty:?}"));
        }
    }

    fn label(&mut self, pos: Position, prefix: &'static str, ty: &Ty) {
        if !ty.has_inference() {
            self.labels
                .entry(pos)
                .or_insert_with(|| (prefix, BTreeSet::new()))
                .1
                .insert(format!("{ty:?}"));
        }
    }

    pub(super) fn binding(&mut self, pos: Position, omitted: bool, ty: &Ty) {
        self.observe(pos, ty);
        if omitted {
            self.label(pos, ": ", ty);
        }
    }

    pub(super) fn function<'t>(
        &mut self,
        f: &Function<'_>,
        caller: Option<Position>,
        inputs: impl Iterator<Item = &'t Ty>,
        result: &Ty,
    ) {
        let mut parameters = Vec::new();
        for ((p, &pos), ty) in f.parameters.iter().zip(&f.positions.names).zip(inputs) {
            if p.name != "_" && !p.name.starts_with('#') {
                self.binding(pos, p.ty.is_none(), ty);
            }
            let mode = if p.mutable {
                "mut "
            } else if p.reference {
                "ref "
            } else {
                ""
            };
            parameters.push(format!("{mode}{}: {ty:?}", p.name));
        }
        if f.returns.is_none()
            && let Some(close) = f.positions.close
        {
            self.label(close, " -> ", result);
        }
        self.parameters
            .entry(f.pos)
            .or_insert_with(|| f.positions.names.clone());
        let signature = format!("fn {}({}) -> {result:?}", f.name, parameters.join(", "));
        if let Some(at) = caller.filter(|at| *at != f.pos) {
            self.targets.insert(at, f.pos);
            self.signatures
                .entry(at)
                .or_default()
                .entry(signature.clone())
                .or_default();
            self.signatures
                .entry(f.pos)
                .or_default()
                .entry(signature)
                .or_default()
                .insert(at.line);
        } else {
            self.signatures
                .entry(f.pos)
                .or_default()
                .entry(signature)
                .or_default();
        }
    }
}

impl super::Compiler<'_, '_> {
    // validate_declarations visits every concrete, owned free function once
    // with its declared inputs. Nested calls can use those signatures after
    // argument checking. Keep the body for inference and value-dependent calls.
    pub(super) fn can_use_hint_signature(
        &self,
        definition: super::FunctionId,
        f: &Function<'_>,
        inputs: &[usize],
        result: &Ty,
    ) -> bool {
        use super::simt::Context;
        let super::FunctionId::Free(owner, _) = definition else {
            return false;
        };
        let concrete = |ty: &Ty| {
            !ty.has_inference()
                && !ty.carries_borrow()
                && !ty.owns_resources()
                && ty.tensor_parts().is_none()
        };
        self.project.modules[owner].owned
            && !self.calls.is_empty()
            && matches!(self.simt, Context::Host | Context::Declaration)
            && !self.const_eval
            // Worker handle types include errors inferred from the body.
            && self.declared_effects.is_none()
            && self.calls.iter().all(|frame| frame.allowed.is_none())
            && self.scopes.is_empty()
            && !self.async_entry
            && concrete_signature(f)
            && concrete(result)
            && inputs.iter().all(|&id| {
                let step = &self.steps[id];
                step.empty_group.is_none() && !step.borrowed_slice && concrete(&step.ty)
            })
    }

    /// Describe only the dimensions visible in the checked operands at this
    /// particular launch. Never run a shape computation to fill in a blank.
    pub(super) fn launch_summary(&self, f: &Function<'_>, inputs: &[usize], device: i32) -> String {
        use super::{Instruction, Operator, TensorOp, Value};
        let dimension = |id| match self.original(id).instruction {
            Instruction::Literal(Value::I64(n)) => n.to_string(),
            _ => "?".into(),
        };
        let shape = |id| match &self.original(id).instruction {
            Instruction::Apply(Operator::Construct(_) | Operator::Vector, axes) => {
                let values = axes.iter().copied().map(dimension).collect::<Vec<_>>();
                format!("[{}]", values.join(", "))
            }
            _ => dimension(id),
        };
        let mut lines = Vec::new();
        for (parameter, &id) in f.parameters.iter().zip(inputs) {
            let step = self.original(id);
            if step.ty.tensor_parts().is_none() {
                continue;
            }
            let dimensions = match &step.instruction {
                Instruction::Apply(Operator::Tensor(TensorOp::Fill(..)), args) => shape(args[0]),
                Instruction::Apply(Operator::Tensor(TensorOp::New(_)), args) if args.len() == 2 => {
                    shape(args[1])
                }
                _ => "?".into(),
            };
            lines.push(format!("{} shape = {dimensions}", parameter.name));
        }
        let count = f.parameters.len();
        lines.push(format!(
            "grid_dim = {}, block_dim = {}",
            shape(inputs[count]),
            shape(inputs[count + 1])
        ));
        if device >= 0 {
            lines.push(format!("device = cuda:{device}"));
        }
        lines.join("\n")
    }
}

fn concrete_signature(f: &Function<'_>) -> bool {
    f.returns.is_some()
        && !f.is_generic()
        && !f.const_only
        && !f.is_async
        && !f.tile
        && !f.no_alloc
        && !f.pure
        && !f.contract.active()
        && !f.infer_raises
        && f.raises.is_none()
        && !f.return_origins.is_reference()
        && f.parameters.iter().all(|p| p.ty.is_some())
}
