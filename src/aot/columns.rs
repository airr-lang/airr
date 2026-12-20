pub(super) use crate::storage::scalar_vector;
use crate::{
    check::{Checked, Instruction, Step, Terminator},
    rewrites::Rewrites,
    value::{Element, Operator, Ty, Value},
};
use std::collections::{HashMap, HashSet};

/// A successful in-place store preserves a scalar view's allocation, start and
/// length. A later slice with the same bounds in this block can reuse the view
/// (and its first bounds check), even though its elements may have changed.
pub(super) fn reuse_slices(program: &Checked, rewrites: &mut Rewrites) {
    let mut roots = Vec::with_capacity(program.steps.len());
    let mut slices = HashMap::new();
    for (id, step) in program.steps.iter().enumerate() {
        let op = rewrites.instructions.get(&id).unwrap_or(&step.instruction);
        let mut root = id;
        if !step.analysis_only {
            match op {
                Instruction::Alias(input) => root = roots[*input],
                Instruction::Apply(Operator::StoreElement, args) => root = roots[args[0]],
                Instruction::Apply(Operator::Slice, args) if scalar_vector(&step.ty) => {
                    let key = (step.block, roots[args[0]], roots[args[1]], roots[args[2]]);
                    root = *slices.entry(key).or_insert(id);
                    if root != id {
                        rewrites.instructions.insert(id, Instruction::Alias(root));
                    }
                }
                _ => (),
            }
        }
        roots.push(root);
    }
}

pub(super) fn contains_vector(ty: &Ty) -> bool {
    match ty {
        Ty::Vector(_) => true,
        Ty::Hash(map) => map.0.iter().any(contains_vector),
        Ty::Struct(_) | Ty::Closure(_) => {
            ty.fields().unwrap().iter().any(|f| contains_vector(&f.ty))
        }
        Ty::Enum(e) => {
            e.0.variants
                .iter()
                .any(|v| v.fields.iter().any(contains_vector))
        }
        _ => false,
    }
}

/// Select storage for local scalar vectors after compaction and borrow checks.
pub(super) struct Columns {
    pub fixed: bool,
    pub owned: bool,
    pub length_only_masks: HashSet<usize>,
    index_storage: HashSet<usize>,
    index_views: HashMap<usize, usize>,
}

impl Columns {
    pub fn analyze(p: &Checked, rewrites: &Rewrites, returns_value: bool) -> Self {
        use Operator::*;
        let instruction = |i| {
            rewrites
                .instructions
                .get(&i)
                .unwrap_or(&p.steps[i].instruction)
        };
        let mut fixed = false;
        let local = p.workers.is_empty()
            && !(returns_value && contains_vector(&p.steps[p.outputs[0]].ty))
            && !p.blocks[0]
                .arguments
                .iter()
                .any(|&i| contains_vector(&p.steps[i].ty));
        let mut allowed = local && crate::check::graph::entry_once(&p.blocks);
        let mut value_ops = local;
        let mut grows = false;
        let mut uses = vec![0; p.steps.len()];
        let mut indices = vec![];
        let mut masks = vec![];
        let mut lengths = HashMap::<usize, usize>::new();
        for (i, step) in p.steps.iter().enumerate().filter(|(_, s)| !s.analysis_only) {
            // Named fields use the same shared representation in the type
            // declaration, its methods, and every function passing the value.
            if let Ty::Struct(s) = &step.ty
                && s.named_layout() && contains_vector(&step.ty)
            {
                allowed = false;
                value_ops = false;
            }
            // Keys must keep their contents after insertion. A FixedVector
            // borrows mutable cells, even when nested in a record or enum.
            if let Ty::Hash(map) = &step.ty
                && !matches!(map.key(), Ty::Vector(Element::U8))
                && contains_vector(map.key())
            {
                allowed = false;
            }
            match instruction(i) {
                // Empty vectors use Default and can still be compacted into
                // another vector's storage. Nonempty literals need an owner.
                Instruction::Literal(Value::Vector(_, items)) if items.0.is_empty() => {}
                Instruction::Literal(_) if contains_vector(&step.ty) => allowed = false,
                Instruction::Apply(op, args) => {
                    for &arg in args {
                        uses[arg] += 1;
                    }
                    if contains_vector(&step.ty)
                        || args.iter().any(|&id| contains_vector(&p.steps[id].ty))
                    {
                        grows |= matches!(op, Append | ReserveHint) && scalar_vector(&step.ty);
                        value_ops &= matches!(
                            op,
                            Vector
                                | Indices
                                | Filled(_)
                                | Repeat
                                | Append
                                | ReserveHint
                                | Length
                                | Index
                                | Construct(_)
                                | Field(_)
                                | Closure(_)
                                | Capture(_)
                                | Variant(..)
                                | Discriminant
                                | Payload(..)
                        );
                    }
                    // These operations return a newly allocated vector whose owner
                    // cannot be a borrowed FixedVector over a predeclared buffer.
                    if scalar_vector(&step.ty)
                        && matches!(op, Eq | Ne | Lt | Le | Gt | Ge | SetRange | CopyBytes)
                        || matches!(op, Index) && matches!(p.steps[args[1]].ty, Ty::Vector(_))
                    {
                        allowed = false;
                    }
                    match op {
                        Index if p.steps[args[1]].ty == Ty::Vector(Element::Bool) => masks.push(i),
                        Length => *lengths.entry(args[0]).or_default() += 1,
                        Indices | Filled(_) | Repeat | Vector if scalar_vector(&step.ty) => {
                            fixed = true;
                            allowed &= step.block == 0;
                            if *op == Indices {
                                indices.push((i, args[0]));
                            }
                        }
                        Append | ReserveHint | SetElement | SetRange | CopyBytes | FromUtf8
                        | Io(..) | Call(_) | Tensor(_)
                            if contains_vector(&step.ty)
                                || args.iter().any(|&id| contains_vector(&p.steps[id].ty)) =>
                        {
                            allowed = false
                        }
                        _ => (),
                    }
                }
                Instruction::Alias(input) => uses[*input] += 1,
                Instruction::RustCall(_, args) => {
                    if contains_vector(&step.ty) || args.iter().any(|&a| contains_vector(&p.steps[a].ty))
                    {
                        allowed = false;
                    }
                    value_ops &= !contains_vector(&step.ty)
                        && args.iter().all(|&id| !contains_vector(&p.steps[id].ty));
                    for &arg in args {
                        uses[arg] += 1;
                    }
                }
                _ => (),
            }
        }
        for b in &p.blocks {
            if let Some(Terminator::Jump { args, .. }) = &b.end {
                for &arg in args {
                    uses[arg] += 1;
                }
            }
        }
        for &id in &p.outputs {
            uses[id] += 1;
        }
        let mut index_storage = HashSet::new();
        let mut index_views = HashMap::new();
        for (id, source) in indices {
            if uses[source] == 1
                && matches!(
                    instruction(source),
                    Instruction::Apply(Filled(Element::I64), _)
                )
            {
                index_storage.insert(source);
                index_views.insert(id, source);
            }
        }
        Self {
            fixed: fixed && allowed,
            owned: grows && value_ops,
            length_only_masks: masks
                .into_iter()
                .filter(|&i| lengths.get(&i) == Some(&uses[i]))
                .collect(),
            index_storage,
            index_views,
        }
    }

    pub fn allocation(
        &self,
        id: usize,
        step: &Step,
        op: &Operator,
        args: &[usize],
    ) -> Option<String> {
        if !scalar_vector(&step.ty) {
            return None;
        }
        match op {
            Operator::Filled(_) | Operator::Repeat => {
                let prefix = step.runtime_error("LengthError", "");
                let (count, seed) = args.split_last()?;
                let call = if self.index_storage.contains(&id) {
                    format!("airr_std::vector_storage::indices(_value{count})")
                } else {
                    let seed = seed
                        .first()
                        .map_or_else(|| "Default::default()".into(), |i| format!("_value{i}"));
                    format!("airr_std::vector_storage::filled({seed}, _value{count})")
                };
                Some(format!(
                    r#"{call}.map_err(|e| format!("{{}}{{e}}", {prefix:?}))?"#
                ))
            }
            Operator::Indices if !self.index_views.contains_key(&id) => {
                Some(format!("(0.._value{}.len() as i64).collect()", args[0]))
            }
            Operator::Vector => Some(format!(
                "vec![{}]",
                args.iter()
                    .map(|i| format!("_value{i}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )),
            _ => None,
        }
    }

    pub fn index_source(&self, i: usize) -> Option<usize> {
        self.index_views.get(&i).copied()
    }

    /// Project through inlined iterator records before deciding which Vecs
    /// need copying. An immutable SSA alias can always read its definition.
    pub fn forward_values(&self, p: &Checked, rewrites: &mut Rewrites) {
        let mut roots = Vec::with_capacity(p.steps.len());
        for id in 0..p.steps.len() {
            let instruction = |i: usize| {
                rewrites
                    .instructions
                    .get(&i)
                    .unwrap_or(&p.steps[i].instruction)
            };
            let op = instruction(id);
            let mut root = id;
            if let Some(source) = self.index_source(id) {
                root = roots[source];
            } else {
                match op {
                    Instruction::Alias(input) => root = roots[*input],
                    Instruction::Apply(op @ (Operator::Field(_) | Operator::Capture(_)), args) => {
                        let record = roots[args[0]];
                        if let Instruction::Apply(
                            Operator::Construct(_) | Operator::Closure(_),
                            fields,
                        ) = instruction(record)
                        {
                            let field = match op {
                                Operator::Field(name) => p.steps[record]
                                    .ty
                                    .fields()
                                    .unwrap()
                                    .iter()
                                    .position(|f| f.name == *name)
                                    .unwrap(),
                                Operator::Capture(i) => *i,
                                _ => unreachable!(),
                            };
                            root = roots[fields[field]];
                        }
                    }
                    _ => {}
                }
            }
            if root != id {
                rewrites.instructions.insert(id, Instruction::Alias(root));
            } else if let Instruction::Apply(op, args) = op
                && args.iter().any(|&a| roots[a] != a)
            {
                rewrites.instructions.insert(
                    id,
                    Instruction::Apply(op.clone(), args.iter().map(|&a| roots[a]).collect()),
                );
            }
            roots.push(root);
        }
    }
}
