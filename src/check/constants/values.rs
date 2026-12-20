//! Check the whole type, including empty arrays and inactive enum variants.
//! A proof may pass its own handles between calls but never export them.
use super::{
    Compiler, Diagnostic, Instruction, Operator, Position, Step, Ty, Value, add_callers,
    is_proof_handle,
};
use crate::value::HashOp;

// A Box key has no field layout. Follow a recursive edge only when the
// enclosing enum supplies the full layout, including its type arguments.
pub(super) fn recursive_field(ty: &Ty, field: &Ty) -> bool {
    matches!(field, Ty::Struct(s) if s.is_box() && s.0.arguments.as_slice() == [ty.box_key()])
}

pub(super) fn boxed_enum(ty: &Ty) -> bool {
    matches!(ty, Ty::Enum(e) if e.0.variants.iter()
        .flat_map(|v| &v.fields).any(|f| recursive_field(ty, f)))
}

impl Compiler<'_, '_> {
    // Rebuild owned data at each runtime use. A snapshot stores a box's
    // contents, whereas runtime IR uses BoxNew to allocate a fresh owner.
    pub(in crate::check) fn push_constant(
        &mut self,
        module: usize,
        value: Value,
        pos: Position,
    ) -> Result<usize, Diagnostic> {
        if self.const_eval || !value.ty().owns_resources() {
            return self.push(module, Instruction::Literal(value), pos);
        }
        let (op, items) = match value {
            Value::Variant(e, tag, items) => (Operator::Variant(e, tag), items),
            Value::Struct(s, items) if s.is_box() => (Operator::BoxNew(self.owner_scope()), items),
            Value::Struct(s, items) => (Operator::Construct(s), items),
            Value::Hash(map, _, items) => {
                let width = map.0.len();
                let mut id = self.push(
                    module,
                    Instruction::Apply(Operator::Hash(HashOp::New(map)), vec![]),
                    pos,
                )?;
                let mut entries = items.0.into_iter();
                while let Some(key) = entries.next() {
                    let k = self.push_constant(module, key, pos)?;
                    let mut args = vec![id, k];
                    if width == 2 {
                        let value = entries.next().expect("checked map entry");
                        args.push(self.push_constant(module, value, pos)?);
                    }
                    id = self.push(
                        module,
                        Instruction::Apply(Operator::Hash(HashOp::Put), args),
                        pos,
                    )?;
                }
                return Ok(id);
            }
            _ => {
                return Err(Diagnostic::new(
                    "TypeError",
                    pos,
                    "unsupported owned constant",
                ));
            }
        };
        let args = items
            .0
            .into_iter()
            .map(|item| super::with_stack(|| self.push_constant(module, item, pos)))
            .collect::<Result<_, _>>()?;
        self.push(module, Instruction::Apply(op, args), pos)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Destination {
    Local,
    Runtime,
    Script,
}

pub(super) fn materializable(ty: &Ty) -> bool {
    Destination::Runtime.accepts(ty)
}

impl Destination {
    pub(super) fn accepts(self, ty: &Ty) -> bool {
        self.visit(ty).is_ok()
    }

    pub(super) fn check(self, step: &Step) -> Result<(), Diagnostic> {
        self.visit(&step.ty).map_err(|path| {
            let mut message = format!("unsupported type in const evaluation: {path}");
            add_callers(&mut message, step.caller.as_deref());
            Diagnostic::new("TypeError", step.pos, message).in_file(&step.source)
        })
    }

    fn visit(self, ty: &Ty) -> Result<(), String> {
        if let Some((item, _)) = ty.array_parts() {
            return self
                .visit(item)
                .map_err(|why| format!("Array element -> {why}"));
        }
        match ty {
            Ty::Bool
            | Ty::Char
            | Ty::U8
            | Ty::I64
            | Ty::Nat
            | Ty::Usize
            | Ty::F64
            | Ty::Null
            | Ty::String
            | Ty::RustNumber(_) => Ok(()),
            Ty::Vector(element) => self
                .visit(&element.ty())
                .map_err(|why| format!("Vec element -> {why}")),
            Ty::Hash(map) => {
                self.visit(map.key())
                    .map_err(|why| format!("{} key -> {why}", map.name()))?;
                if let Some(value) = map.value() {
                    self.visit(value).map_err(|why| format!("HashMap value -> {why}"))?;
                }
                Ok(())
            }
            Ty::Struct(_) if is_proof_handle(ty) => match self {
                Self::Local => Ok(()),
                Self::Runtime | Self::Script => Err(format!("proof handle {ty:?}")),
            },
            // The checker inlines calls. Iterator adapters can carry closures
            // as data, but all captures must be supported by the interpreter.
            Ty::Closure(c) if matches!(self, Self::Script) => {
                for capture in &c.0.captures {
                    self.visit(&capture.ty)?;
                }
                Ok(())
            }
            Ty::Struct(s)
                if s.is_tuple()
                    || (s.0.module != "<builtin>"
                        && s.arena_element().is_none()
                        && s.marker_kind().is_none()
                        && ty.parameter_name().is_none()
                        && s.opaque_path().is_none()
                        && s.rust_path().is_none()) =>
            {
                for field in &s.0.fields {
                    self.visit(&field.ty)
                        .map_err(|why| format!("{}.{} -> {why}", s.0.name, field.name))?;
                }
                Ok(())
            }
            Ty::Enum(e) => {
                for variant in &e.0.variants {
                    for (i, field) in variant.fields.iter().enumerate() {
                        if recursive_field(ty, field) {
                            continue;
                        }
                        self.visit(field).map_err(|why| {
                            format!("{}::{}[{i}] -> {why}", e.0.name, variant.name)
                        })?;
                    }
                }
                Ok(())
            }
            _ => Err(format!("{ty:?}")),
        }
    }
}
