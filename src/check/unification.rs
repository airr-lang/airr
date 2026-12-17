use super::{Compiler, Diagnostic, Instruction, Operator, Position, Ty, Value};
use std::sync::Arc;

// Constructor parameters without a payload (e.g. None) acquire their type from
// the same constraints as payload-bearing variants: an argument, arm or binding.
fn resolve(ty: &Ty, variables: &[Option<Ty>]) -> Result<Ty, String> {
    if !ty.has_inference() {
        return Ok(ty.clone());
    }
    Ok(match ty {
        Ty::Infer(i) => match &variables[*i] {
            Some(value) => resolve(value, variables)?,
            None => ty.clone(),
        },
        Ty::InferredVector(i) => {
            let el = resolve(&Ty::Infer(*i), variables)?;
            Ty::vector_of(&el).ok_or_else(|| format!("unsupported vector element type {el:?}"))?
        }
        Ty::Vector(el) => {
            let ty = resolve(&el.ty(), variables)?;
            Ty::vector_of(&ty).ok_or_else(|| format!("unsupported vector element type {ty:?}"))?
        }
        Ty::Hash(t) => Ty::Hash(crate::value::HashType(
            t.0.iter()
                .map(|t| resolve(t, variables))
                .collect::<Result<_, _>>()?,
        )),
        Ty::Struct(s) => {
            let mut s = s.clone();
            let layout = Arc::make_mut(&mut s.0);
            for t in layout
                .arguments
                .iter_mut()
                .chain(layout.fields.iter_mut().map(|f| &mut f.ty))
            {
                *t = resolve(t, variables)?;
            }
            Ty::Struct(s)
        }
        Ty::Enum(e) => {
            let mut e = e.clone();
            let layout = Arc::make_mut(&mut e.0);
            for t in layout
                .arguments
                .iter_mut()
                .chain(layout.variants.iter_mut().flat_map(|v| &mut v.fields))
            {
                *t = resolve(t, variables)?;
            }
            Ty::Enum(e)
        }
        Ty::Closure(c) => {
            let mut c = c.clone();
            let layout = Arc::make_mut(&mut c.0);
            for f in layout.captures.iter_mut().chain(&mut layout.generics) {
                f.ty = resolve(&f.ty, variables)?;
            }
            Ty::Closure(c)
        }
        _ => ty.clone(),
    })
}

fn occurs(variable: usize, ty: &Ty) -> bool {
    match ty {
        Ty::Vector(el) => occurs(variable, &el.ty()),
        Ty::Hash(t) => t.0.iter().any(|a| occurs(variable, a)),
        Ty::Infer(i) | Ty::InferredVector(i) => variable == *i,
        Ty::Enum(e) => e.0.arguments.iter().any(|a| occurs(variable, a)),
        Ty::Struct(s) => s.0.arguments.iter().any(|a| occurs(variable, a)),
        Ty::Closure(c) => {
            c.0.captures
                .iter()
                .chain(&c.0.generics)
                .any(|f| occurs(variable, &f.ty))
        }
        _ => false,
    }
}

impl Compiler<'_, '_> {
    pub(super) fn type_variable(&mut self) -> Ty {
        let i = self.inferred.len();
        self.inferred.push(None);
        Ty::Infer(i)
    }

    pub(super) fn resolve_inference(&self, ty: &Ty, pos: Position) -> Result<Ty, Diagnostic> {
        resolve(ty, &self.inferred).map_err(|why| Diagnostic::new("TypeError", pos, why))
    }

    pub(super) fn constrain_types(
        &mut self,
        a: &Ty,
        b: &Ty,
        pos: Position,
        name: &str,
    ) -> Result<(), Diagnostic> {
        let a = self.resolve_inference(a, pos)?;
        let b = self.resolve_inference(b, pos)?;
        if a == b {
            return Ok(());
        }
        match (&a, &b) {
            (Ty::Infer(i), t) | (t, Ty::Infer(i)) if !occurs(*i, t) => {
                self.inferred[*i] = Some(t.clone());
                let resolve = |ty: &Ty| {
                    resolve(ty, &self.inferred)
                        .map_err(|why| Diagnostic::new("TypeError", pos, why))
                };
                for &id in &self.pending_types {
                    let step = &mut self.steps[id];
                    if step.ty.has_inference() {
                        step.ty = resolve(&step.ty)?;
                        match (&mut step.instruction, &step.ty) {
                            (Instruction::Literal(v @ Value::Null), Ty::Vector(el)) => {
                                *v = Value::Vector(el.clone(), super::Values(vec![]))
                            }
                            (Instruction::Literal(Value::Vector(old, _)), Ty::Vector(el)) => {
                                *old = el.clone()
                            }
                            (Instruction::Apply(Operator::Call(call), _), ty) => {
                                call.output = ty.clone();
                            }
                            (Instruction::Apply(Operator::Construct(record), _), Ty::Struct(t)) => {
                                *record = t.clone()
                            }
                            (Instruction::Apply(Operator::Variant(e, _), _), Ty::Enum(t)) => {
                                *e = t.clone()
                            }
                            (Instruction::Apply(Operator::Closure(c), _), Ty::Closure(t)) => {
                                *c = t.clone()
                            }
                            _ => {}
                        }
                    }
                    if let Instruction::Literal(Value::Type(ty)) = &mut step.instruction {
                        *ty = resolve(ty)?;
                    }
                }
                self.pending_types
                    .retain(|&id| self.steps[id].needs_inference());
                for t in self.type_arguments.values_mut() {
                    *t = resolve(t)?;
                }
                Ok(())
            }
            (Ty::Hash(x), Ty::Hash(y)) if x.0.len() == y.0.len() => {
                for (left, right) in x.0.iter().zip(&y.0) {
                    self.constrain_types(left, right, pos, name)?;
                }
                Ok(())
            }
            (Ty::Struct(x), Ty::Struct(y))
                if x.0.module == y.0.module
                    && x.0.name == y.0.name
                    && (!x.is_array() || x.0.fields.len() == y.0.fields.len())
                    && x.0.arguments.len() == y.0.arguments.len() =>
            {
                for (left, right) in x.0.arguments.iter().zip(&y.0.arguments) {
                    self.constrain_types(left, right, pos, name)?;
                }
                Ok(())
            }
            (Ty::Enum(x), Ty::Enum(y)) if x.0.module == y.0.module && x.0.name == y.0.name => {
                for (left, right) in x.0.arguments.iter().zip(&y.0.arguments) {
                    self.constrain_types(left, right, pos, name)?;
                }
                Ok(())
            }
            (Ty::InferredVector(i), Ty::Vector(el)) | (Ty::Vector(el), Ty::InferredVector(i)) => {
                self.constrain_types(&Ty::Infer(*i), &el.ty(), pos, name)
            }
            (Ty::InferredVector(i), Ty::InferredVector(j)) => {
                self.constrain_types(&Ty::Infer(*i), &Ty::Infer(*j), pos, name)
            }
            (Ty::Vector(x), Ty::Vector(y)) => self.constrain_types(&x.ty(), &y.ty(), pos, name),
            _ => Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("{name} has type {a:?}, received {b:?}"),
            ).mismatch(name, &a, &b)),
        }
    }
}
