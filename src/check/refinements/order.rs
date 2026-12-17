//! A sorted refinement identifies declarations in its defining module.
//! Only a borrowed field projection and primitive integer comparisons are
//! admitted here. No user code is run while determining the relation.
use super::{Diagnostic, Item, Operator, Position, Refinement, Ty, Value};
use crate::check::constants;
use crate::modules::{FunctionId, Project};
use crate::parser::{Expr, Function};
use crate::value::{Code, RecordType};

pub(crate) struct Order {
    pub key_ty: Ty,
    pub field: Option<(usize, String)>,
    key: Option<FunctionId>,
    comparison: FunctionId,
    pub reversed: bool,
}

impl Order {
    pub(super) fn project<'v>(&self, item: &'v Value) -> Option<&'v Value> {
        match (&self.field, item) {
            (None, _) => Some(item),
            (Some((i, _)), Value::Struct(_, fields)) => fields.0.get(*i),
            _ => None,
        }
    }

    pub(super) fn sorted_items(&self, items: &[Value]) -> bool {
        items.windows(2).all(|pair| {
            matches!((self.project(&pair[0]), self.project(&pair[1])),
            (Some(a), Some(b)) if self.ordered(a, b))
        })
    }

    pub(super) fn ordered(&self, a: &Value, b: &Value) -> bool {
        let (a, b) = if self.reversed { (b, a) } else { (a, b) };
        match (a, b) {
            (Value::I64(a), Value::I64(b)) => a <= b,
            (Value::U8(a), Value::U8(b)) => a <= b,
            _ => false,
        }
    }

    pub(super) fn matches_search(
        &self,
        project: &Project<'_>,
        key: Option<&Ty>,
        compare: Option<&Ty>,
    ) -> bool {
        let matches = |id, actual: &Ty| {
            let (owner, f) = project.function(id);
            matches!(actual, Ty::Closure(c) if c.0.module == project.modules[owner].identity
                && matches!(&c.0.code, Code::Named(name) if name == f.name))
        };
        let same_key = match (self.key, key) {
            (None, None) => true,
            (Some(id), Some(actual)) => matches(id, actual),
            _ => false,
        };
        same_key
            && match (self.comparison, compare) {
                (id @ FunctionId::Free(..), Some(actual)) => matches(id, actual),
                (FunctionId::Override(..), None) => true,
                _ => false,
            }
    }
}

// For a single integer comparison the truth value depends only on the
// relative ranks. Every triple, including ties, has an order-preserving
// renaming into {0, 1, 2}. This reduction does not apply to floats, calls
// or expressions with arithmetic.
fn total_preorder(op: &Operator) -> bool {
    let le = |x: i64, y: i64| constants::compare(op, x, y) == Some(true);
    (0..3).all(|a| {
        (0..3).all(|b| (le(a, b) || le(b, a)) && (0..3).all(|c| !le(a, b) || !le(b, c) || le(a, c)))
    })
}

fn expression<'f, 'a>(f: &'f Function<'a>) -> Option<&'f [(Expr<'a>, Position)]> {
    let [body] = f.body.as_slice() else {
        return None;
    };
    (!f.is_async
        && !f.is_generic()
        && !f.const_only
        && !f.allow_panic
        && !f.infer_raises
        && f.raises.is_none()
        && body.binding.is_none()
        && body.pattern.is_none()
        && body.destination.is_empty()
        && f.parameters
            .iter()
            .all(|p| p.reference && !p.mutable && p.default.is_none()))
    .then_some(&body.expression)
}

impl Project<'_> {
    pub(crate) fn sorted_order(&self, record: &RecordType) -> Result<Order, Diagnostic> {
        let Some(Item::Struct(owner, index)) = self.nominal_item(&Ty::Struct(record.clone()))
        else {
            return Err(Diagnostic::compiler("expected a sorted refinement"));
        };
        let decl = &self.modules[owner].file.structs[index];
        let pos = decl.pos;
        let error = |why: &str| {
            Diagnostic::new("RefinementError", pos, why).in_file(&self.modules[owner].source)
        };
        let Some(Refinement::Sorted {
            bound,
            key,
            compare,
        }) = &decl.refinement
        else {
            return Err(Diagnostic::compiler("missing sorted constraint"));
        };
        let predicate = if key.is_some() {
            "is_sorted_by_key"
        } else {
            "is_sorted"
        };
        if self.resolve_item(owner, predicate, pos, None)?.is_some() {
            return Err(Diagnostic::new(
                "TypeError",
                pos,
                format!("expected the built-in {predicate} predicate"),
            )
            .in_file(&self.modules[owner].source));
        }
        let Item::TraitMethod(id, slot) = self.std_item(&["cmp", "TotalPreorder", "le"], pos)?
        else {
            return Err(error("missing std::cmp::TotalPreorder::le"));
        };
        if let Some(name) = bound
            && self.resolve_item(owner, name, pos, None)? != Some(Item::Trait(id))
        {
            return Err(error("expected the bound from use std::cmp::TotalPreorder"));
        }
        let named = |name: &str| match self.resolve_item(owner, name, pos, None)? {
            Some(Item::Function(m, i)) => Ok(FunctionId::Free(m, i)),
            _ => Err(error(&format!("expected a named function for {name}"))),
        };
        let element = record.0.fields[0]
            .ty
            .vector_element()
            .ok_or_else(|| error("expected a built-in Vec for sortedness"))?;
        let key = key.as_deref().map(named).transpose()?;
        let (field, key_ty) = if let Some(key) = key {
            let (m, f) = self.function(key);
            let invalid =
                || error("a verified key must be a pure fn(ref T) returning one integer field");
            let ([arg], Some([(Expr::Name(base), _), (Expr::Field(field), _)])) =
                (f.parameters.as_slice(), expression(f))
            else {
                return Err(invalid());
            };
            if base != arg.name
                || self.resolve_type(m, arg.ty.as_ref().ok_or_else(invalid)?, f.pos, None)?
                    != element
            {
                return Err(invalid());
            }
            self.check_field(m, &element, field, f.pos)?;
            let (i, member) = element
                .fields()
                .and_then(|fs| fs.iter().enumerate().find(|(_, x)| x.name == *field))
                .ok_or_else(invalid)?;
            if self.resolve_type(m, f.returns.as_ref().ok_or_else(invalid)?, f.pos, None)?
                != member.ty
            {
                return Err(invalid());
            }
            (Some((i, member.name.clone())), member.ty.clone())
        } else {
            (None, element)
        };
        if !matches!(key_ty, Ty::I64 | Ty::U8) {
            return Err(error(&format!("no verified TotalPreorder for {key_ty:?}")));
        }
        let comparison = if let Some(name) = compare {
            named(name)?
        } else {
            let candidates = self.candidates(id, &key_ty, Some(&[]), pos)?;
            let [instance] = candidates.as_slice() else {
                return Err(error("expected one verified TotalPreorder instance"));
            };
            let method = self.instance(*instance).methods[slot];
            if !matches!(method, FunctionId::Override(m, ..) if self.is_standard(m)) {
                return Err(error(
                    "expected the standard integer TotalPreorder implementation",
                ));
            }
            method
        };
        let (m, f) = self.function(comparison);
        let invalid =
            || error("expected a pure borrowed integer comparison satisfying TotalPreorder");
        let (
            [a, b],
            Some(
                [
                    (Expr::Name(x), _),
                    (Expr::Name(y), _),
                    (Expr::Binary(op), _),
                ],
            ),
        ) = (f.parameters.as_slice(), expression(f))
        else {
            return Err(invalid());
        };
        if x != a.name
            || y != b.name
            || self.resolve_type(m, f.returns.as_ref().ok_or_else(invalid)?, f.pos, None)?
                != Ty::Bool
            || compare.is_none() && *op != Operator::Le
            || !total_preorder(op)
        {
            return Err(invalid());
        }
        for p in [a, b] {
            if matches!(comparison, FunctionId::Override(..)) && p.name == "self" {
                continue;
            }
            if let Some(ty) = &p.ty {
                if self.resolve_type(m, ty, f.pos, None)? != key_ty {
                    return Err(invalid());
                }
            } else if matches!(comparison, FunctionId::Free(..)) {
                return Err(invalid());
            }
        }
        Ok(Order {
            key_ty,
            key,
            field,
            comparison,
            reversed: *op == Operator::Ge,
        })
    }
}
