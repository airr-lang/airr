use super::{Emitter, Operator, Ty, Value, result_items};
use crate::parser::Refinement;

impl Emitter<'_, '_> {
    pub(super) fn sorted_search(&self, xs: Value, target: Value, result: &Ty) -> Option<Value> {
        let Ty::Struct(record) = &xs.ty else {
            return None;
        };
        let order = self.project.sorted_order(record).ok()?;
        let before = if order.reversed { ">" } else { "<" };
        let key = if let Some((_, name)) = order.field {
            format!("item.r#{name}")
        } else {
            "*item".to_owned()
        };
        // Use the same lower bound as the checked program, including ties.
        let code = format!(
            "match (&{}.r#value, {}) {{ (items, needle) => {{
                let i = items.partition_point(|item| {key} {before} needle);
                if items.get(i).is_some_and(|item| {key} == needle) {{ Ok(i as i64) }} else {{ Err(i as i64) }}
            }} }}", xs.receiver(), target.code);
        Some(Value {
            code,
            ty: result.clone(),
            local: false,
            fallible: xs.fallible || target.fallible,
        })
    }

    /// Only the checked explicit conversion emits a branch. Ordinary
    /// construction and projection just change the payload's Rust type.
    pub(super) fn refinement_conversion(&self, input: Value, ty: &Ty) -> Option<Value> {
        let code = if self.project.refinement(ty).is_some()
            && matches!(ty, Ty::Struct(s) if s.0.fields[0].ty == input.ty)
        {
            let constructor = self.rust_type(ty)?.replacen('<', "::<", 1);
            format!("({constructor} {{ r#value: {} }})", input.code)
        } else if self.project.refinement(&input.ty).is_some() && matches!(ty, Ty::F64 | Ty::I64) {
            format!("({}).r#value", input.code)
        } else {
            return Some(input);
        };
        Some(Value {
            code,
            ty: ty.clone(),
            local: false,
            fallible: input.fallible,
        })
    }

    pub(super) fn try_refinement(&self, input: Value, result: &Ty) -> Option<Value> {
        let (ty, base) = result_items(result)?;
        if &input.ty != base {
            return None;
        }
        let condition = match self.project.refinement(ty)? {
            Refinement::NonEmpty => "!__raw.is_empty()".to_owned(),
            Refinement::Sorted { .. } => {
                let Ty::Struct(record) = ty else { return None };
                let order = self.project.sorted_order(record).ok()?;
                if let Some((_, field)) = order.field {
                    let op = if order.reversed { ">=" } else { "<=" };
                    format!("__raw.is_sorted_by(|a, b| a.r#{field} {op} b.r#{field})")
                } else {
                    "__raw.is_sorted()".to_owned()
                }
            }
            Refinement::Scalar(tests) => {
                let mut comparisons = Vec::new();
                for test in tests {
                    let symbol = match test.op {
                        Operator::Lt => "<",
                        Operator::Le => "<=",
                        Operator::Gt => ">",
                        Operator::Ge => ">=",
                        Operator::Eq => "==",
                        Operator::Ne => "!=",
                        _ => return None,
                    };
                    let bound = crate::aot::host::scalar_constant(&test.bound)?;
                    comparisons.push(format!("__raw {symbol} {bound}"));
                }
                comparisons.join(" && ")
            }
        };
        let ok = self.refinement_conversion(Value::new("__raw", base.clone()), ty)?;
        let code = format!(
            "{{ let __raw = {}; if {condition} {{ Ok({}) }} else {{ Err(__raw) }} }}",
            input.code, ok.code,
        );
        Some(Value {
            code,
            ty: result.clone(),
            local: false,
            fallible: input.fallible,
        })
    }
}
