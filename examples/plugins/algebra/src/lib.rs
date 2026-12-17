use airr_plugin::prelude::*;

pub fn register(registry: &mut Registry) -> Result<()> {
    registry.function_pass("fold_add_zero", |add| {
        (add.rhs_literal == Some(0)).then(|| add.replace_with_lhs(Rule::CheckedAddZero))
    })
}
