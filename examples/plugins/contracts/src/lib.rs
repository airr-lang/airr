use airr_plugin::prelude::*;

pub fn register(registry: &mut Registry) -> Result<()> {
    registry.item_syntax("verified", |prefix| match prefix {
        "spec" => Ok(Item::MarkedPredicate),
        "fn" | "pub" => Ok(Item::Function),
        _ => Err("expected spec fn or a function in verified!".into()),
    })
}
