use super::collections::Heap;
use crate::value::{FormatPlan, Ty};

pub(super) fn render(plan: &FormatPlan, heap: &Heap, types: &[Ty], args: &[u64]) -> String {
    let mut text = String::new();
    let values = types
        .iter()
        .zip(args)
        .map(|(ty, &word)| heap.decode(ty, word).expect("checked format operand"));
    plan.write(&mut text, values).expect("writing to a String");
    text
}
